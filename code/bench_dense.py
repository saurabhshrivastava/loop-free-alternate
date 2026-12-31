"""Dense graphs: network-wide LFA coverage by ordinary matrix multiplication (GEMM) vs the
vectorised per-router scan.  Both start from the same distance matrix; outputs are asserted equal.
Usage: python3 -I bench_dense.py [n ...] > ../results/dense_gemm.csv      (set OPENBLAS_NUM_THREADS=1 for one core)
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path
from dense import scan_counts, slack_histogram_gemm, hopcount_counts_gemm, hop_np_coverage_gemm


def instance(n, p, W, rng):
    while True:
        U = np.triu(rng.random((n, n)) < p, 1)
        A = (U | U.T).astype(np.int64)
        Wm = np.triu(rng.integers(1, W + 1, (n, n)), 1); Wm = Wm + Wm.T
        D = shortest_path(csr_matrix(A * Wm), method="D", directed=False)
        if np.isfinite(D).all():
            return A, D.astype(np.int64)


def np_scan(A, D):
    """Node-protecting LFA count for the smallest-id primary next hop, O(n m) vectorised."""
    n = A.shape[0]
    cnt = np.zeros((n, n), dtype=np.int64)
    uniq = np.zeros((n, n), dtype=bool)
    cols = np.arange(n)
    for S in range(n):
        Ns = np.flatnonzero(A[S])
        Dn = D[Ns]                                   # deg x n
        prim = Dn == (D[S] - 1)[None, :]
        e = Ns[prim.argmax(0)]                       # first primary next hop per destination
        uniq[S] = prim.sum(0) == 1
        cnt[S] = ((Dn < D[Ns][:, e] + D[e, cols][None, :]) & (Ns[:, None] != e[None, :])).sum(0)
    return cnt, uniq


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    print("n,p,m,W,threads,t_apsp,t_scan,t_gemm,speedup,kind", flush=True)
    thr = os.environ.get("OPENBLAS_NUM_THREADS", "all")
    sizes = [int(x) for x in sys.argv[1:]] or [500, 1000, 2000, 3000]
    dens = (0.05, 0.3)
    for n in sizes:
        for p in dens:
            for W in (1, 2, 4):
                if n == 3000 and W == 4:
                    continue
                t = time.perf_counter(); A, D = instance(n, p, W, rng); ta = time.perf_counter() - t
                m = int(A.sum()) // 2
                t = time.perf_counter(); L = scan_counts(A, D); ts = time.perf_counter() - t
                Af = A.astype(np.float64)
                t = time.perf_counter(); hist = slack_histogram_gemm(Af, D, W); tg = time.perf_counter() - t
                off = ~np.eye(n, dtype=bool)
                assert ((A.sum(1)[:, None] - hist[0])[off] == L[off]).all()
                print(f"{n},{p},{m},{W},{thr},{ta:.2f},{ts:.2f},{tg:.2f},{ts / tg:.1f},LFC histogram ({W} complex GEMM)", flush=True)
                if W == 1:
                    t = time.perf_counter(); cm, c0, cp = hopcount_counts_gemm(Af, D); tg = time.perf_counter() - t
                    assert ((cm + c0)[off] == L[off]).all()
                    print(f"{n},{p},{m},{W},{thr},{ta:.2f},{ts:.2f},{tg:.2f},{ts / tg:.1f},hop-count LFA (1 complex GEMM)", flush=True)
                    t = time.perf_counter(); cnt, uq = np_scan(A, D); ts2 = time.perf_counter() - t
                    t = time.perf_counter(); cov, uniq, npc, nh = hop_np_coverage_gemm(Af, D); tg2 = time.perf_counter() - t
                    far = D >= 2
                    assert (uniq == (uq & far)).all() and (npc[uniq] == cnt[uniq]).all()
                    print(f"{n},{p},{m},{W},{thr},{ta:.2f},{ts2:.2f},{tg2:.2f},{ts2 / tg2:.1f},hop-count node protection (3 GEMM)", flush=True)

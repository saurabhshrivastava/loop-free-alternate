import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from dense import *
from test_frr import rand_graph, fw

rng = random.Random(5); nprng = np.random.default_rng(5)
for it in range(200):
    n = rng.randint(2, 16); W = rng.choice([1, 1, 2, 3, 6])
    adj = rand_graph(n, rng.random(), W, False, rng)
    D = np.array(fw(adj), dtype=np.int64)
    A = np.zeros((n, n))
    for u in range(n):
        for v in adj[u]: A[u, v] = 1
    L = scan_counts(A, D)
    hist = slack_histogram_gemm(A, D, W)
    off = ~np.eye(n, dtype=bool)
    assert ((A.sum(1)[:, None] - hist[0])[off] == L[off]).all()
    for r in range(2 * W + 1):       # full histogram
        ref = np.zeros((n, n), dtype=np.int64)
        for S in range(n):
            for N in adj[S]:
                ref[S] += (D[N, S] + D[S] - D[N] == r)
        assert (ref == hist[r]).all()
    if W == 1:
        cm, c0, cp = hopcount_counts_gemm(A, D)
        for S in range(n):
            for Dd in range(n):
                if S == Dd: continue
                assert cm[S, Dd] == sum(D[N, Dd] == D[S, Dd] - 1 for N in adj[S])
                assert c0[S, Dd] == sum(D[N, Dd] == D[S, Dd] for N in adj[S])
                assert cm[S, Dd] + c0[S, Dd] == L[S, Dd]
print("GEMM histograms == scan          OK (200 graphs)")
for it in range(150):
    a, b, c = rng.randint(1, 7), rng.randint(1, 7), rng.randint(1, 7)
    Am = (nprng.random((a, b)) < rng.random()).astype(np.int64)
    Bm = (nprng.random((b, c)) < rng.random()).astype(np.int64)
    P = Am @ Bm
    for ecmp in (True, False):
        adj, I, K, J, hub = bmm_instance(Am, Bm, ecmp)
        D = np.array(fw(adj), dtype=np.int64)
        for i in range(a):
            for j in range(c):
                S, Dd = I[i], J[j]
                valid = [N for N in adj[S] if D[N, Dd] < D[N, S] + D[S, Dd]]
                prim = [N for N in adj[S] if adj[S][N] + D[N, Dd] == D[S, Dd]]
                assert len(valid) == 1 + P[i, j]
                if not ecmp:
                    assert prim == [hub]
                    assert (len([N for N in valid if N != hub]) >= 1) == (P[i, j] >= 1)
print("matrix-product reduction         OK (150 instances, both variants)")


def check_hop_np(trials, rng):
    import numpy as np
    from dense import hop_np_coverage_gemm
    for _ in range(trials):
        n = rng.randint(4, 22)
        p = rng.choice([0.15, 0.3, 0.5, 0.8])
        while True:
            A = np.zeros((n, n), dtype=np.int64)
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < p:
                        A[i, j] = A[j, i] = 1
            D = np.where(A > 0, 1, 10 ** 6); np.fill_diagonal(D, 0)
            for k in range(n):
                D = np.minimum(D, D[:, k:k + 1] + D[k:k + 1, :])
            if D.max() < 10 ** 6:
                break
        cov, uniq, npc, nh = hop_np_coverage_gemm(A, D)
        for S in range(n):
            Ns = [N for N in range(n) if A[S, N]]
            for Dst in range(n):
                if D[S, Dst] < 2:
                    assert not cov[S, Dst]
                    continue
                prim = [E for E in Ns if 1 + D[E, Dst] == D[S, Dst]]
                cnt = {E: sum(1 for N in Ns if N != E and D[N, Dst] < D[N, E] + D[E, Dst]) for E in prim}
                assert cov[S, Dst] == all(c > 0 for c in cnt.values()), (S, Dst)
                assert uniq[S, Dst] == (len(prim) == 1)
                if len(prim) == 1:
                    assert nh[S, Dst] == prim[0] and npc[S, Dst] == cnt[prim[0]], (S, Dst, npc[S, Dst], cnt)
    return f"hop-count node-protection coverage by 3 GEMMs == definition OK ({trials} graphs)"


if __name__ == "__main__":
    import random as _r
    print(check_hop_np(300, _r.Random(11)))


def check_negative_triangle(trials, rng):
    import numpy as np
    from dense import negative_triangle_instance
    nprng = np.random.default_rng(rng.randint(0, 10 ** 9))
    pos = neg = 0
    for _ in range(trials):
        nK, nI, nJ = rng.randint(1, 6), rng.randint(1, 6), rng.randint(1, 6)
        R = rng.choice([1, 2, 5, 20])
        lo = rng.choice([-R, -R, -R // 2, 0])
        a = nprng.integers(lo, R + 1, (nK, nI)); b = nprng.integers(lo, R + 1, (nI, nJ)); c = nprng.integers(lo, R + 1, (nJ, nK))
        adj, s, u, kk, ii, jj = negative_triangle_instance(a, b, c)
        d = fw(adj)
        allprot = True
        for k in range(nK):
            S = s[k]
            assert sorted(adj[S]) == sorted([kk[k], u[k]])
            for j in range(nJ):
                Dd = jj[j]
                prim = [N for N in adj[S] if adj[S][N] + d[N][Dd] == d[S][Dd]]
                assert prim == [u[k]], "u_k must be the unique primary next hop"
                prot = any(N != u[k] and d[N][Dd] < d[N][S] + d[S][Dd] for N in adj[S])
                truth = min(a[k, i] + b[i, j] for i in range(nI)) + c[j, k] >= 0
                assert prot == truth, (k, j)
                allprot &= prot
        has_neg = any(a[k, i] + b[i, j] + c[j, k] < 0 for k in range(nK) for i in range(nI) for j in range(nJ))
        assert allprot == (not has_neg)
        pos += has_neg; neg += not has_neg
    return f"Negative Triangle -> LFA coverage reduction OK ({trials} instances: {pos} with, {neg} without a negative triangle)"


if __name__ == "__main__":
    print(check_negative_triangle(400, _r.Random(12)))


def bmm_distances(Am, Bm, ecmp):
    """Closed-form distance matrix of bmm_instance in O(n^2): no matrix product needed."""
    import numpy as np
    a, b = Am.shape; c = Bm.shape[1]
    n = a + b + c + 2
    I = slice(0, a); K = slice(a, a + b); J = slice(a + b, a + b + c); hub = a + b + c; hub2 = hub + 1
    D = np.zeros((n, n), dtype=np.int64)
    if ecmp:
        D[I, I] = 2; D[J, J] = 2; D[K, K] = 2; D[I, J] = 2; D[J, I] = 2
        D[I, K] = np.where(Am > 0, 1, 3); D[K, I] = D[I, K].T
        D[K, J] = np.where(Bm > 0, 1, 3); D[J, K] = D[K, J].T
        D[hub, :] = 1; D[hub, K] = 2; D[hub, hub2] = 1
        D[hub2, :] = 2; D[hub2, K] = 1; D[hub2, hub] = 1
    else:
        hasnb = (Am.sum(0) + Bm.sum(1)) > 0                  # k has a neighbour in I or J
        far = np.where(hasnb, 4, 5)
        D[I, I] = 2; D[J, J] = 2; D[I, J] = 2; D[J, I] = 2
        D[I, K] = np.where(Am > 0, 2, far[None, :]); D[K, I] = D[I, K].T
        D[K, J] = np.where(Bm > 0, 2, far[:, None]); D[J, K] = D[K, J].T
        D[K, K] = 4
        D[hub, :] = 1; D[hub, K] = np.where(hasnb, 3, 4); D[hub, hub2] = 2
        D[hub2, :] = 3; D[hub2, K] = 2; D[hub2, hub] = 2
    D[:, hub] = D[hub, :]; D[:, hub2] = D[hub2, :]
    np.fill_diagonal(D, 0)
    return D


def check_bmm_distances(trials, rng):
    import numpy as np
    nprng = np.random.default_rng(rng.randint(0, 10 ** 9))
    for _ in range(trials):
        a, b, c = rng.randint(1, 7), rng.randint(1, 7), rng.randint(1, 7)
        Am = (nprng.random((a, b)) < rng.random()).astype(np.int64)
        Bm = (nprng.random((b, c)) < rng.random()).astype(np.int64)
        for ecmp in (True, False):
            adj, I, K, J, hub = bmm_instance(Am, Bm, ecmp)
            assert (np.array(fw(adj), dtype=np.int64) == bmm_distances(Am, Bm, ecmp)).all(), (ecmp, Am, Bm)
    return f"closed-form distances of the matrix-product instance OK ({trials} instances, both variants)"


if __name__ == "__main__":
    print(check_bmm_distances(300, _r.Random(13)))

"""dense.py -- network-wide LFA coverage as ordinary matrix multiplication (GEMM).

Undirected graphs, integer weights in [1, W].  Bounded slack: for N adjacent to S,
tau = d(N,D) - d(N,S) - d(S,D) lies in [-2W, 0], so it is determined by its residue mod q = 2W+1,
and a q-point Fourier transform over the residues turns counting into W complex matrix products.
For hop-count networks (W = 1) a single complex product gives every count.
"""
import numpy as np


def scan_counts(A, D):
    """Reference O(n * m) scan (vectorised per router).  A: 0/1 adjacency, D: distances.
    Returns L[S,Dst] = #LFC-valid neighbours of S for Dst (RFC 5286 Inequality 1)."""
    n = A.shape[0]
    L = np.zeros((n, n), dtype=np.int64)
    for S in range(n):
        Ns = np.flatnonzero(A[S])
        L[S] = (D[Ns, :] < D[Ns, S][:, None] + D[S][None, :]).sum(0)
    np.fill_diagonal(L, 0)
    return L


def slack_histogram_gemm(A, D, W):
    """hist[r][S,Dst] = #{N adjacent to S : (-tau) = r}, r = 0..2W, where
    -tau = d(N,S) + d(S,Dst) - d(N,Dst) is the LFC slack.  W complex GEMMs."""
    n = A.shape[0]
    q = 2 * W + 1
    Dm = np.asarray(D, dtype=np.int64) % q
    deg = A.sum(1).astype(np.float64)
    F = np.empty((q, n, n), dtype=np.complex128)
    F[0] = deg[:, None]
    z = np.exp(2j * np.pi * np.arange(q) / q)
    for j in range(1, W + 1):
        Bj = z[(j * Dm) % q]                 # zeta^{ j d(N,Dst)}
        Aj = A * z[(-j * Dm) % q]            # [N~S] zeta^{-j d(N,S)}   (d symmetric)
        Fj = (Aj @ Bj) * z[(-j * Dm) % q]    # sum_N zeta^{j tau}
        F[j] = Fj
        F[q - j] = np.conj(Fj)
    hist = np.empty((q, n, n), dtype=np.int64)
    for r in range(q):                       # tau = -r  <=>  residue q - r
        acc = np.zeros((n, n), dtype=np.complex128)
        for j in range(q):
            acc += F[j] * z[(j * r) % q]     # zeta^{-j * (-r)}
        val = acc.real / q
        rv = np.rint(val)
        assert np.abs(val - rv).max() < 1e-3, "floating-point error too large"
        hist[r] = rv.astype(np.int64)
    return hist


def hopcount_counts_gemm(A, D):
    """Hop-count networks: one complex GEMM gives, for every ordered pair,
    nexthops (neighbours one hop closer; these are also exactly the downstream neighbours),
    level (neighbours at the same distance: the non-primary LFAs), and far (one hop further)."""
    n = A.shape[0]
    z = np.exp(2j * np.pi * np.arange(3) / 3)
    Dm = np.asarray(D, dtype=np.int64) % 3
    X = (A.astype(np.complex128) @ z[Dm]) * z[(-Dm) % 3]     # c_minus/z + c_0 + c_plus*z
    deg = A.sum(1)[:, None]
    c0 = np.rint((2 * X.real + deg) / 3)
    diff = np.rint(X.imag / (np.sqrt(3) / 2))               # c_plus - c_minus
    cp = (deg - c0 + diff) / 2
    cm = (deg - c0 - diff) / 2
    out = [np.rint(x).astype(np.int64) for x in (cm, c0, cp)]
    for x in out:
        np.fill_diagonal(x, 0)
    return out


def bmm_instance(Am, Bm, ecmp=True):
    """Graph whose LFA structure encodes the product of two 0/1 matrices.
    Vertices: I (rows), K (middle), J (columns), hub, hub2.  Returns (adjacency dict list, index maps).
    ecmp=True : unit weights;  LFCcount(i, j) = 1 + (A B)[i,j].
    ecmp=False: weights in {1,2}; the hub is the unique primary next hop and
                i has an LFA for j  <=>  (A B)[i,j] >= 1."""
    a, b = Am.shape
    c = Bm.shape[1]
    I = list(range(a)); K = [a + t for t in range(b)]; J = [a + b + t for t in range(c)]
    hub = a + b + c; hub2 = hub + 1
    adj = [dict() for _ in range(hub2 + 1)]
    wk = 1 if ecmp else 2
    def add(u, v, w):
        adj[u][v] = w; adj[v][u] = w
    for i in range(a):
        add(I[i], hub, 1)
        for t in range(b):
            if Am[i, t]: add(I[i], K[t], wk)
    for j in range(c):
        add(J[j], hub, 1)
        for t in range(b):
            if Bm[t, j]: add(K[t], J[j], wk)
    for t in range(b):
        add(K[t], hub2, wk)          # keeps the graph connected
    add(hub, hub2, 1 if ecmp else 2)
    return adj, I, K, J, hub


def hop_np_coverage_gemm(A, D):
    """Hop-count networks: node-protecting LFA coverage (RFC 5286 Ineq. 3) for ALL ordered pairs
    with three matrix products (two complex, one real).
    Returns (covered, uniq, npcount, nh):
      covered[S,Dst]  True iff every primary next hop E != Dst of S has a node-protecting LFA
      uniq[S,Dst]     True iff the primary next hop is unique
      npcount[S,Dst]  exact number of node-protecting LFAs where uniq (else -1)
      nh[S,Dst]       the unique next hop where uniq (else -1)
    Theorem used: with a unique primary next hop E, NP-count = level(S,Dst) - common(S,E);
    with ECMP the other primary next hops are node-protecting."""
    n = A.shape[0]
    cm, c0, cp = hopcount_counts_gemm(A, D)
    Af = A.astype(np.float64)
    common = np.rint(Af @ Af).astype(np.int64)                  # common neighbours
    z = np.exp(2j * np.pi * np.arange(3) / 3)
    Dm = np.asarray(D, dtype=np.int64) % 3
    ids = np.arange(n, dtype=np.float64)
    X = ((Af * ids[None, :]).astype(np.complex128) @ z[Dm]) * z[(-Dm) % 3]   # id-sums by level
    tot = (Af @ ids)[:, None]
    s0 = (2 * X.real + tot) / 3
    diff = X.imag / (np.sqrt(3) / 2)
    sminus = np.rint((tot - s0 - diff) / 2).astype(np.int64)   # sum of ids of the primary next hops
    uniq = cm == 1
    nh = np.where(uniq, sminus, -1)
    rows = np.arange(n)[:, None]
    npcount = np.where(uniq, c0 - common[rows, np.where(uniq, nh, 0)], -1)
    far = np.asarray(D) >= 2
    covered = far & ((cm >= 2) | (uniq & (npcount > 0)))
    return covered, uniq & far, np.where(far, npcount, -1), np.where(far, nh, -1)


def negative_triangle_instance(a, b, c):
    """Undirected weighted graph whose LFA coverage decides Negative Triangle.
    a: K x I, b: I x J, c: J x K integer matrices with entries in [-R, R].
    Routers s_k have exactly two neighbours: u_k (always the unique primary next hop towards
    every j) and k.  Claim:  s_k has an LFA for destination j  <=>  min_i a[k,i] + b[i,j] + c[j,k] >= 0.
    Hence all pairs (s_k, j) are protected  <=>  there is no negative triangle.
    Returns (adj, s, u, kk, ii, jj) with index lists."""
    nK, nI = a.shape
    nJ = b.shape[1]
    R = int(max(abs(a).max(), abs(b).max(), abs(c).max(), 1))
    M = 4 * R + 4
    beta, Delta = 1, 2 * R
    alpha = beta + Delta
    kk = list(range(nK)); s = [nK + t for t in range(nK)]; u = [2 * nK + t for t in range(nK)]
    ii = [3 * nK + t for t in range(nI)]; jj = [3 * nK + nI + t for t in range(nJ)]
    adj = [dict() for _ in range(3 * nK + nI + nJ)]
    def add(x, y, w):
        assert w > 0
        adj[x][y] = int(w); adj[y][x] = int(w)
    for k in range(nK):
        add(s[k], kk[k], alpha)
        add(s[k], u[k], beta)
        for i in range(nI):
            add(u[k], ii[i], M + a[k, i])
        for j in range(nJ):
            add(kk[k], jj[j], 2 * M - c[j, k] + 2 * beta + Delta - 1)
    for i in range(nI):
        for j in range(nJ):
            add(ii[i], jj[j], M + b[i, j])
    return adj, s, u, kk, ii, jj

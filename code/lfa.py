"""Reference implementation for the LFA research program.

Everything here is exact integer arithmetic.  Graphs are given as
adjacency dicts  adj[u] = {v: w(u,v)}  on vertices 0..n-1.  For undirected
graphs both directions are stored with equal weights.

Contents
  dijkstra, multi_source_topr             sparse primitives
  apsp_fw                                 brute-force oracle (Floyd-Warshall)
  coverage_naive                          network-wide LFA / DP counts, O(n^2 Delta)
  coverage_minplus_bitsplit               Theorem A (min-plus, general weights)
  coverage_algebraic                      Theorem B (bounded slack, roots of unity mod p)
  rlfa_node_rfc8102, rlfa_node_batched    remote-LFA node protection, per-PQ SPF vs one search
"""
import heapq
import numpy as np

INF = float("inf")


# ----------------------------------------------------------------------------
# sparse primitives
# ----------------------------------------------------------------------------
class Counter:
    def __init__(self):
        self.spf = 0        # number of shortest-path searches launched
        self.pops = 0       # heap pops
        self.relax = 0      # arc scans


def dijkstra(adj, src, cnt=None):
    n = len(adj)
    dist = [INF] * n
    dist[src] = 0
    pq = [(0, src)]
    if cnt:
        cnt.spf += 1
    while pq:
        d, u = heapq.heappop(pq)
        if cnt:
            cnt.pops += 1
        if d > dist[u]:
            continue
        for v, w in adj[u].items():
            if cnt:
                cnt.relax += 1
            nd = d + w
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    return dist


def reverse_adj(adj):
    radj = [dict() for _ in adj]
    for u, nb in enumerate(adj):
        for v, w in nb.items():
            radj[v][u] = min(w, radj[v].get(u, INF))
    return radj


def multi_source_topr(adj, seeds, r, cnt=None):
    """Exact top-r distinct-source labels.

    seeds: dict source -> nonnegative initial label b_a.
    Returns best[v] = sorted list of (label, source) of the r smallest values of
    b_a + d(a, v) over distinct sources a (ties broken by source id).
    """
    n = len(adj)
    best = [[] for _ in range(n)]
    settled = [set() for _ in range(n)]
    pq = [(b, a, a) for a, b in seeds.items()]
    heapq.heapify(pq)
    if cnt:
        cnt.spf += 1
    while pq:
        lab, a, v = heapq.heappop(pq)
        if cnt:
            cnt.pops += 1
        if a in settled[v] or len(best[v]) >= r:
            continue
        settled[v].add(a)
        best[v].append((lab, a))
        for z, w in adj[v].items():
            if cnt:
                cnt.relax += 1
            if a not in settled[z] and len(best[z]) < r:
                heapq.heappush(pq, (lab + w, a, z))
    return best


def apsp_fw(adj):
    n = len(adj)
    D = np.full((n, n), np.inf)
    for u in range(n):
        D[u, u] = 0
        for v, w in adj[u].items():
            D[u, v] = min(D[u, v], w)
    for k in range(n):
        D = np.minimum(D, D[:, k:k + 1] + D[k:k + 1, :])
    return D


def apsp_dijkstra(adj):
    return np.array([dijkstra(adj, s) for s in range(len(adj))], dtype=float)


def primary_nexthops(adj, D, S, Dst):
    return [E for E, w in adj[S].items() if E != Dst and w + D[E, Dst] == D[S, Dst]] + \
           ([Dst] if Dst in adj[S] and adj[S][Dst] == D[S, Dst] else [])


# ----------------------------------------------------------------------------
# network-wide coverage
# ----------------------------------------------------------------------------
def coverage_naive(adj, D):
    """For every ordered pair (S,Dst), S != Dst:
       lfc[S,Dst] = #{N in N(S): d(N,Dst) < d(N,S) + d(S,Dst)}   (RFC 5286 Ineq. 1)
       dp[S,Dst]  = #{N in N(S): d(N,Dst) < d(S,Dst)}            (downstream path)
    """
    n = len(adj)
    lfc = np.zeros((n, n), dtype=np.int64)
    dp = np.zeros((n, n), dtype=np.int64)
    for S in range(n):
        Ns = list(adj[S].keys())
        if not Ns:
            continue
        sub = D[Ns, :]                       # |N(S)| x n
        lfc[S] = (sub < D[Ns, S][:, None] + D[S][None, :]).sum(0)
        dp[S] = (sub < D[S][None, :]).sum(0)
    np.fill_diagonal(lfc, 0)
    np.fill_diagonal(dp, 0)
    return lfc, dp


def minplus(A, B):
    """Classical (min,+) product with argmin witnesses (reference; any truly
    subcubic algorithm, e.g. Alman-Vassilevska Williams 2026, can be substituted)."""
    n, k = A.shape
    C = np.full((n, B.shape[1]), np.inf)
    W = np.full((n, B.shape[1]), -1, dtype=np.int64)
    for t in range(k):
        cand = A[:, t:t + 1] + B[t:t + 1, :]
        better = cand < C
        C = np.where(better, cand, C)
        W = np.where(better, t, W)
    return C, W


def coverage_minplus_bitsplit(adj, D, excl):
    """Theorem A.  excl[S,Dst] = the excluded primary next hop (or -1).
    Returns (margin, witness): margin[S,Dst] = max over N in N(S)\\{excl} of the
    LFC slack d(N,S)+d(S,Dst)-d(N,Dst) (or -inf), with a maximizing witness.
    Uses 2*ceil(log2 n) min-plus products of an n x n operand with D."""
    n = len(adj)
    A = np.full((n, n), np.inf)
    for S in range(n):
        for N in adj[S]:
            A[S, N] = -D[N, S]
    bits = max(1, (n - 1).bit_length())
    best = np.full((n, n), np.inf)
    wit = np.full((n, n), -1, dtype=np.int64)
    idx = np.arange(n)
    for b in range(bits):
        for beta in (0, 1):
            mask = ((idx >> b) & 1) == beta
            Ab = np.where(mask[None, :], A, np.inf)
            C, Wt = minplus(Ab, D)
            # use this product for entries whose excluded index has bit b != beta
            e = excl
            use = (e >= 0) & (((e >> b) & 1) != beta)
            better = use & (C < best)
            best = np.where(better, C, best)
            wit = np.where(better, Wt, wit)
    margin = D - best           # = d(S,Dst) - min_N (d(N,Dst) - d(N,S))
    return margin, wit


def _prime_1_mod(q, lo):
    p = (lo // q + 1) * q + 1
    while True:
        if p > 2 and all(p % f for f in range(2, int(p ** 0.5) + 1)):
            return p
        p += q


def _root_of_unity(q, p):
    # element of exact order q in F_p^*
    fac = [f for f in range(2, q + 1) if q % f == 0 and all(f % g for g in range(2, int(f ** 0.5) + 1))]
    for g in range(2, p):
        x = pow(g, (p - 1) // q, p)
        if all(pow(x, q // f, p) != 1 for f in fac):
            return x
    raise ValueError


def _mm_mod(A, B, p):
    """exact matrix product mod p using float64 BLAS with 12-bit limb splitting."""
    s = 1 << 12
    A0, A1 = A % s, A // s
    B0, B1 = B % s, B // s
    f = lambda X, Y: np.rint(X.astype(np.float64) @ Y.astype(np.float64)).astype(np.int64) % p
    return (f(A0, B0) + (f(A0, B1) + f(A1, B0)) % p * s + f(A1, B1) * (s * s % p)) % p


def coverage_algebraic(adj, Dmat, W, return_nh=False):
    """Theorem B.  Undirected graph, integer weights in [1, W].
    Computes the same lfc and dp count matrices as coverage_naive using
    q = 2W+1 matrix products over F_p and only the distances modulo q.
    """
    n = len(adj)
    q = 2 * W + 1
    p = _prime_1_mod(q, max(n, q) + 1)
    assert n * (1 << 12) ** 2 < 2 ** 53, "limb size too large for exact float BLAS"
    om = _root_of_unity(q, p)
    R = (Dmat.astype(np.int64)) % q                  # distances mod q only
    Adj = np.zeros((n, n), dtype=np.int64)
    for S in range(n):
        for N in adj[S]:
            Adj[S, N] = 1
    powtab = np.array([pow(om, e, p) for e in range(q)], dtype=np.int64)
    invq = pow(q, p - 2, p)
    zero_cnt = np.zeros((n, n), dtype=np.int64)       # #N with t == 0 (mod q)  -> LFC fails
    # DP: s = d(N,D)-d(S,D) in [-W,W]; DP iff s<0 iff (s mod q) in {W+1..2W}
    neg = np.zeros(q, dtype=np.int64)
    neg[W + 1:] = 1
    ghat = np.array([sum(int(neg[r]) * pow(om, (-j * r) % q, p) for r in range(q)) % p for j in range(q)],
                    dtype=np.int64)
    dp_acc = np.zeros((n, n), dtype=np.int64)
    nh_acc = np.zeros((n, n), dtype=np.int64)       # #N in H(S,D):  w(S,N)+d(N,D)-d(S,D) == 0 (mod q)
    Wm = np.zeros((n, n), dtype=np.int64)
    for S in range(n):
        for N, w in adj[S].items():
            Wm[S, N] = w % q
    RT = R.T  # R[N,S] for undirected equals R[S,N]
    for j in range(q):
        Aj = (Adj * powtab[(-j * RT) % q]) % p          # A_j[S,N] = om^{-j d(N,S)} [N~S]
        Bj = powtab[(j * R) % q]                        # B_j[N,D] = om^{j d(N,D)}
        Cj = _mm_mod(Aj, Bj, p)
        phase = powtab[(-j * R) % q]                    # om^{-j d(S,D)}
        zero_cnt = (zero_cnt + Cj * phase) % p
        # DP: sum_N [ (d(N,D)-d(S,D)) mod q in neg ] = 1/q sum_j ghat_j sum_N om^{j(d(N,D)-d(S,D))}
        Cdp = _mm_mod(Adj, Bj, p)
        dp_acc = (dp_acc + ghat[j] * (Cdp * phase % p)) % p
        Ahj = (Adj * powtab[(j * Wm) % q]) % p
        nh_acc = (nh_acc + _mm_mod(Ahj, Bj, p) * phase) % p
    zero_cnt = zero_cnt * invq % p
    dp = dp_acc * invq % p
    deg = Adj.sum(1)
    lfc = deg[:, None] - zero_cnt
    np.fill_diagonal(lfc, 0)
    np.fill_diagonal(dp, 0)
    nh = nh_acc * invq % p
    np.fill_diagonal(nh, 0)
    if return_nh:
        return lfc, dp, nh
    return lfc, dp


# ----------------------------------------------------------------------------
# remote LFA node protection (RFC 7490 / RFC 8102), undirected graphs
# ----------------------------------------------------------------------------
def _rlfa_common(adj, S, cnt):
    n = len(adj)
    dS = dijkstra(adj, S, cnt)
    nbr = list(adj[S].keys())
    dist_from = {N: dijkstra(adj, N, cnt) for N in nbr}   # neighbor SPFs (also used as E's SPF)
    return n, dS, nbr, dist_from


def _pq_node(adj, S, E, n, dS, nbr, dist_from):
    dE = dist_from[E]
    Q = [Y for Y in range(n) if dE[Y] < dS[Y] + dS[E]]                       # RFC 7490 Q-space (undirected)
    EP = set()
    for Y in range(n):
        for N in nbr:
            if N != E and dist_from[N][Y] < dist_from[N][E] + dE[Y]:          # RFC 8102 node-protecting ext. P-space
                EP.add(Y)
                break
    return [Y for Y in Q if Y in EP and Y not in (S, E)]


def rlfa_node_rfc8102(adj, S):
    """Baseline: forward SPF rooted at every candidate PQ node (RFC 8102 Sec. 2.3.2)."""
    cnt = Counter()
    n, dS, nbr, dist_from = _rlfa_common(adj, S, cnt)
    out = {}
    for E in nbr:
        dE = dist_from[E]
        PQ = _pq_node(adj, S, E, n, dS, nbr, dist_from)
        dests = [Dd for Dd in range(n) if Dd not in (S, E) and adj[S][E] + dE[Dd] == dS[Dd]]
        rows = {Y: dijkstra(adj, Y, cnt) for Y in PQ}
        for Dd in dests:
            best = None
            for Y in PQ:
                m = dE[Y] + dE[Dd] - rows[Y][Dd]
                if m > 0 and (best is None or (m, -Y) > (best[0], -best[1])):
                    best = (m, Y)
            out[(E, Dd)] = best
    return out, cnt


def rlfa_node_batched(adj, S):
    """Proposed: one anchor-escape multi-source search per failed neighbour E."""
    cnt = Counter()
    n, dS, nbr, dist_from = _rlfa_common(adj, S, cnt)
    out = {}
    for E in nbr:
        dE = dist_from[E]
        PQ = _pq_node(adj, S, E, n, dS, nbr, dist_from)
        dests = [Dd for Dd in range(n) if Dd not in (S, E) and adj[S][E] + dE[Dd] == dS[Dd]]
        if not PQ:
            for Dd in dests:
                out[(E, Dd)] = None
            continue
        K = max(dE[Y] for Y in PQ)
        # rank 1 suffices for max margin; ties broken toward the smaller id, as in the baseline
        lab = multi_source_topr(adj, {Y: K - dE[Y] for Y in PQ}, 1, cnt)
        for Dd in dests:
            g, Y = lab[Dd][0]
            m = K + dE[Dd] - g
            out[(E, Dd)] = (m, Y) if m > 0 else None
    return out, cnt


def rlfa_link_pq_naive(adj, D):
    """Brute force: for every arc (S,E), the number of link-protecting PQ nodes
    Y not in {S,E}: Y in extended P-space (exists N in N(S)\\{E}: d(N,Y) < d(N,S)+d(S,Y))
    and Y in Q-space (d(Y,E) < d(Y,S)+d(S,E))."""
    n = len(adj)
    out = {}
    for S in range(n):
        for E in adj[S]:
            c = 0
            for Y in range(n):
                if Y in (S, E):
                    continue
                q = D[Y, E] < D[Y, S] + D[S, E]
                ep = any(D[N, Y] < D[N, S] + D[S, Y] for N in adj[S] if N != E)
                c += q and ep
            out[(S, E)] = c
    return out


def rlfa_link_pq_algebraic(adj, Dmat, W, lfc):
    """Theorem C.  Undirected, weights in [1,W].  Uses
       PQ(S,E) = { Y in Q(S,E) : lfc[S,Y] >= 2 }   (Lemma: Q-membership == E is LFC for Y)
    and q = 2W+1 matrix products over F_p."""
    n = len(adj)
    q = 2 * W + 1
    p = _prime_1_mod(q, max(n, q) + 1)
    om = _root_of_unity(q, p)
    R = Dmat.astype(np.int64) % q
    M = (lfc >= 2).astype(np.int64)
    np.fill_diagonal(M, 0)
    powtab = np.array([pow(om, e, p) for e in range(q)], dtype=np.int64)
    acc = np.zeros((n, n), dtype=np.int64)
    for j in range(q):
        Aj = M * powtab[(-j * R) % q] % p               # M(S,Y) om^{-j d(S,Y)}
        Bj = powtab[(j * R) % q]                         # om^{j d(Y,E)}
        acc = (acc + _mm_mod(Aj, Bj, p) * powtab[(-j * R) % q]) % p   # * om^{-j d(S,E)}
    zero = acc * pow(q, p - 2, p) % p                    # #Y with M=1 and t==0  (Y not in Q)
    tot = M.sum(1)[:, None] - zero                       # #Y with M=1 and Y in Q
    out = {}
    for S in range(n):
        for E in adj[S]:
            out[(S, E)] = int(tot[S, E] - M[S, E])       # remove Y = E (always in Q); Y = S has M = 0
    return out

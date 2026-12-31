"""Exhaustive randomized checks of every exact claim against a brute-force oracle.

Run:  python3 -I test_lfa.py [trials]
"""
import random
import sys
import itertools
import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from lfa import *  # noqa


def rand_graph(n, p, W, directed=False, zero=False, rng=random):
    adj = [dict() for _ in range(n)]
    order = list(range(n))
    rng.shuffle(order)
    edges = set()
    for i in range(1, n):  # spanning tree for connectivity
        edges.add((order[rng.randrange(i)], order[i]))
    for u, v in itertools.combinations(range(n), 2):
        if rng.random() < p:
            edges.add((u, v))
    lo = 0 if zero else 1
    for u, v in edges:
        if directed:
            adj[u][v] = rng.randint(lo, W)
            adj[v][u] = rng.randint(lo, W)
        else:
            w = rng.randint(lo, W)
            adj[u][v] = w
            adj[v][u] = w
    return adj


def check_topr(trials, rng):
    for _ in range(trials):
        n = rng.randint(2, 12)
        adj = rand_graph(n, rng.random(), rng.choice([1, 2, 5]), directed=rng.random() < .5,
                         zero=rng.random() < .5, rng=rng)
        D = apsp_fw(adj)
        k = rng.randint(1, n)
        src = rng.sample(range(n), k)
        seeds = {a: rng.randint(0, 6) for a in src}
        r = rng.randint(1, k)
        best = multi_source_topr(adj, seeds, r)
        for v in range(n):
            truth = sorted((seeds[a] + D[a, v], a) for a in src if D[a, v] < INF)[:r]
            assert [(float(l), a) for l, a in best[v]] == [(float(l), a) for l, a in truth], (v, best[v], truth)


def check_anchor_escape(trials, rng):
    for _ in range(trials):
        n = rng.randint(2, 12)
        directed = rng.random() < .5
        adj = rand_graph(n, rng.random(), rng.choice([1, 3, 9]), directed=directed, zero=rng.random() < .3, rng=rng)
        D = apsp_fw(adj)
        F = rng.randrange(n)
        A = rng.sample(range(n), rng.randint(1, n))
        K = max(D[a, F] for a in A)
        lab = multi_source_topr(adj, {a: K - D[a, F] for a in A}, 1)
        for v in range(n):
            g = lab[v][0][0]
            truth = max(D[a, F] + D[F, v] - D[a, v] for a in A)
            assert K + D[F, v] - g == truth


def check_potential_lfc(trials, rng):
    for _ in range(trials):
        n = rng.randint(3, 12)
        directed = rng.random() < .5
        adj = rand_graph(n, rng.random(), rng.choice([1, 4, 10]), directed=directed, rng=rng)
        D = apsp_fw(adj)
        S = rng.randrange(n)
        h = D[S]
        red = [{v: w + h[u] - h[v] for v, w in adj[u].items()} for u in range(n)]
        assert all(w >= 0 for nb in red for w in nb.values())
        Dr = apsp_fw(red)
        for N in adj[S]:
            R = D[N, S] + h[N]
            if not directed:
                assert R <= 2 * adj[S][N]
            for Dd in range(n):
                assert (Dr[N, Dd] < R) == (D[N, Dd] < D[N, S] + D[S, Dd])


def check_node_implies_lfc(trials, rng):
    for _ in range(trials):
        n = rng.randint(3, 12)
        adj = rand_graph(n, rng.random(), 6, directed=rng.random() < .5, rng=rng)
        D = apsp_fw(adj)
        for S in range(n):
            for Dd in range(n):
                if Dd == S:
                    continue
                for E in adj[S]:
                    if adj[S][E] + D[E, Dd] != D[S, Dd]:
                        continue
                    for N in adj[S]:
                        if D[N, Dd] < D[N, E] + D[E, Dd]:
                            assert D[N, Dd] < D[N, S] + D[S, Dd]


def check_primary_always_lfc(trials, rng):
    # Lemma used by Theorem B: with positive weights every primary next hop satisfies LFC
    for _ in range(trials):
        n = rng.randint(2, 12)
        adj = rand_graph(n, rng.random(), 7, directed=rng.random() < .5, rng=rng)
        D = apsp_fw(adj)
        for S in range(n):
            for Dd in range(n):
                if S == Dd:
                    continue
                for E in primary_nexthops(adj, D, S, Dd):
                    assert D[E, Dd] < D[E, S] + D[S, Dd]


def check_coverage(trials, rng):
    for _ in range(trials):
        n = rng.randint(2, 14)
        W = rng.choice([1, 2, 3, 7, 15])
        adj = rand_graph(n, rng.random(), W, rng=rng)
        D = apsp_fw(adj)
        lfc, dp = coverage_naive(adj, D)
        # brute force
        for S in range(n):
            for Dd in range(n):
                if S == Dd:
                    continue
                bl = sum(D[N, Dd] < D[N, S] + D[S, Dd] for N in adj[S])
                bd = sum(D[N, Dd] < D[S, Dd] for N in adj[S])
                assert lfc[S, Dd] == bl and dp[S, Dd] == bd
        # Theorem B
        lfc2, dp2, nh2 = coverage_algebraic(adj, D, W, return_nh=True)
        assert (lfc2 == lfc).all() and (dp2 == dp).all()
        for S in range(n):
            for Dd in range(n):
                if S != Dd:
                    assert nh2[S, Dd] == len(primary_nexthops(adj, D, S, Dd))
        # Theorem A: exclude the smallest-id primary next hop
        excl = np.full((n, n), -1, dtype=np.int64)
        for S in range(n):
            for Dd in range(n):
                if S != Dd:
                    excl[S, Dd] = min(primary_nexthops(adj, D, S, Dd))
        margin, wit = coverage_minplus_bitsplit(adj, D, excl)
        for S in range(n):
            for Dd in range(n):
                if S == Dd:
                    continue
                cands = [D[N, S] + D[S, Dd] - D[N, Dd] for N in adj[S] if N != excl[S, Dd]]
                truth = max(cands) if cands else -INF
                assert margin[S, Dd] == truth
                if cands:
                    N = wit[S, Dd]
                    assert N != excl[S, Dd] and N in adj[S] and D[N, S] + D[S, Dd] - D[N, Dd] == truth
                # count criterion of Theorem B:  alternate exists  <=>  lfc >= 2
                assert (truth > 0) == (lfc[S, Dd] >= 2)


def check_rlfa(trials, rng):
    for _ in range(trials):
        n = rng.randint(3, 16)
        adj = rand_graph(n, rng.random() * .6, rng.choice([1, 2, 10]), rng=rng)
        for S in range(n):
            a, _ = rlfa_node_rfc8102(adj, S)
            b, _ = rlfa_node_batched(adj, S)
            assert a == b, (S, a, b)


def check_rlfa_link_coverage(trials, rng):
    for _ in range(trials):
        n = rng.randint(2, 14)
        W = rng.choice([1, 2, 3, 7])
        adj = rand_graph(n, rng.random(), W, rng=rng)
        D = apsp_fw(adj)
        # Lemma C.1: in undirected graphs, Y in Q(S,E)  <=>  E satisfies LFC at S for destination Y
        for S in range(n):
            for E in adj[S]:
                for Y in range(n):
                    assert (D[Y, E] < D[Y, S] + D[S, E]) == (D[E, Y] < D[E, S] + D[S, Y])
        lfc, _ = coverage_naive(adj, D)
        assert rlfa_link_pq_naive(adj, D) == rlfa_link_pq_algebraic(adj, D, W, lfc)


def check_meanwidth(trials, rng):
    # Lemma: total length of any connected network spanning terminals >= half-perimeter
    # of the convex hull of the terminals (planar case, Cauchy-Crofton).  Checked on random
    # spanning trees of random terminal sets with Steiner points.
    import math
    def hull(pts):
        pts = sorted(set(pts))
        if len(pts) <= 2:
            return pts
        cr = lambda o, a, b: (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
        lo, up = [], []
        for p in pts:
            while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
            lo.append(p)
        for p in reversed(pts):
            while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
            up.append(p)
        return lo[:-1] + up[:-1]
    for _ in range(trials):
        T = [(rng.random(), rng.random()) for _ in range(rng.randint(2, 6))]
        St = [(rng.random(), rng.random()) for _ in range(rng.randint(0, 4))]
        P = T + St
        # random spanning tree on all points
        order = list(range(len(P))); rng.shuffle(order)
        L = sum(math.dist(P[order[i]], P[order[rng.randrange(i)]]) for i in range(1, len(P)))
        H = hull(T)
        per = sum(math.dist(H[i], H[(i+1) % len(H)]) for i in range(len(H))) if len(H) > 1 else 0
        half = per / 2 if len(H) > 2 else (math.dist(H[0], H[1]) if len(H) == 2 else 0)
        assert L >= half - 1e-12


if __name__ == "__main__":
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = random.Random(20261231)
    for f in [check_topr, check_anchor_escape, check_potential_lfc, check_node_implies_lfc,
              check_primary_always_lfc, check_coverage, check_rlfa, check_rlfa_link_coverage, check_meanwidth]:
        t = trials if f is not check_rlfa else max(1, trials // 3)
        f(t, rng)
        print(f"{f.__name__:28s} OK  ({t} random instances)")

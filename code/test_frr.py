"""Exactness tests for frr.py against an independent Floyd-Warshall oracle.
Run:  python3 -I test_frr.py [trials]"""
import random, sys, itertools, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frr import *  # noqa


def rand_graph(n, p, W, directed, rng):
    adj = [dict() for _ in range(n)]
    order = list(range(n)); rng.shuffle(order)
    edges = {(order[rng.randrange(i)], order[i]) for i in range(1, n)}
    for u, v in itertools.combinations(range(n), 2):
        if rng.random() < p:
            edges.add((u, v))
    for u, v in edges:
        a = rng.randint(1, W); b = rng.randint(1, W) if directed else a
        adj[u][v] = a; adj[v][u] = b
    return adj


def fw(adj):
    n = len(adj)
    D = [[INF] * n for _ in range(n)]
    for u in range(n):
        D[u][u] = 0
        for v, w in adj[u].items():
            D[u][v] = w
    for k in range(n):
        Dk = D[k]
        for i in range(n):
            dik = D[i][k]
            if dik == INF: continue
            Di = D[i]
            for j in range(n):
                if dik + Dk[j] < Di[j]:
                    Di[j] = dik + Dk[j]
    return D


def oracle(adj, S, D):
    n = len(adj); nb = sorted(adj[S])
    nh = [frozenset(E for E in nb if adj[S][E] + D[E][v] == D[S][v]) for v in range(n)]
    out = {"lfa": {}, "np": {}, "pq_link": {}, "pq_node": {}, "rnp": {}, "pq_link_choice": {}}
    def best(vals):
        b = None
        for m, who in vals:
            if m > 0 and (b is None or m > b[0] or (m == b[0] and who < b[1])): b = (m, who)
        return b
    for E in nb:
        Q = [Y for Y in range(n) if Y not in (S, E) and D[Y][E] < D[Y][S] + D[S][E]]
        out["pq_link"][E] = frozenset(Y for Y in Q if any(N != E and D[N][Y] < D[N][S] + D[S][Y] for N in nb))
        out["pq_node"][E] = frozenset(Y for Y in Q if any(N != E and D[N][Y] < D[N][E] + D[E][Y] for N in nb))
        out["pq_link_choice"][E] = min(((D[S][Y], Y) for Y in out["pq_link"][E]), default=None)
    for Dd in range(n):
        if Dd == S: continue
        for E in nh[Dd]:
            out["lfa"][(E, Dd)] = best((D[N][S] + D[S][Dd] - D[N][Dd], N) for N in nb if N != E)
            out["np"][(E, Dd)] = best((D[N][E] + D[E][Dd] - D[N][Dd], N) for N in nb if N != E)
            if Dd != E and out["np"][(E, Dd)] is None:
                out["rnp"][(E, Dd)] = best((min(D[Y][Ep] + D[Ep][Dd] - D[Y][Dd] for Ep in nh[Dd]), Y)
                                           for Y in out["pq_node"][E])
    return out, nh


KEYS = ["lfa", "np", "pq_link", "pq_link_choice", "pq_node", "rnp"]


def check_pipelines(trials, rng, directed):
    stats = dict(pairs=0, rnp=0, skipped=0, searches=0)
    for _ in range(trials):
        n = rng.randint(3, 13)
        adj = rand_graph(n, rng.random() * rng.choice([.2, .6, 1]), rng.choice([1, 2, 3, 9, 40]), directed, rng)
        radj = reverse_graph(adj)
        D = fw(adj)
        for S in range(n):
            ref, nh = oracle(adj, S, D)
            a, _ = rfc_pipeline(adj, S, radj, undirected=not directed)
            for kk in KEYS:
                assert a[kk] == ref[kk], ("rfc", kk, S)
            for rows in ("grouped", "single"):
                b, _ = slack_pipeline(adj, S, radj, undirected=not directed, rows=rows)
                for kk in KEYS:
                    assert b[kk] == ref[kk], ("slack", rows, kk, S, b[kk], ref[kk])
            if not directed:
                c, wk = slack_pipeline(adj, S, radj, contract="exists")
                stats["skipped"] += wk.skipped
                for kk in KEYS[:-1]:
                    assert c[kk] == ref[kk]
                assert c["rnp"].keys() == ref["rnp"].keys()
                for (E, Dd), val in c["rnp"].items():
                    assert (val is None) == (ref["rnp"][(E, Dd)] is None), (S, E, Dd)
                    stats["pairs"] += 1
                    if val is not None:
                        Y = val[1]; stats["rnp"] += 1
                        assert Y in ref["pq_node"][E]
                        assert all(D[Y][Dd] < D[Y][Ep] + D[Ep][Dd] for Ep in nh[Dd])
                o, _ = best_lfa_one_search(adj, S)
                assert o == ref["lfa"]
    return stats


def structured_graphs():
    """ECMP-rich families: grids, tori, hypercubes, complete bipartite graphs, ladders."""
    out = []
    def und(n, edges, w=None):
        adj = [dict() for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            c = 1 if w is None else w[i % len(w)]
            adj[u][v] = c; adj[v][u] = c
        return adj
    for a, b in ((2, 3), (3, 3), (3, 4), (2, 6)):
        e = [(i * b + j, i * b + j + 1) for i in range(a) for j in range(b - 1)]
        e += [(i * b + j, (i + 1) * b + j) for i in range(a - 1) for j in range(b)]
        out.append(und(a * b, e)); out.append(und(a * b, e, [1, 2])); out.append(und(a * b, e, [2, 1, 1]))
        t = e + [(i * b, i * b + b - 1) for i in range(a) if b > 2] + [(j, (a - 1) * b + j) for j in range(b) if a > 2]
        out.append(und(a * b, sorted(set(t))))
    for d in (2, 3):
        out.append(und(1 << d, [(x, x | (1 << i)) for x in range(1 << d) for i in range(d) if not x & (1 << i)]))
    for a, b in ((2, 3), (3, 3), (2, 5)):
        out.append(und(a + b, [(i, a + j) for i in range(a) for j in range(b)]))
    return out


def check_ecmp(trials, rng):
    """Equal-cost multipath: every output of both pipelines equals the oracle on tie-rich graphs,
    and the node-protecting remote witness avoids EVERY primary next hop of its destination."""
    st = dict(graphs=0, dest=0, dest_ecmp=0, max_width=1, rnp_queries_ecmp=0, rnp_found_ecmp=0)
    graphs = structured_graphs()
    for _ in range(trials):
        n = rng.randint(4, 12)
        graphs.append(rand_graph(n, rng.random() * rng.choice([.3, .6, 1]), rng.choice([1, 1, 2]), False, rng))
    for adj in graphs:
        n = len(adj); st["graphs"] += 1
        radj = reverse_graph(adj)
        D = fw(adj)
        for S in range(n):
            ref, nh = oracle(adj, S, D)
            a, _ = rfc_pipeline(adj, S, radj)
            for kk in KEYS:
                assert a[kk] == ref[kk], ("rfc", kk, S)
            for rows in ("grouped", "single"):
                b, _ = slack_pipeline(adj, S, radj, rows=rows)
                for kk in KEYS:
                    assert b[kk] == ref[kk], ("slack", rows, kk, S)
            o, _ = best_lfa_one_search(adj, S)
            assert o == ref["lfa"]
            for Dd in range(n):
                if Dd == S or not nh[Dd]:
                    continue
                st["dest"] += 1
                if len(nh[Dd]) >= 2:
                    st["dest_ecmp"] += 1
                    st["max_width"] = max(st["max_width"], len(nh[Dd]))
            for (E, Dd), val in b["rnp"].items():
                if len(nh[Dd]) >= 2:
                    st["rnp_queries_ecmp"] += 1
                    if val is not None:
                        st["rnp_found_ecmp"] += 1
                        Y = val[1]
                        assert all(D[Y][Dd] < D[Y][Ep] + D[Ep][Dd] for Ep in nh[Dd])
    return st


def check_identities(trials, rng):
    """Ball theorem, descent identity, slack decomposition, bounded slack, branch lemma, PQ composition."""
    for _ in range(trials):
        directed = rng.random() < .5
        n = rng.randint(3, 12)
        adj = rand_graph(n, rng.random(), rng.choice([1, 2, 5, 30]), directed, rng)
        radj = reverse_graph(adj)
        D = fw(adj)
        for S in range(n):
            h = D[S]
            # reduced distance d'(X,v)
            dp = lambda X, v: D[X][v] + h[X] - h[v]
            sl = lambda A, X, v: D[X][A] + D[A][v] - D[X][v]
            nh, parent, top, br = spt_info(radj, S, h)
            for Dd in range(n):
                if Dd == S: continue
                anc = [A for A in range(n) if A != Dd and h[A] + D[A][Dd] == h[Dd]]    # nodes on shortest S-Dd paths
                for X in range(n):
                    for A in anc:
                        assert sl(A, X, Dd) == sl(S, X, Dd) - sl(S, X, A) == dp(X, A) - dp(X, Dd)   # descent identity
                    sub = rng.sample(anc, rng.randint(1, len(anc)))
                    assert all(D[X][Dd] < D[X][A] + D[A][Dd] for A in sub) == (dp(X, Dd) < min(dp(X, A) for A in sub))
                    # hierarchy: slack w.r.t. S is monotone along shortest paths from S
                    for A in anc:
                        assert sl(S, X, A) <= sl(S, X, Dd)
            for N in adj[S]:
                for v in range(n):
                    s = sl(S, N, v)
                    assert 0 <= s <= D[N][S] + h[N]
                    assert D[N][v] == D[N][S] + h[v] - s                                   # slack decomposition
                    if not directed:
                        assert s <= 2 * adj[S][N]                                           # bounded slack
            if directed:
                continue
            nb = sorted(adj[S])
            L = [sum(1 for N in nb if sl(S, N, v) > 0) for v in range(n)]
            for E in nb:
                Q = {Y for Y in range(n) if D[Y][E] < D[Y][S] + D[S][E]}
                assert Q == {Y for Y in range(n) if sl(S, E, Y) > 0}                        # Q-space identity
                PQ = {Y for Y in Q if Y not in (S, E) and any(N != E and sl(S, N, Y) > 0 for N in nb)}
                TE = {Y for Y in range(n) if E in nh[Y]}
                assert PQ == {Y for Y in Q if Y not in (S, E) and (E not in nh[Y] or L[Y] >= 2)}   # PQ composition
                # existence characterisation
                assert (len(PQ) > 0) == (any(L[Y] >= 2 for Y in TE - {E}) or any(Y not in TE for Y in Q - {S, E}))
                # node-protecting extended P-space from slacks only
                for Y in range(n):
                    if Y in (S, E): continue
                    lhs = any(N != E and D[N][Y] < D[N][E] + D[E][Y] for N in nb)
                    rhs = any(N != E and sl(S, N, Y) - sl(S, N, E) > sl(S, E, Y) - 2 * h[E] for N in nb)
                    assert lhs == rhs
                # branch lemma
                for Y in range(n):
                    for Dd in range(n):
                        if top[Y] == E == top[Dd] and br[Y] != -1 and br[Y] == br[Dd]:
                            assert sl(E, Y, Dd) >= 2 * (h[br[Y]] - h[E]) > 0
            # unit weights: LFC <=> reachable by a descending path with at most one level edge
            if all(w == 1 for a in adj for w in a.values()):
                for N in nb:
                    reach0 = {N}; stack = [N]
                    while stack:
                        u = stack.pop()
                        for v in adj[u]:
                            if h[v] == h[u] + 1 and v not in reach0:
                                reach0.add(v); stack.append(v)
                    reach1 = set(reach0); stack = [v for u in reach0 for v in adj[u] if h[v] == h[u]]
                    reach1 |= set(stack)
                    while stack:
                        u = stack.pop()
                        for v in adj[u]:
                            if h[v] == h[u] + 1 and v not in reach1:
                                reach1.add(v); stack.append(v)
                    for v in range(n):
                        if v == S: continue
                        assert (v in reach1) == (sl(S, N, v) > 0)
                        assert (v in reach0) == (D[N][v] < h[v])                           # downstream
                    for Dd in range(n):
                        if Dd == S: continue
                        for E in nh[Dd]:
                            if N == E or Dd == E: continue
                            npv = D[N][Dd] < D[N][E] + D[E][Dd]
                            assert npv == ((Dd in reach0) or (Dd in reach1 and E not in adj[N]))


def check_hop_masks(trials, rng):
    """hop_masks (BFS + two OR passes) against the definition on unit-weight graphs."""
    from frr import hop_masks
    for _ in range(trials):
        n = rng.randint(2, 18)
        adj = rand_graph(n, rng.random(), 1, False, rng)
        d = fw(adj)
        for S in range(n):
            nbrs = sorted(adj[S])
            h, order, m0, m1, adjmask = hop_masks(adj, S)
            assert h == d[S]
            for D in range(n):
                if D == S:
                    continue
                prim = sum(1 << i for i, N in enumerate(nbrs) if 1 + d[N][D] == d[S][D])
                lfc = sum(1 << i for i, N in enumerate(nbrs) if d[N][D] < d[N][S] + d[S][D])
                assert m0[D] == prim and m1[D] == lfc, (S, D)
                for ie, E in enumerate(nbrs):
                    if not (prim >> ie) & 1 or D == E:
                        continue
                    npset = sum(1 << i for i, N in enumerate(nbrs)
                                if N != E and d[N][D] < d[N][E] + d[E][D])
                    assert npset == (m0[D] | (m1[D] & ~adjmask[E])) & ~(1 << ie), (S, E, D)
    return f"({trials} unit-weight graphs, every router)"


def check_pathwalk(trials, rng):
    """The patent-style baseline: existence equals the oracle and every witness is valid."""
    from frr import pathwalk_pipeline
    cnt = 0
    for _ in range(trials):
        n = rng.randint(2, 14); W = rng.choice([1, 2, 5, 30])
        adj = rand_graph(n, rng.random() * 0.6, W, False, rng)
        d = fw(adj)
        for S in range(n):
            ref, nh = oracle(adj, S, d)
            for gen in (True, False):
                out, wk = pathwalk_pipeline(adj, S, generous=gen)
                for kk in ("lfa", "np", "pq_link", "pq_node", "pq_link_choice"):
                    assert out[kk] == ref[kk], (kk, S)
                assert set(out["rnp"]) == set(ref["rnp"])
                for (E, Dd), v in out["rnp"].items():
                    assert (v is None) == (ref["rnp"][(E, Dd)] is None), (S, E, Dd, gen)
                    if v is not None:
                        Y = v[1]; cnt += 1
                        assert Y in ref["pq_node"][E]
                        assert all(d[Y][Dd] < d[Y][Ep] + d[Ep][Dd] for Ep in nh[Dd])
    return f"({trials} graphs, every router, {cnt} witnesses verified)"


def check_three_balls(trials, rng):
    """Proposition 'three balls', the general branch lemma, and the landmark refutation rule."""
    for _ in range(trials):
        n = rng.randint(2, 11)
        for directed in (False, True):
            adj = rand_graph(n, rng.random(), rng.choice([1, 2, 7, 30]), directed, rng)
            d = fw(adj)
            for S in range(n):
                h = d[S]; g = [d[v][S] for v in range(n)]
                dr = lambda X, v: d[X][v] + h[X] - h[v]
                for N in adj[S]:
                    for Dd in range(n):
                        if Dd == S: continue
                        assert (d[N][Dd] < h[Dd]) == (dr(N, Dd) < h[N])                       # downstream ball
                        assert (d[N][Dd] < d[N][S] + h[Dd]) == (dr(N, Dd) < g[N] + h[N])      # loop-free ball
                        for E in adj[S]:
                            if adj[S][E] + d[E][Dd] == h[Dd]:
                                assert (d[N][Dd] < d[N][E] + d[E][Dd]) == (dr(N, Dd) < dr(N, E))   # node-protecting ball
                                assert dr(N, E) <= g[N] + h[N]
                        # a 1-Lipschitz landmark coordinate can only refute loop-freeness
                        for Lm in range(n):
                            if not directed and abs(d[Lm][N] - d[Lm][Dd]) >= d[N][S] + h[Dd]:
                                assert not d[N][Dd] < d[N][S] + h[Dd]
            if directed:
                continue
            for E in range(n):                                                               # general branch lemma
                for b in range(n):
                    if b == E: continue
                    for Y in range(n):
                        if d[Y][b] + d[b][E] != d[Y][E]: continue
                        for Dd in range(n):
                            if d[Dd][b] + d[b][E] == d[Dd][E]:
                                assert d[Y][E] + d[E][Dd] - d[Y][Dd] >= 2 * d[b][E] > 0
    return f"({trials} graphs, directed and undirected)"


if __name__ == "__main__":
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(31122026)
    check_identities(trials, rng); print(f"identities                   OK  ({trials} graphs, every router)")
    s = check_pipelines(trials, rng, False); print(f"pipelines, undirected        OK  ({trials} graphs, every router)  {s}")
    s = check_pipelines(trials, rng, True); print(f"pipelines, directed          OK  ({trials} graphs, every router)")
    s = check_hop_masks(2 * trials, rng); print(f"hop-count bitmask passes     OK  {s}")
    s = check_pathwalk(trials, rng); print(f"path-walk baseline           OK  {s}")
    s = check_three_balls(trials, rng); print(f"three balls, branch lemma    OK  {s}")
    s = check_ecmp(trials, random.Random(5)); print(f"equal-cost multipath         OK  {s}")

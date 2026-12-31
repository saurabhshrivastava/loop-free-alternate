"""TI-LFA (RFC 9855) repair paths for one router S from the slack calculus.

For every neighbour E that is a primary next hop, and every destination D routed through E, the
point of local repair S needs the post-convergence path (shortest path after the failure of the link
S-E, or of the node E) and, on that path, the last P node and the first Q node (RFC 9855, Section 4-5).

This module computes them from
  * the SPF of S and the slack rows of its neighbours (one sweep), and
  * one local search per protected element that visits only the routers whose distance from S changes.
No SPF is run from a neighbour, from a destination or on a post-failure topology.  The tests are

  y in P'(first hop N1, X):  link  sigma_S(N1, y) > 0            node  d(N1,y) < d(N1,E) + d(E,y)
  x in Q(D, X):              link  new(D) - new(x) < h(x) + h(D)  node  new(D) - new(x) < d(E,x) + d(E,D)

with new(.) the post-convergence distance from S and d(N, .) = h(N) + h(.) - sigma_S(N, .) read from
the rows.  For link protection the answer is also given in closed form (function link_rule) without
walking the path.

Local shared-risk groups (RFC 9855: links of S that fail together).  A group G is a set of neighbours of
S; the failure removes the links S-E for all E in G.  The affected routers are those with nh(D) inside G,
the local search is the same with all these links excluded, and the two tests are those of link
protection, unchanged: every walk through a failed link passes through S, so its length is at least
h(x) + h(D), and this is attained when a primary next hop of D is in G.  Groups that do not overlap have
disjoint affected sets.  The closed form does not carry over: routers of the affected set on the new
path need not be in the Q-space of D, so the path is walked as for node protection.

`python3 -I code/tilfa.py` checks everything against a brute-force oracle.
Undirected networks with positive integer costs, as in lfa_reference.py.
"""
import heapq, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L


def spf_next_hops(adj, S, stats):
    """Dijkstra from S that also returns the set of primary next hops of every router (inherited when
    an arc is relaxed).  Same arc scans as lfa_reference.spf."""
    n = len(adj)
    best, done, nh = [None] * n, [False] * n, [set() for _ in range(n)]
    best[S] = 0
    pq = [(0, S)]
    while pq:
        d, v = heapq.heappop(pq)
        if done[v]:
            continue
        done[v] = True
        for z, w in adj[v].items():
            stats["scans"] += 1
            if done[z]:
                continue
            first = {z} if v == S else nh[v]
            if best[z] is None or d + w < best[z]:
                best[z], nh[z] = d + w, set(first)
                heapq.heappush(pq, (d + w, z))
            elif d + w == best[z]:
                nh[z] |= first
    stats["spf"] += 1
    return best, [sorted(x) for x in nh]


def tilfa(adj, S, check_rule=True, groups=(), modes=("link", "node", "srlg"), rows=True):
    """groups: sets of neighbours of S whose links to S fail together; out["srlg"][i, D] is the repair of
    D for the failure of groups[i].  modes: the protection modes to compute (all by default).
    rows=False (link protection only): no slack rows are computed; the P node is then taken in the
    P-space of S itself (the routers outside the affected set) and not in the extended P-space of the
    first hop, so a repair can need two segments where the rows find one.  Costs and Q nodes are the same."""
    stats = {"spf": 0, "scans": 0, "searches": 0, "walk": 0}
    n, nbrs = len(adj), sorted(adj[S])
    if rows:
        h = L.spf(adj, S, stats)
        slack = L.grouped_sweep(adj, h, nbrs, stats)
        sig = lambda N, v: slack[v].get(N, 0)
        nh = [[E for E in nbrs if adj[S][E] == h[E] and sig(E, D) == 2 * h[E]] for D in range(n)]
    else:
        assert tuple(modes) == ("link",), "without rows only link protection is computed"
        h, nh = spf_next_hops(adj, S, stats)
        sig = lambda N, v: 0
    dN = lambda N, v: h[N] + h[v] - sig(N, v)                  # d(N, v) for a neighbour N of S
    # thru[D]: bit of every neighbour that lies on ALL shortest paths from S to D (one pass, k-bit masks)
    bit = {E: 1 << i for i, E in enumerate(nbrs)}
    thru = [0] * n
    for D in sorted(range(n), key=h.__getitem__) if "node" in modes else ():
        if D == S:
            continue
        m = -1
        for u, w in adj[D].items():
            stats["scans"] += 1
            if h[u] + w == h[D]:
                m &= thru[u]
        thru[D] = m | (bit[D] if D in bit and adj[S][D] == h[D] else 0)
    out = {"link": {}, "node": {}, "srlg": {}}
    for mode in modes:
        for E in (nbrs if mode != "srlg" else range(len(groups))):
            if mode == "srlg":
                G = set(groups[E])
                aff = {D for D in range(n) if nh[D] and set(nh[D]) <= G}
                gone = lambda p, q: p == S and q in G
                routed = lambda D: any(N in G for N in nh[D])  # some primary next hop of D is in the group
            elif adj[S][E] != h[E]:
                continue                                       # E is nobody's primary next hop
            elif mode == "link":
                aff = {D for D in range(n) if nh[D] == [E]}
                gone = lambda p, q: p == S and q == E
                routed = lambda D: E in nh[D]
            else:
                aff = {D for D in range(n) if D != E and thru[D] & bit[E]}
                gone = lambda p, q: p == E
                routed = lambda D: E in nh[D]
            new, par, pq = {}, {}, []                          # local search on the affected routers only
            for q in aff:
                for p, w in adj[q].items():
                    stats["scans"] += 1
                    if p not in aff and not gone(p, q):
                        pq.append((h[p] + w, q, p))
            heapq.heapify(pq)
            while pq:
                x, q, p = heapq.heappop(pq)
                if q in new:
                    continue
                new[q], par[q] = x, p
                for z, w in adj[q].items():
                    stats["scans"] += 1
                    if z in aff and z not in new:
                        heapq.heappush(pq, (x + w, z, q))
            stats["searches"] += 1
            dist = lambda x: new[x] if x in aff else h[x]
            def parent(x):                                     # predecessor on a path that avoids the failure
                if x not in par:
                    par[x] = next(u for u, w in adj[x].items() if h[u] + w == h[x] and u not in aff
                                  and not gone(u, x) and (mode != "node" or u != E))
                return par[x]
            if not rows:
                inP = lambda N1, y: y not in aff               # P-space of S: reached without the link
                inQ = lambda x, D: dist(D) - dist(x) < h[x] + h[D]
            elif mode != "node":                               # a link, or a group of links at S
                inP = lambda N1, y: sig(N1, y) > 0
                inQ = lambda x, D: dist(D) - dist(x) < h[x] + h[D]
            else:
                inP = lambda N1, y: dN(N1, y) < dN(N1, E) + dN(E, y)
                inQ = lambda x, D: dist(D) - dist(x) < dN(E, x) + dN(E, D)
            for D in range(n):
                if D == S or not routed(D) or (mode == "node" and D == E):
                    continue
                if D in aff and D not in new:
                    out[mode][E, D] = None                     # the failure disconnects D
                    continue
                path = [D]
                while path[-1] != S:
                    path.append(parent(path[-1]))
                path.reverse()
                stats["walk"] += len(path)
                N1, t = path[1], len(path) - 1
                i = 1
                while i < t and inP(N1, path[i + 1]):
                    i += 1
                j = t
                while j > 1 and inQ(path[j - 1], D):
                    j -= 1
                segs = 0 if j <= 1 else 1 if j <= i else 1 + (j - i)   # RFC 9855, 5.1 / 5.2 / 5.3-5.4
                out[mode][E, D] = {"cost": dist(D), "path": path, "p": i, "q": j, "segments": segs}
                if check_rule and mode == "link":
                    assert segs == link_rule(h, sig, aff, path, dist(D), D), (S, E, D)
    return out, stats


def link_rule(h, sig, aff, path, new_D, D):
    """Closed form for link protection: number of segments from h, the crossing edge (p, q) of the
    post-convergence path into the affected subtree, and one row entry."""
    if D not in aff:
        return 0                                               # another equal-cost next hop
    c = next(i for i, x in enumerate(path) if x in aff)        # q = path[c], p = path[c - 1]
    p, q, N1 = path[c - 1], path[c], path[1]
    stretch = new_D - h[D]
    if c == 1 or 2 * h[N1] > stretch:
        return 0                                               # the first hop is a loop-free alternate
    if 2 * h[p] > stretch or sig(N1, q) > 0:
        return 1                                               # p, or q, is a PQ node
    return 2                                                   # node segment to p, adjacency segment p -> q


def oracle_check(adj, S, out, groups=()):
    """Definitions of RFC 9855 evaluated with all-pairs distances before and after each failure."""
    import test_frr as T
    n, D0 = len(adj), T.fw(adj)
    cnt = dict(link=0, node=0, srlg=0, disconnected=0, seg=[0, 0, 0, 0], srlg_seg=[0, 0, 0, 0], srlg_inside_not_q=0)
    nh = [[E for E in adj[S] if adj[S][E] + D0[E][D] == D0[S][D]] for D in range(n)]
    for mode in ("link", "node", "srlg"):
        for E in (sorted(adj[S]) if mode != "srlg" else range(len(groups))):
            routed = (lambda D: E in nh[D]) if mode != "srlg" else (lambda D: any(N in groups[E] for N in nh[D]))
            if not any(routed(D) for D in range(n) if D != S):
                continue
            g = [dict(a) for a in adj]
            if mode == "srlg":
                for N in groups[E]:
                    del g[S][N], g[N][S]
                uses = lambda a, b: any(D0[a][S] + adj[S][N] + D0[N][b] == D0[a][b] or
                                        D0[a][N] + adj[S][N] + D0[S][b] == D0[a][b] for N in groups[E])
            elif mode == "link":
                del g[S][E], g[E][S]
                uses = lambda a, b: D0[a][S] + adj[S][E] + D0[E][b] == D0[a][b] or \
                    D0[a][E] + adj[S][E] + D0[S][b] == D0[a][b]
            else:
                for z in list(g[E]):
                    del g[z][E]
                g[E] = {}
                uses = lambda a, b: a == E or b == E or D0[a][E] + D0[E][b] == D0[a][b]
            DX = T.fw(g)
            for D in range(n):
                if D == S or not routed(D) or (mode == "node" and D == E):
                    continue
                r = out[mode][E, D]
                if DX[S][D] >= T.INF:
                    assert r is None
                    cnt["disconnected"] += 1
                    continue
                path = r["path"]
                assert path[0] == S and path[-1] == D and r["cost"] == DX[S][D]
                assert sum(g[a][b] for a, b in zip(path, path[1:])) == DX[S][D]      # a real post-failure path
                N1 = path[1]
                P = [not uses(N1, y) for y in path]            # P-space of the first hop, by definition
                Q = [not uses(x, D) for x in path]             # Q-space of D, by definition
                i = max(k for k in range(1, len(path)) if P[k])
                j = min(k for k in range(len(path)) if Q[k])
                assert all(P[1:i + 1]) and all(Q[j:])          # prefix- and suffix-closed
                assert (r["p"], max(j, 1)) == (i, r["q"]), (mode, S, E, D, r, i, j)
                cnt[mode] += 1
                cnt["seg" if mode != "srlg" else "srlg_seg"][min(r["segments"], 3)] += 1
                if mode == "srlg":                             # why the closed form of link protection fails
                    aff = {v for v in range(n) if nh[v] and set(nh[v]) <= set(groups[E])}
                    cnt["srlg_inside_not_q"] += any(path[k] in aff and not Q[k] for k in range(1, len(path)))
    return cnt


def random_groups(adj, S, rng):
    """Disjoint groups of two or three neighbours of S (possibly none)."""
    nb = sorted(adj[S])
    rng.shuffle(nb)
    groups = []
    while len(nb) >= 2 and rng.random() < 0.8:
        g = rng.choice([2, 2, 3])
        groups.append(frozenset(nb[:g]))
        nb = nb[g:]
    return groups


if __name__ == "__main__":
    rng, grng = random.Random(8), random.Random(81)            # graphs; shared-risk groups
    tot = dict(graphs=0, routers=0, link=0, node=0, srlg=0, disconnected=0, seg=[0, 0, 0, 0],
               srlg_seg=[0, 0, 0, 0], srlg_inside_not_q=0)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    for _ in range(trials):
        n = rng.randint(4, 14)
        adj = L.random_graph(n, rng.randint(1, min(2 * n, (n - 1) * (n - 2) // 2)), rng.choice([1, 2, 3, 9, 30]), rng)
        tot["graphs"] += 1
        for S in range(n):
            groups = random_groups(adj, S, grng)
            out, _ = tilfa(adj, S, groups=groups)
            c = oracle_check(adj, S, out, groups)
            tot["routers"] += 1
            for k in ("link", "node", "srlg", "disconnected", "srlg_inside_not_q"):
                tot[k] += c[k]
            for k in ("seg", "srlg_seg"):
                tot[k] = [a + b for a, b in zip(tot[k], c[k])]
    print("TI-LFA from slack rows equals the RFC 9855 definitions  OK ", tot)

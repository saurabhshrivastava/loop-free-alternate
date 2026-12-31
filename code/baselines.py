"""The six compared methods that the paper describes by pseudocode only (boxes B.14 to B.19),
implemented so that every row of the comparison can be run and counted.

  qspace_poison(adj, S, E)   US 9,444,676     Q-space of E from one SPF rooted at E with poison flags
  iac(adj, S)                Geng et al.      one incremental SPF per neighbour after negating its link
  first_hop_labels(adj, S)   US 7,830,786     one Dijkstra with a label per (router, first hop)
  fixed_runs(adj, S)         US 8,165,121     a fixed number of runs, one candidate alternate per router
  tbfh(adj, S)               Merindol et al.  alternates whose path leaves the primary branch once
  suzuki(adj, S)             Suzuki           TI-LFA egress routers from one SPF per protected link

These are reconstructions from the descriptions we could read (a patent text, an Internet-Draft, a
technical report, a summary), not the authors' code, and they follow the pseudocode boxes line by line.
Where a description leaves a choice open the choice made is stated in the function.  The first three
and the last are exact and are compared with the RFC procedures of lfa_reference.py and with tilfa.py.
fixed_runs and tbfh are heuristics by design (one alternate per destination): every alternate they
return is checked to be a loop-free alternate, and the share of the protectable failures that they
protect is measured (a failure counts as protected if the destination has another primary next hop or
the method returns an alternate for it).

Work is counted as in the rest of the artifact: one unit per arc examined ("scans"); one SPF examines
every arc once, so scans / (number of arcs) is the cost in SPF units.

  python3 -I code/baselines.py [trials]       self-test against the RFC code, then planted errors
  python3 -I code/baselines.py bench [procs]  the 225 topologies -> results/baselines_summary.txt

Undirected networks with positive integer costs, as in lfa_reference.py (so the reverse SPF at S that
some of the methods need is the SPF at S).
"""
import heapq, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L


def spf_tree(adj, S, stats, skip=(), pairs=None):
    """Dijkstra from S with tentative labels.  Returns the distances, the order in which routers are
    settled, the set of primary next hops of every router (inherited when an arc is relaxed) and one
    parent pointer.  Arcs in `skip` are not used.  If `pairs` is a list, every link is appended to it
    as (later end, earlier end, cost) at the moment the SPF examines it from its later end, when the
    labels of both ends are final."""
    n = len(adj)
    best, done, par, order = [None] * n, [False] * n, [None] * n, []
    nh = [set() for _ in range(n)]
    best[S] = 0
    pq = [(0, S)]
    while pq:
        d, v = heapq.heappop(pq)
        if done[v]:
            continue
        done[v] = True
        order.append(v)
        for z, w in adj[v].items():
            stats["scans"] += 1
            if done[z] or (v, z) in skip:
                if pairs is not None and done[z] and z != v:
                    pairs.append((v, z, w))
                continue
            first = {z} if v == S else nh[v]
            if best[z] is None or d + w < best[z]:
                best[z], nh[z], par[z] = d + w, set(first), v
                heapq.heappush(pq, (d + w, z))
            elif d + w == best[z]:
                nh[z] |= first
    stats["spf"] += 1
    return best, order, nh, par


# ---------------------------------------------------------------------------------------- box B.14
def qspace_poison(adj, S, E, stats):
    """US 9,444,676 as we read it: one SPF rooted at E; a router is poisoned if one of its shortest
    paths to E passes through S, and the flag is inherited when an arc is relaxed.  The unpoisoned
    routers are the Q-space of E for the link S-E (RFC 7490: d(Y,E) < d(Y,S) + d(S,E))."""
    n = len(adj)
    best, done, poison = [None] * n, [False] * n, [False] * n
    best[E] = 0
    pq = [(0, E)]
    while pq:
        d, v = heapq.heappop(pq)
        if done[v]:
            continue
        done[v] = True
        flag = poison[v] or v == S
        for z, w in adj[v].items():
            stats["scans"] += 1
            if done[z]:
                continue
            if best[z] is None or d + w < best[z]:
                best[z], poison[z] = d + w, flag
                heapq.heappush(pq, (d + w, z))
            elif d + w == best[z]:
                poison[z] = poison[z] or flag
    stats["spf"] += 1
    return {Y for Y in range(n) if Y not in (S, E) and done[Y] and not poison[Y]}


# ---------------------------------------------------------------------------------------- box B.15
def iac(adj, S, stats):
    """IAC (Geng et al.) as we read it: after the SPF at S, for each neighbour x the arc S -> x is
    given the cost -d(x, S) and an incremental SPF re-settles the routers whose distance decreases.
    x is a loop-free alternate of exactly these routers, and the decrease is the margin of
    Inequality 1 of RFC 5286.  (The offset must be the distance d(x, S); it is the cost of the link
    when the link is a shortest path.)  Returns moved[x] = {router: decrease}."""
    h, order, nh, _ = spf_tree(adj, S, stats)
    moved = {}
    for x in sorted(adj[S]):
        new, pq = {}, [(-h[x], x)]
        while pq:
            d, v = heapq.heappop(pq)
            if v in new or d >= h[v]:
                continue
            new[v] = d
            for z, w in adj[v].items():
                stats["scans"] += 1
                if z not in new and d + w < h[z]:
                    heapq.heappush(pq, (d + w, z))
        stats["searches"] += 1
        moved[x] = {v: h[v] - d for v, d in new.items()}
    return h, nh, moved


def iac_lfa(adj, S, stats):
    """The link-protecting alternates of RFC 5286 from IAC, in the format of lfa_reference."""
    h, nh, moved = iac(adj, S, stats)
    nbrs = sorted(adj[S])
    return {(E, D): L.best((moved[N].get(D, 0), N) for N in nbrs if N != E)
            for D in range(len(adj)) if D != S for E in sorted(nh[D])}


# ---------------------------------------------------------------------------------------- box B.16
def first_hop_labels(adj, S, stats):
    """US 7,830,786 as we read it: one Dijkstra over pairs (router, first hop N); the label of
    (v, N) is the cost of the best walk S -> N -> ... -> v, so d(N, v) = label - w(S, N).  Then the
    inequalities of RFC 5286 are evaluated as written."""
    n, nbrs = len(adj), sorted(adj[S])
    lab = {}
    pq = [(adj[S][N], N, N) for N in nbrs]
    heapq.heapify(pq)
    while pq:
        c, v, N = heapq.heappop(pq)
        if (v, N) in lab:
            continue
        lab[v, N] = c
        for z, w in adj[v].items():
            stats["scans"] += 1
            if (z, N) not in lab:
                heapq.heappush(pq, (c + w, z, N))
    stats["spf"] += 1
    dN = lambda N, v: lab[v, N] - adj[S][N]
    dS = [0 if v == S else min(lab[v, N] for N in nbrs) for v in range(n)]
    out = {"lfa": {}, "np_lfa": {}}
    for D in range(n):
        for E in [E for E in nbrs if lab[D, E] == dS[D]] if D != S else []:
            out["lfa"][E, D] = L.best((dN(N, S) + dS[D] - dN(N, D), N) for N in nbrs if N != E)
            out["np_lfa"][E, D] = L.best((dN(N, E) + dN(E, D) - dN(N, D), N) for N in nbrs if N != E)
    return out


# ---------------------------------------------------------------------------------------- box B.17
def fixed_runs(adj, S, stats):
    """US 8,165,121 as we read it: the SPF at S, the reverse SPF at S (the same array here), and one
    more pass in the order of the first.  Every router keeps at most one candidate alternate
    (first hop N, upper bound ub on d(N, v)): inherited from a parent, or taken across a non-tree arc
    (u, v) from a first hop of u that v does not use, with ub = d(N, u) + w(u, v).  The candidate is
    kept only if ub < d(N, S) + d(S, v), which implies Inequality 1 of RFC 5286.  Choice left open by
    the description: among several candidates we keep the one with the largest margin."""
    h, order, nh, _ = spf_tree(adj, S, stats)
    alt = {}
    for v in order:
        if v == S:
            continue
        top = None
        for u, w in adj[v].items():
            stats["scans"] += 1
            if u == S:
                cands = [(v, 0)] if w > h[v] else []           # the direct link, when it is not primary
            elif h[u] + w == h[v]:
                cands = [(alt[u][0], alt[u][1] + w)] if u in alt and alt[u][0] not in nh[v] else []
            else:
                cands = [(N, h[u] - h[N] + w) for N in nh[u] - nh[v]]
            for N, ub in cands:
                margin = h[N] + h[v] - ub
                if margin > 0 and (top is None or (margin, -N) > (top[0], -top[1])):
                    top = (margin, N, ub)
        if top:
            alt[v] = (top[1], top[2])
    stats["searches"] += 1
    return h, nh, alt


# ---------------------------------------------------------------------------------------- box B.18
def tbfh(adj, S, stats):
    """TBFH (Merindol et al.) as we read the technical report: after the SPF at S every arc (u, v)
    that brings a first hop N of u which v does not use offers v the alternate (N, h(u) + w(u, v));
    a reduced SPF then spreads the cheapest offer along arcs between routers that share a primary
    first hop; an alternate is kept if it passes the loop-free rule with its cost as the bound.
    One alternate per router.  Returns alt[v] = (first hop N, upper bound on d(N, v))."""
    links, pq = [], []
    h, order, nh, _ = spf_tree(adj, S, stats, pairs=links)     # the offers are a by-product of the SPF
    for a, b, w in links:
        for u, v in ((a, b), (b, a)):
            if v == S:
                continue
            if u == S:
                if w > h[v]:
                    pq.append((w, v, v))                       # the direct link, when it is not primary
                continue
            for N in nh[u] - nh[v]:
                pq.append((h[u] + w, v, N))
    heapq.heapify(pq)
    cost = {}
    while pq:
        c, v, N = heapq.heappop(pq)
        if v in cost:
            continue
        cost[v] = (N, c)
        for z, w in adj[v].items():
            stats["scans"] += 1
            if z != S and z not in cost and nh[v] & nh[z] and N not in nh[z]:
                heapq.heappush(pq, (c + w, z, N))
    stats["searches"] += 1
    alt = {v: (N, c - adj[S][N]) for v, (N, c) in cost.items() if c - adj[S][N] < h[N] + h[v]}
    return h, nh, alt


# ---------------------------------------------------------------------------------------- box B.19
def suzuki(adj, S, stats):
    """Suzuki's TI-LFA computation as we read its summary: for every protected link S-E one SPF at S
    without the link; for a destination D whose only primary next hop is E, the egress is the first
    router x on the new path from which D is reached without the link, tested with the trees only:
    new(D) - new(x) < d(x, S) + d(S, D).  Returns out[E, D] = None (D is cut off) or a dictionary with
    the new cost, the new path and the position of the egress on it."""
    h, order, nh, _ = spf_tree(adj, S, stats)
    out = {}
    for E in sorted(adj[S]):
        aff = [D for D in range(len(adj)) if nh[D] == {E}]
        if not aff:
            continue
        new, _, _, par = spf_tree(adj, S, stats, skip={(S, E), (E, S)})
        for D in aff:
            if new[D] is None:
                out[E, D] = None
                continue
            path = [D]
            while path[-1] != S:
                path.append(par[path[-1]])
            path.reverse()
            stats["walk"] += len(path)
            j = next(i for i in range(1, len(path)) if new[D] - new[path[i]] < h[path[i]] + h[D])
            out[E, D] = {"cost": new[D], "path": path, "q": j, "egress": path[j]}
    return out


# ------------------------------------------------------------------------------------------ checks
def new_stats():
    return {"spf": 0, "scans": 0, "searches": 0, "walk": 0}


def check_router(adj, S, cnt):
    """Everything the six functions return for router S, against the RFC code and brute force."""
    import tilfa as TL
    n, nbrs, st = len(adj), sorted(adj[S]), new_stats()
    ref, _ = L.rfc_reference(adj, S)
    dist = [L.spf(adj, v, st) for v in range(n)]               # all pairs, for the checks only
    dS = dist[S]
    slack = L.grouped_sweep(adj, dS, nbrs, st)
    for E in nbrs:                                             # B.14
        Q = qspace_poison(adj, S, E, new_stats())
        assert Q == {Y for Y in range(n) if Y not in (S, E) and dist[E][Y] < dS[Y] + dS[E]}, (S, E)
        assert ref["pq_link"][E] == {Y for Y in Q if any(N != E and dist[N][Y] < dS[N] + dS[Y]
                                                         for N in nbrs)}, (S, E)
        assert ref["pq_node"][E] == {Y for Y in Q if any(
            N != E and dist[N][Y] < dist[N][E] + dist[E][Y] for N in nbrs)}, (S, E)
        cnt["q_spaces"] += 1
    h, nh, moved = iac(adj, S, new_stats())                    # B.15
    assert h == dS
    for x in nbrs:
        assert moved[x] == {v: slack[v][x] for v in range(n) if x in slack[v]}, (S, x)
    assert iac_lfa(adj, S, new_stats()) == ref["lfa"], S
    cnt["iac_alternates"] += len(ref["lfa"])
    out = first_hop_labels(adj, S, new_stats())                # B.16
    assert out["lfa"] == ref["lfa"] and out["np_lfa"] == ref["np_lfa"], S
    cnt["label_alternates"] += len(ref["lfa"]) + len(ref["np_lfa"])
    exist = sum(1 for v in ref["lfa"].values() if v is not None)
    cnt["failures_with_lfa"] += exist
    for name, fn in (("fixed_runs", fixed_runs), ("tbfh", tbfh)):      # B.17, B.18
        h, nh, alt = fn(adj, S, new_stats())
        for v, (N, ub) in alt.items():
            assert N in adj[S] and N not in nh[v] and dist[N][v] <= ub, (name, S, v)
            assert dist[N][v] < dist[N][S] + dS[v], (name, S, v)
        # a failure (E, D) is protected by the method if D has another primary next hop or an alternate
        found = sum(1 for (E, D) in ref["lfa"] if len(nh[D]) > 1 or D in alt)
        assert all(ref["lfa"][E, D] is not None for (E, D) in ref["lfa"] if len(nh[D]) > 1 or D in alt)
        cnt[name + "_found"] += found
    sz = suzuki(adj, S, new_stats())                           # B.19
    tl = TL.tilfa(adj, S, modes=("link",))[0]["link"]
    free = TL.tilfa(adj, S, modes=("link",), rows=False)[0]["link"]    # this paper without the rows
    assert set(free) == set(tl)
    for key, r in free.items():
        if r is None:
            assert tl[key] is None
            continue
        full, aff = tl[key], {D for D in range(n) if sorted(nh[D]) == [key[0]]}
        assert (r["cost"], r["path"], r["q"]) == (full["cost"], full["path"], full["q"]), (S, key)
        assert r["p"] <= full["p"] and (r["p"] == 1 or r["path"][r["p"]] not in aff), (S, key)
        assert full["segments"] <= r["segments"] <= 2, (S, key)
        cnt["free_repairs"] += 1
        cnt["free_longer"] += r["segments"] > full["segments"]
    assert set(sz) == {(E, D) for (E, D) in tl if [E] == sorted(nh[D])}, S
    for (E, D), r in sz.items():
        if r is None:
            assert tl[E, D] is None
            cnt["cut_off"] += 1
            continue
        path, j, w = r["path"], r["q"], adj[S][E]
        assert r["cost"] == tl[E, D]["cost"] and path[0] == S and path[-1] == D
        assert sum(adj[a][b] for a, b in zip(path, path[1:])) == r["cost"]
        assert all({a, b} != {S, E} for a, b in zip(path, path[1:]))
        via = lambda x: dist[x][S] + w + dist[E][D]            # shortest walk from x through the link
        assert dist[path[j]][D] < via(path[j]), (S, E, D)      # the egress reaches D without the link
        assert all(dist[x][D] == via(x) for x in path[1:j]), (S, E, D)   # nobody before it does
        if path == tl[E, D]["path"]:
            assert j == tl[E, D]["q"], (S, E, D)
            cnt["same_path"] += 1
        cnt["egress"] += 1


def selftest(trials=200, seed=17, quiet=False):
    rng = random.Random(seed)
    cnt = dict.fromkeys(("graphs", "routers", "q_spaces", "iac_alternates", "label_alternates",
                         "failures_with_lfa", "fixed_runs_found", "tbfh_found", "egress", "same_path",
                         "cut_off", "free_repairs", "free_longer"), 0)
    for t in range(trials):
        n = rng.choice((5, 6, 8, 12, 20, 30))
        adj = L.random_graph(n, rng.randrange(0, n), rng.choice((1, 2, 3, 10, 40)), rng)
        for S in range(n):
            check_router(adj, S, cnt)
            cnt["routers"] += 1
        cnt["graphs"] += 1
    if not quiet:
        e = cnt["failures_with_lfa"]
        print(f"baselines: {cnt['graphs']} graphs, {cnt['routers']} routers | poison-flag Q-spaces "
              f"{cnt['q_spaces']} equal RFC 7490 | IAC {cnt['iac_alternates']} and first-hop labels "
              f"{cnt['label_alternates']} alternates equal RFC 5286 | of {e} failures with an alternate "
              f"fixed runs protects {100 * cnt['fixed_runs_found'] / e:.1f}% and TBFH "
              f"{100 * cnt['tbfh_found'] / e:.1f}%, every alternate valid | Suzuki egress routers "
              f"{cnt['egress']} valid and first on their path ({cnt['same_path']} on the path of tilfa.py, "
              f"same position; {cnt['cut_off']} destinations cut off) | tilfa.py without rows: "
              f"{cnt['free_repairs']} repairs with the same cost, path and Q node, at most 2 segments, "
              f"{cnt['free_longer']} with one segment more than with rows  OK")
    return cnt


# ------------------------------------------------------------------------------------------- bench
def one_topology(arg):
    key, mode = arg
    from bench_pipeline import load
    import tilfa as TL
    try:
        adj = load(key, mode)
    except Exception:
        return None
    n, arcs = len(adj), sum(map(len, adj))
    if not 5 <= n <= 200:
        return None
    routers = list(range(n))                                   # every router, as bench_pipeline.py real
    r = dict.fromkeys(("routers", "k", "prot", "rfc5286", "labels", "iac", "sweep", "fixed", "tbfh",
                       "poison", "suzuki", "ours_link", "fail", "fail_lfa", "fixed_found", "tbfh_found",
                       "egress", "walk", "ours_free", "repairs", "longer", "seg2_free", "seg2_rows"), 0)
    by_degree = {}
    for S in routers:
        nbrs = sorted(adj[S])
        r["routers"] += 1
        r["k"] += len(nbrs)
        r["rfc5286"] += len(nbrs) + 1                          # one SPF at S and one per neighbour
        st = new_stats(); lab = first_hop_labels(adj, S, st); r["labels"] += st["scans"] / arcs
        st = new_stats(); exact = iac_lfa(adj, S, st); r["iac"] += st["scans"] / arcs
        assert exact == lab["lfa"]
        st = new_stats(); h = L.spf(adj, S, st); slack = L.grouped_sweep(adj, h, nbrs, st)
        r["sweep"] += st["scans"] / arcs
        assert all(exact[E, D] == L.best((slack[D].get(N, 0), N) for N in nbrs if N != E) for E, D in exact)
        r["fail"] += len(exact)
        r["fail_lfa"] += sum(1 for v in exact.values() if v is not None)
        for name, fn in (("fixed", fixed_runs), ("tbfh", tbfh)):
            st = new_stats(); _, nh, alt = fn(adj, S, st); r[name] += st["scans"] / arcs
            assert all(exact[E, D] is not None for (E, D) in exact if len(nh[D]) > 1 or D in alt)
            r[name + "_found"] += sum(1 for (E, D) in exact if len(nh[D]) > 1 or D in alt)
        prim = [E for E in nbrs if adj[S][E] == h[E]]
        r["prot"] += len(prim)
        st = new_stats()
        for E in prim:
            qspace_poison(adj, S, E, st)
        r["poison"] += st["scans"] / arcs
        st = new_stats(); sz = suzuki(adj, S, st); r["suzuki"] += st["scans"] / arcs
        tl, st2 = TL.tilfa(adj, S, modes=("link",))
        r["ours_link"] += st2["scans"] / arcs
        fr, st3 = TL.tilfa(adj, S, modes=("link",), rows=False)
        r["ours_free"] += st3["scans"] / arcs
        for key, v in fr["link"].items():
            if v is not None:
                w = tl["link"][key]
                assert v["cost"] == w["cost"] and v["q"] == w["q"] and w["segments"] <= v["segments"] <= 2
                r["repairs"] += 1
                r["longer"] += v["segments"] > w["segments"]
                r["seg2_free"] += v["segments"] == 2
                r["seg2_rows"] += w["segments"] == 2
        b = by_degree.setdefault(min(len(nbrs), 8) if len(nbrs) < 5 else (5 if len(nbrs) < 8 else 8), [0] * 5)
        for i, x in enumerate((1, st["scans"] / arcs, st2["scans"] / arcs, st3["scans"] / arcs, len(nbrs))):
            b[i] += x
        assert all((v is None) == (tl["link"][e] is None) and (v is None or v["cost"] == tl["link"][e]["cost"])
                   for e, v in sz.items())
        r["egress"] += len(sz)
        r["walk"] += st["walk"] / n
    r["by_degree"] = by_degree
    return [key, mode, n, arcs // 2, r]


def bench(procs=2):
    import topohub
    from multiprocessing import Pool
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    jobs = [(k, mode) for k in keys for mode in ("geo", "hop")]
    with Pool(procs) as pool:
        res = [x for x in pool.imap(one_topology, jobs, chunksize=2) if x]
    lines = []
    for mode in ("geo", "hop"):
        sel = [x[4] for x in res if x[1] == mode]
        R = sum(r["routers"] for r in sel)
        a = lambda key: sum(r[key] for r in sel) / R
        tot = lambda key: sum(r[key] for r in sel)
        lines.append(
            f"[{mode}] topologies {len(sel)} routers {R} mean degree {a('k'):.2f} | local LFAs, SPF units per "
            f"router: RFC 5286 {a('rfc5286'):.2f}, first-hop labels (US 7,830,786) {a('labels'):.2f}, IAC "
            f"{a('iac'):.2f}, grouped sweep (this paper) {a('sweep'):.2f}; all three exact methods return the same "
            f"alternates for {tot('fail')} failures, {tot('fail_lfa')} of which have one | heuristics: fixed runs "
            f"(US 8,165,121) {a('fixed'):.2f} units, protects {100 * tot('fixed_found') / tot('fail_lfa'):.2f}% of them; TBFH "
            f"{a('tbfh'):.2f} units, protects {100 * tot('tbfh_found') / tot('fail_lfa'):.2f}% | Q-spaces of the "
            f"{a('prot'):.2f} protected links: poison flags (US 9,444,676) {a('poison'):.2f} units, from the rows "
            f"0 extra | TI-LFA link protection: Suzuki {a('suzuki'):.2f} units (+ {a('walk'):.2f} n path steps), "
            f"this paper with rows {a('ours_link'):.2f} units, without rows {a('ours_free'):.2f} units; same "
            f"post-convergence cost for {tot('egress')} repairs; of {tot('repairs')} repairs "
            f"{100 * tot('seg2_rows') / tot('repairs'):.2f}% need two segments with rows and "
            f"{100 * tot('seg2_free') / tot('repairs'):.2f}% without")
        deg = {}
        for r in sel:
            for k, b in r["by_degree"].items():
                deg[k] = [x + y for x, y in zip(deg.get(k, [0] * 5), b)]
        names = {1: "1", 2: "2", 3: "3", 4: "4", 5: "5-7", 8: "8+"}
        lines.append(f"[{mode}] TI-LFA link protection by degree of the router (routers: Suzuki / with rows / "
                     f"without rows, SPF units): " + "; ".join(
                         f"degree {names[k]} ({int(b[0])}): {b[1] / b[0]:.2f} / {b[2] / b[0]:.2f} / {b[3] / b[0]:.2f}"
                         for k, b in sorted(deg.items())))
    txt = "\n".join(lines)
    print(txt)
    open(os.path.join(here, "..", "results", "baselines_summary.txt"), "w").write(txt + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "bench":
        bench(int(sys.argv[2]) if len(sys.argv) > 2 else 2)
        raise SystemExit
    selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 200)
    body = open(os.path.abspath(__file__)).read().split("\nif __name__ ==")[0]
    planted = [                                                # each must make the self-test fail
        ("flag = poison[v] or v == S", "flag = poison[v]"),
        ("poison[z] = poison[z] or flag", "poison[z] = flag"),
        ("new, pq = {}, [(-h[x], x)]", "new, pq = {}, [(0, x)]"),
        ("new, pq = {}, [(-h[x], x)]", "new, pq = {}, [(-adj[S][x], x)]"),
        ("if (z, N) not in lab:", "if (z, N) not in lab and z != S:"),
        ("dN(N, E) + dN(E, D) - dN(N, D), N)", "dN(N, E) + dN(E, D) - dN(N, D) + 1, N)"),
        ("cands = [(N, h[u] - h[N] + w) for N in nh[u] - nh[v]]", "cands = [(N, h[u] - h[N] + w) for N in nh[u]]"),
        ("if margin > 0 and (top is None", "if margin >= 0 and (top is None"),
        ("if z != S and z not in cost and nh[v] & nh[z] and N not in nh[z]:",
         "if z != S and z not in cost and nh[v] & nh[z]:"),
        ("if c - adj[S][N] < h[N] + h[v]}", "if c - adj[S][N] <= h[N] + h[v]}"),
        ("if new[D] - new[path[i]] < h[path[i]] + h[D])", "if new[D] - new[path[i]] <= h[path[i]] + h[D])"),
        ("aff = [D for D in range(len(adj)) if nh[D] == {E}]", "aff = [D for D in range(len(adj)) if E in nh[D]]"),
    ]
    rejected = 0
    for old, new in planted:
        assert body.count(old) == 1, old
        mod = {"__name__": "planted", "__file__": os.path.abspath(__file__)}
        exec(compile(body.replace(old, new), "planted", "exec"), mod)
        try:
            mod["selftest"](60, 7, quiet=True)
            print("planted error NOT rejected:", old)
        except (AssertionError, KeyError, StopIteration, TypeError):
            rejected += 1
    print(f"planted errors rejected: {rejected} of {len(planted)}")
    assert rejected == len(planted)

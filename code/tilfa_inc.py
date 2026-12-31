"""TI-LFA state kept up to date: no recomputation after a change.

Classes.  nh(v) is the set of primary next hops of v (read from the tree of S and the rows).
    link protection   v belongs to the class of E  if  nh(v) = {E}
    node protection   v belongs to the class of E  if  nh(v) = nh(E), v != E, E a primary next hop
The first is the set of routers whose distance from S changes when link S-E fails; the second contains
every router whose distance changes when node E fails.  A router is in at most one class per mode.
    shared-risk group v belongs to the class of group G  if  nh(v) is not empty and lies inside G
(optional third mode: `groups` are disjoint sets of neighbours of S whose links to S fail together; the
class is the set of routers whose distance changes when they do).

Detour labels.  For v in the class of E,
    label(v) = min over arcs (p, q) that enter the class from outside (not the failed element) of
               ( h(p) + w(p, q) + distance from q to v inside the class,  (p, q) ),
which is the distance from S to v after the failure together with the arc on which the new path enters
the class.  These are shortest-path labels in a "detour graph": a source joined to q by an arc of cost
h(p) + w(p, q) for every entering arc, and the arcs of the network inside each class.  The routine
`incremental.Capped`, which keeps the tree, the rows and the class searches up to date, therefore keeps
these labels up to date as well: the class is the cap (infinite inside, minus infinity outside) and the
entering arcs are the seeds.  From a label, the tree and the rows, the repair list for link protection
follows by three comparisons (closed form of the paper).

    python3 -I code/tilfa_inc.py [graphs]     self-test: after batches of changes the labels equal a
                                              computation from scratch and the distances of tilfa.py;
                                              the closed form equals a walk along the path; changes
                                              stay inside the sets named in the cost bound
    python3 -I code/tilfa_inc.py bench [p]    link failures and repairs on the real topologies
"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import incremental as I
import lfa_reference as L

INF = I.INF
MODES = ("link", "node")


def gone(mode, E, p, q, S, groups=()):
    """Is arc (p, q) part of the failed element (link S-E, node E, or the links from S into group E)?"""
    if mode == "srlg":
        return p == S and q in groups[E]
    return p == E if mode == "node" else (p == S and q == E)


class TilfaInc:
    def __init__(self, adj, S, stats=None, base=None, groups=None):
        self.adj, self.S, self.groups = adj, S, [frozenset(g) for g in (groups or ())]
        assert sum(map(len, self.groups)) == len(frozenset().union(*self.groups)), "groups must not overlap"
        self.group_of = {N: i for i, g in enumerate(self.groups) for N in g}
        self.modes = MODES + (("srlg",) if groups is not None else ())
        self.st = stats if stats is not None else {}
        for key in ("scans", "boundary"):
            self.st.setdefault(key, 0)
        self.inc = I.OursInc(adj, S, base if base is not None else {"scans": 0})
        n = len(adj)
        self.cls = {m: [None] * n for m in self.modes}         # class of v: the E whose class contains v
        self.det = {m: {} for m in self.modes}                 # E -> Capped: detour labels of the class of E
        self.touched = {m: set() for m in self.modes}          # labels examined by the last update
        self.moved = {m: set() for m in self.modes}            # routers whose h or class changed
        self._refresh((), None)

    # ---- classes and entering arcs, read from the maintained tree and rows (no search)
    def _classes(self):
        adj, S, h, n = self.adj, self.S, self.inc.h, len(self.adj)
        prim = [E for E in sorted(adj[S]) if adj[S][E] == h[E]]
        nh = [[] for _ in range(n)]
        for E in prim:
            for D, x in self.inc.rows[E].lab.items():
                if D != S and x[0] + h[E] == h[D]:
                    nh[D].append(E)
        rep = {tuple(nh[E]): E for E in prim}                  # next-hop sets of two primary next hops differ
        assert len(rep) == len(prim)
        link = [nh[v][0] if len(nh[v]) == 1 else None for v in range(n)]
        node = [rep.get(tuple(nh[v])) for v in range(n)]
        for E in prim:
            node[E] = None
        grp = self.group_of                                    # all next hops in one group: its index
        srlg = [grp.get(x[0]) if x and len({grp.get(N, -1 - N) for N in x}) == 1 else None for x in nh]
        return nh, {"link": link, "node": node, "srlg": srlg}

    def _seeds(self, mode):
        adj, S, h, cls = self.adj, self.S, self.inc.h, self.cls[mode]
        seeds = {}
        for q, E in enumerate(cls):
            if E is None:
                continue
            best = None
            for p, w in adj[q].items():
                if cls[p] == E or h[p] == INF or gone(mode, E, p, q, S, self.groups):
                    continue
                x = (h[p] + w, (p, q))
                if best is None or x < best:
                    best = x
            if best is not None:
                seeds.setdefault(E, {})[q] = best
        return seeds

    def _refresh(self, edges, h0):
        adj, h, n = self.adj, self.inc.h, len(self.adj)
        self.nh, new = self._classes()
        dS = set() if h0 is None else {v for v in range(n) if h0[v] != h[v]}
        ends = {x for a, b, _, _ in edges for x in (a, b)}
        for mode in self.modes:
            cls, det = self.cls[mode], self.det[mode]
            old = list(cls)
            changed = [v for v in range(n) if old[v] != new[mode][v]]
            moved = dS | set(changed) | ends
            self.st["boundary"] += sum(len(adj[v]) for v in moved)     # arcs whose offer may have changed
            cls[:] = new[mode]                                 # the caps read this list
            seeds = self._seeds(mode)
            touched = set()
            for E in sorted(set(det) | set(seeds)):
                sd = seeds.get(E, {})
                if E not in det:
                    assert h0 is None or all(q in moved or x[1][0] in moved for q, x in sd.items())
                    det[E] = I.Capped(adj, sd, lambda v, E=E, cls=cls: INF if cls[v] == E else -INF, self.st)
                    touched |= set(det[E].lab)
                    continue
                t = det[E]
                diff = {q: (t.seeds.get(q), sd.get(q)) for q in set(t.seeds) | set(sd) if t.seeds.get(q) != sd.get(q)}
                for q, (so, sn) in diff.items():               # an offer changes only next to a moved router
                    assert q in moved or (so and so[1][0] in moved) or (sn and sn[1][0] in moved)
                t.seeds = dict(sd)
                t.update(edges, [v for v in changed if old[v] == E or cls[v] == E], diff)
                touched |= t.touched
                if not t.lab and not sd:
                    del det[E]
            self.touched[mode], self.moved[mode] = touched, moved

    def update(self, edges):
        h0 = list(self.inc.h)
        self.inc.update(edges)
        self._refresh(edges, h0)

    # ---- output
    def state(self):
        return {m: {E: dict(t.lab) for E, t in d.items() if t.lab} for m, d in self.det.items()}

    def label(self, mode, v):
        E = self.cls[mode][v]
        return self.det[mode][E].lab.get(v) if E in self.det[mode] else None

    def sig(self, N, v):
        x = self.inc.rows[N].lab.get(v)
        return self.inc.h[N] + self.inc.h[v] - x[0] if x is not None else 0

    def link_repair(self):
        """{(E, D): None if the failure of link S-E disconnects D, else (new distance, entry arc, first
        hop N1, number of segments)} for every D whose only primary next hop is E."""
        h, S, out = self.inc.h, self.S, {}
        for D, E in enumerate(self.cls["link"]):
            if E is None:
                continue
            x = self.label("link", D)
            if x is None:
                out[E, D] = None
                continue
            new, (p, q) = x
            stretch = new - h[D]
            if p == S:
                out[E, D] = (new, (p, q), q, 0)
                continue
            best = None
            for N1 in self.nh[p]:
                if N1 == E:
                    continue
                segs = 0 if 2 * h[N1] > stretch else 1 if (2 * h[p] > stretch or self.sig(N1, q) > 0) else 2
                if best is None or segs < best[0]:
                    best = (segs, N1)
            out[E, D] = (new, (p, q), best[1], best[0])
        return out

    def scratch_cost(self):
        """Arc scans of computing the detour labels from nothing (seeds, then one search per class);
        also checks that the maintained labels equal that computation."""
        st = {"scans": 0}
        for mode in self.modes:
            cls = self.cls[mode]
            st["scans"] += sum(len(self.adj[v]) for v in range(len(cls)) if cls[v] is not None)
            for E, sd in self._seeds(mode).items():
                t = I.Capped(self.adj, sd, lambda v, E=E, cls=cls: INF if cls[v] == E else -INF, st)
                assert t.lab == self.det[mode][E].lab
        return st["scans"]


# ------------------------------------------------------------------ checks
def walk_segments(t, E, D, rep):
    """Number of segments found by walking the post-convergence path, as RFC 9855 describes it."""
    adj, S, h = t.adj, t.S, t.inc.h
    new, (p, q), N1, _ = rep
    lab, cls = t.det["link"][E].lab, t.cls["link"]
    low = [D]
    while low[-1] != q:                                        # inside the class, towards the entry vertex
        x = low[-1]
        low.append(next(u for u, w in adj[x].items() if cls[u] == E and lab.get(u) == (lab[x][0] - w, lab[x][1])))
    up = [p] if p != S else []
    while up and up[-1] != N1:                                 # shortest path whose first hop is N1
        x = up[-1]
        up.append(next(u for u, w in adj[x].items() if h[u] + w == h[x] and u != S and N1 in t.nh[u]))
    path = [S] + up[::-1] + low[::-1]
    dist = lambda v: lab[v][0] if cls[v] == E else h[v]
    first, last = path[1], len(path) - 1
    i = 1
    while i < last and t.sig(first, path[i + 1]) > 0:
        i += 1
    j = last
    while j > 1 and dist(D) - dist(path[j - 1]) < h[path[j - 1]] + h[D]:
        j -= 1
    return 0 if j <= 1 else 1 if j <= i else 1 + (j - i)


def component(adj, S):
    """The part of the network that S reaches, renumbered: (adjacency, new index of S, old index of each)."""
    seen, stack = {S}, [S]
    while stack:
        for z in adj[stack.pop()]:
            if z not in seen:
                seen.add(z); stack.append(z)
    old = sorted(seen)
    idx = {v: i for i, v in enumerate(old)}
    return [{idx[z]: w for z, w in adj[v].items()} for v in old], idx[S], old


def check_against_tilfa(t, cnt):
    import tilfa as TL
    sub, s2, old = component(t.adj, t.S)                       # tilfa.py needs a connected network
    if len(sub) <= 2:
        return
    idx = {v: i for i, v in enumerate(old)}
    live = [frozenset(idx[N] for N in g if N in t.adj[t.S]) for g in t.groups]     # links that exist now
    ref = TL.tilfa(sub, s2, groups=live)[0]
    for mode in t.modes:
        cls = t.cls[mode]
        for (e, d), r in ref[mode].items():
            E, D = (old[e] if mode != "srlg" else e), old[d]
            if mode == "srlg":
                cnt["vs_tilfa_srlg"] = cnt.get("vs_tilfa_srlg", 0) + (cls[D] == E)
            if cls[D] == E:
                x = t.label(mode, D)
                assert (x[0] if x else None) == (r["cost"] if r else None), (mode, E, D)
                cnt["vs_tilfa"] += mode != "srlg"
            else:                                              # outside the class the distance is unchanged
                assert r is not None and r["cost"] == t.inc.h[D], (mode, E, D)


def selftest(trials=200, seed=21, srlg=False):
    """With srlg, S also protects random disjoint groups of its links (third mode)."""
    import batch as B
    import tilfa as TL
    rng, grng = random.Random(seed), random.Random(seed + 1)
    cnt = dict(graphs=0, batches=0, events=0, labels_compared=0, repairs_checked=0, vs_tilfa=0, segments=[0, 0, 0])
    for _ in range(trials):
        n = rng.randint(5, 14)
        adj = L.random_graph(n, rng.randint(1, min(2 * n, (n - 1) * (n - 2) // 2)), rng.choice([1, 2, 3, 9]), rng)
        S = rng.randrange(n)
        groups = TL.random_groups(adj, S, grng) if srlg else None
        adj += [{}, {}]
        t = TilfaInc(adj, S, groups=groups)
        cnt["graphs"] += 1
        for _ in range(4):
            events = B.make_batch(adj, S, rng.randint(1, 6), rng)
            if events is None:
                continue
            for evs in (events, None):
                if evs is None:
                    evs = undo
                recs, undo = [], []
                for ev in evs:
                    r, u = B.apply(adj, ev)
                    recs += r; undo.insert(0, u)
                t.update(recs)
                fresh = TilfaInc(adj, S, groups=groups)
                assert t.state() == fresh.state(), "incremental TI-LFA state differs from recomputation"
                rep = t.link_repair()
                assert rep == fresh.link_repair()
                cnt["batches"] += 1; cnt["events"] += len(evs)
                cnt["labels_compared"] += sum(len(x) for m, d in fresh.state().items() for x in d.values()
                                              if (m == "srlg") == srlg)
                for (E, D), r in rep.items():
                    if r is not None:
                        assert walk_segments(t, E, D, r) == r[3], "closed form differs from the walk"
                        cnt["repairs_checked"] += 1; cnt["segments"][r[3]] += 1
                check_against_tilfa(t, cnt)
    if srlg:
        print("shared-risk groups: labels kept up to date equal recomputation and tilfa.py  OK ",
              {k: cnt[k] for k in ("graphs", "batches", "events", "labels_compared", "vs_tilfa_srlg")})
    else:
        print("incremental TI-LFA state equals recomputation and tilfa.py  OK ", cnt)


def dag_links(dist, adj, S, v):
    """Links that lie on at least one shortest path from S to v, for all-pairs distances `dist`."""
    if dist[S][v] == INF:
        return set()
    return {(min(a, b), max(a, b)) for a in range(len(adj)) for b, w in adj[a].items()
            if dist[S][a] + w + dist[b][v] == dist[S][v]}


def locality(trials=120, seed=5, srlg=False):
    """The charging argument behind the expected-cost bound, checked link by link: if the removal of
    link e makes the update examine the detour label of v, then e lies on a shortest path from S to v,
    or on a shortest path from S to v after the failure that v is protected against, or on a shortest
    path from S to a router on such a path.  Also: h, next hops and class of v change only if e lies on
    a shortest path from S to v.  Hence the averages over e are bounded as the paper states."""
    import test_frr as T
    import tilfa as TL
    rng, grng = random.Random(seed), random.Random(seed + 1)
    MODES = ("srlg",) if srlg else globals()["MODES"]          # the modes whose labels are examined here
    cnt = dict(graphs=0, removals=0, examined=0, distances=0, worst_ratio=0.0, mean_ratio=[0.0, 0])
    for _ in range(trials):
        n = rng.randint(5, 12)
        adj = L.random_graph(n, rng.randint(1, min(2 * n, (n - 1) * (n - 2) // 2)), rng.choice([1, 1, 2, 3, 9]), rng)
        S = rng.randrange(n)
        groups = TL.random_groups(adj, S, grng) if srlg else None
        t = TilfaInc(adj, S, groups=groups)
        d0 = T.fw(adj)
        D0 = [dag_links(d0, adj, S, v) for v in range(n)]
        charge, detour, lam = {}, {}, max(map(len, D0))
        for mode in MODES:
            for E in {E for E in t.cls[mode] if E is not None}:
                g = [dict(a) for a in adj]
                if mode == "srlg":
                    for N in groups[E]:
                        del g[S][N], g[N][S]
                elif mode == "link":
                    del g[S][E], g[E][S]
                else:
                    for z in list(g[E]):
                        del g[z][E]
                    g[E] = {}
                dE = T.fw(g)
                for v in range(n):
                    if t.cls[mode][v] == E:
                        DE = dag_links(dE, g, S, v)
                        lam = max(lam, len(DE))
                        detour[mode, v] = DE
                        charge[mode, v] = set(DE).union(*[D0[x] for e in DE for x in e], D0[v])
        m = sum(map(len, adj)) // 2
        total = {mode: 0 for mode in MODES}
        for a in range(n):
            for b in sorted(adj[a]):
                if a > b:
                    continue
                w, e = adj[a][b], (a, b)
                before = {mode: list(t.cls[mode]) for mode in MODES}
                h0, nh0 = list(t.inc.h), [list(x) for x in t.nh]
                val = {mode: [(t.label(mode, v) or (None,))[0] for v in range(n)] for mode in MODES}
                t.update([I.set_link(adj, a, b, None)])
                for v in range(n):
                    if h0[v] != t.inc.h[v] or nh0[v] != t.nh[v] or any(before[mo][v] != t.cls[mo][v] for mo in MODES):
                        assert e in D0[v], "a router changed although the link is on none of its shortest paths"
                for mode in MODES:
                    for v in t.touched[mode]:
                        assert e in charge.get((mode, v), D0[v]), "label examined outside the charged set"
                    for v in range(n):                         # the distance alone depends on fewer links
                        if before[mode][v] == t.cls[mode][v] and val[mode][v] != (t.label(mode, v) or (None,))[0]:
                            assert e in detour[mode, v], "distance changed although no detour used the link"
                            cnt["distances"] += 1
                    total[mode] += len(t.touched[mode])
                    cnt["examined"] += len(t.touched[mode])
                t.update([I.set_link(adj, a, b, w)])
                assert t.inc.h == h0 and all(before[mode] == t.cls[mode] for mode in MODES)
                cnt["removals"] += 1
        for mode in MODES:
            bound = n * lam * (lam + 1) / m
            assert total[mode] / m <= bound
            if lam:
                cnt["worst_ratio"] = max(cnt["worst_ratio"], total[mode] / m / bound)
                cnt["mean_ratio"][0] += total[mode] / m / bound; cnt["mean_ratio"][1] += 1
        cnt["graphs"] += 1
    cnt["mean_ratio"] = round(cnt["mean_ratio"][0] / max(1, cnt["mean_ratio"][1]), 4)
    cnt["worst_ratio"] = round(cnt["worst_ratio"], 4)
    if srlg:
        print("shared-risk groups: labels change only inside the charged sets; averages below the bound  OK ", cnt)
    else:
        print("detour labels change only inside the charged sets; averages below the bound  OK ", cnt)


# ------------------------------------------------------------------ measurement on the real topologies
ROUTERS, LINKS = 6, 12


def one_topology(arg):
    key, mode = arg
    from bench_pipeline import load
    try:
        adj = load(key, mode)
    except Exception:
        return None
    n, arcs = len(adj), sum(map(len, adj))
    if not 5 <= n <= 200:
        return None
    rng = random.Random(1)
    links = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    rows, build = [], [0, 0, 0]
    for S in sorted(rng.sample(range(n), min(ROUTERS, n))):
        st, base = {}, {"scans": 0}
        t = TilfaInc(adj, S, st, base)
        size = sum(len(x.lab) for d in t.det.values() for x in d.values())
        build[0] += t.scratch_cost() / arcs; build[1] += size / n; build[2] += 1
        before = t.state()
        for a, b in rng.sample(links, min(LINKS, len(links))):
            w = adj[a][b]
            for kind, cost in (("down", None), ("up", w)):
                rec = I.set_link(adj, a, b, cost)
                if kind == "down" and not I.connected_without(adj):
                    I.set_link(adj, a, b, w)
                    break
                st["scans"] = st["boundary"] = base["scans"] = 0
                t.update([rec])
                rows.append([kind, st["scans"] / arcs, st["boundary"] / arcs, t.scratch_cost() / arcs,
                             len(t.touched["link"]), len(t.touched["node"]), base["scans"] / arcs])
            assert t.state() == before
    return key, mode, n, arcs // 2, rows, build


def bench(procs=2, budget=540):
    import json, statistics, time, topohub
    from multiprocessing import Pool
    budget = float(os.environ.get("LFA_BUDGET", budget))       # seconds; a rerun resumes
    here = os.path.dirname(os.path.abspath(__file__))
    raw = os.path.join(here, "..", "results", "tilfa_inc_raw.jsonl")
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    jobs = [(k, mode) for k in keys for mode in ("geo", "hop")]
    done = {tuple(json.loads(l)[:2]) for l in open(raw)} if os.path.exists(raw) else set()
    todo = [j for j in jobs if j not in done]
    t0 = time.time()
    with Pool(procs) as pool, open(raw, "a") as f:
        for job, r in zip(todo, pool.imap(one_topology, todo, chunksize=1)):
            f.write(json.dumps(list(job) + (list(r[2:]) if r else [None])) + "\n"); f.flush()
            if time.time() - t0 > budget:
                pool.terminate()
                break
    res = [json.loads(l) for l in open(raw)]
    print(f"{len(res)} of {len(jobs)} topology/weight combinations done", file=sys.stderr)
    if len(res) < len(jobs):
        return
    lines = []
    q = lambda xs, p: sorted(xs)[min(len(xs) - 1, int(p * len(xs)))]
    for mode in ("geo", "hop"):
        sel = [r for r in res if r[1] == mode and r[2] is not None]
        routers = sum(r[5][2] for r in sel)
        lines.append(f"[{mode}] topologies {len(sel)}, routers {routers}; detour labels per router: "
                     f"{sum(r[5][1] for r in sel) / routers:.2f} n; from nothing {sum(r[5][0] for r in sel) / routers:.3f} "
                     f"SPF units (seeds and searches, on top of the tree and the rows)")
        for kind in ("down", "up"):
            ev = [x[1:] for r in sel for x in r[4] if x[0] == kind]
            c = list(zip(*ev))
            upd = [a + b for a, b in zip(c[0], c[1])]
            lab = [a + b for a, b in zip(c[3], c[4])]
            lines.append(
                f"[{mode}] link {kind:4s} events {len(ev):6d} | detour labels: update {statistics.mean(upd):.3f} SPF units "
                f"(searches {statistics.mean(c[0]):.3f}, arcs at moved routers {statistics.mean(c[1]):.3f}; median "
                f"{q(upd, .5):.3f}, p90 {q(upd, .9):.3f}, max {max(upd):.2f}) | recomputed {statistics.mean(c[2]):.3f} | "
                f"labels examined: mean {statistics.mean(lab):.1f}, median {q(lab, .5)}, p90 {q(lab, .9)}, max {max(lab)}; "
                f"none in {sum(x == 0 for x in lab) / len(lab):.1%} | tree, rows and class searches: update "
                f"{statistics.mean(c[5]):.3f}")
        for lo, hi in ((5, 24), (25, 49), (50, 99), (100, 200)):       # by size, in arc scans (not SPF units)
            grp = [r for r in sel if lo <= r[2] <= hi]
            ev = [(x, 2 * r[3]) for r in grp for x in r[4] if x[0] == "down"]
            if not ev:
                continue
            upd = statistics.mean((x[1] + x[2]) * a for x, a in ev)
            rec = statistics.mean(x[3] * a for x, a in ev)
            lines.append(f"[{mode}] {lo:3d}-{hi:3d} routers: topologies {len(grp):3d}, link failures {len(ev):5d}, arcs "
                         f"{statistics.mean(a for _, a in ev):4.0f} | arc scans: update {upd:5.0f}, recomputed {rec:5.0f}, "
                         f"ratio {rec / upd:.1f} | labels examined {statistics.mean(x[4] + x[5] for x, _ in ev):.1f}")
    txt = "\n".join(lines)
    print(txt)
    open(os.path.join(here, "..", "results", "tilfa_inc_summary.txt"), "w").write(txt + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "bench":
        bench(int(sys.argv[2]) if len(sys.argv) > 2 else 2)
    else:
        k = int(sys.argv[1]) if len(sys.argv) > 1 else 200
        selftest(k)
        locality(max(20, k * 3 // 5))
        selftest(max(20, k // 2), seed=77, srlg=True)
        locality(max(20, k * 3 // 10), seed=78, srlg=True)

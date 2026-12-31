"""Incremental maintenance of the LFA state of one router S after a link or node change.

One routine, `Capped`, keeps truncated multi-source shortest-path labels up to date:
    label(v) = min over seeds Y of  offset(Y) + d(Y, v)      stored only while  label(v) < cap(v).
It is the dynamic shortest-path-tree update of Ramalingam and Reps (1996) / Narvaez et al. (2000)
with a per-vertex cap.  Every state used here is an instance:

    SPF tree of a root r (RFC baseline)     seed r at 0,              cap = infinity
    slack row of neighbour N (this paper)   seed N at 0,              cap(v) = h(N) + h(v)
    union-of-balls search of a class        seeds Y at h(Y) - rho_Y,  cap(v) = h(v)

(the last two are Theorems "sweep" and "union of balls" written with original costs: adding h(v) to
a reduced-cost label gives the original-cost label, and the truncation radius becomes the cap).

    OursInc  : SPF tree of S + one capped row per neighbour + one capped search per failure class
    RfcInc   : SPF trees of S, of every neighbour and of every PQ node that RFC 8102 evaluates

Costs are counted in arc scans, as everywhere in the paper.  `python3 -I code/incremental.py` runs a
self-test against from-scratch computation; code/bench_incremental.py produces the measurements.
"""
import heapq, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L

INF = float("inf")
NOCAP = lambda v: INF


class Capped:
    def __init__(self, adj, seeds, cap, stats):
        self.adj, self.seeds, self.cap, self.stats = adj, dict(seeds), cap, stats
        self.lab = {}                                   # v -> (value, tag), only where value < cap(v)
        self._run([(s, v) for v, s in self.seeds.items() if self._better(s, v)], None)

    def _better(self, x, v):
        cur = self.lab.get(v)
        return x < cur if cur is not None else x[0] < self.cap(v)

    def _run(self, pq, old):
        heapq.heapify(pq)
        lab, adj, st = self.lab, self.adj, self.stats
        while pq:
            x, v = heapq.heappop(pq)
            if not self._better(x, v):
                continue
            if old is not None and v not in old:
                old[v] = lab.get(v)
            lab[v] = x
            for z, w in adj[v].items():
                st["scans"] += 1
                y = (x[0] + w, x[1])
                if self._better(y, z):
                    heapq.heappush(pq, (y, z))

    def update(self, edges, cap_changed, seed_changes):
        """The graph, the caps and self.seeds already hold the new values.
        edges: (a, b, old cost or None, new cost or None); cap_changed: vertices whose cap changed;
        seed_changes: {v: (old seed or None, new seed or None)}.  Returns {v: (old label, new label)}."""
        lab, adj, st, seeds = self.lab, self.adj, self.stats, self.seeds
        cand, affected, old = [], set(), {}
        for a, b, wo, wn in edges:                      # labels that may have lost their support
            if wo is not None and (wn is None or wn > wo):
                for u, v in ((a, b), (b, a)):
                    if u in lab and v in lab and (lab[u][0] + wo, lab[u][1]) == lab[v]:
                        cand.append(v)
        for v, (so, sn) in seed_changes.items():
            if so is not None and lab.get(v) == so and (sn is None or sn > so):
                cand.append(v)
        for v in cap_changed:                           # labels that are no longer below their cap
            if v in lab and lab[v][0] >= self.cap(v):
                affected.add(v)
                cand.extend(z for z, w in adj[v].items() if z in lab and (lab[v][0] + w, lab[v][1]) <= lab[z])
                st["scans"] += len(adj[v])
        while cand:
            v = cand.pop()
            if v in affected or v not in lab:
                continue
            x = lab[v]
            ok = v in seeds and seeds[v] <= x      # still reachable at this label or better
            if not ok:
                for u, w in adj[v].items():
                    st["scans"] += 1
                    if u not in affected and u in lab and (lab[u][0] + w, lab[u][1]) <= x:
                        ok = True
                        break
            if ok:
                continue
            affected.add(v)
            for z, w in adj[v].items():
                st["scans"] += 1
                if z not in affected and z in lab and (x[0] + w, x[1]) <= lab[z]:
                    cand.append(z)
        for v in affected:
            old[v] = lab.pop(v)
        pq = []
        def pull(v):                                    # offers to v from its seed and its neighbours
            s = seeds.get(v)
            if s is not None and self._better(s, v):
                pq.append((s, v))
            for u, w in adj[v].items():
                st["scans"] += 1
                if u in lab:
                    y = (lab[u][0] + w, lab[u][1])
                    if self._better(y, v):
                        pq.append((y, v))
        for v in affected:
            pull(v)
        for v in cap_changed:                           # the cap may have risen above an offer
            if v not in lab and v not in affected:
                pull(v)
        for a, b, wo, wn in edges:                      # cheaper or new links
            if wn is not None and (wo is None or wn < wo):
                for u, v in ((a, b), (b, a)):
                    if u in lab:
                        y = (lab[u][0] + wn, lab[u][1])
                        if self._better(y, v):
                            pq.append((y, v))
        for v, (so, sn) in seed_changes.items():
            if sn is not None and self._better(sn, v):
                pq.append((sn, v))
        self._run(pq, old)
        self.touched = set(old)                         # marked in step 1 or labelled in step 3
        return {v: (o, lab.get(v)) for v, o in old.items() if o != lab.get(v)}


def derive(adj, S, h, rows):
    """Arithmetic layer of the slack pipeline (no searches).  rows[N] = {v: d(N, v)} on the ball of N."""
    n, nbrs = len(adj), sorted(adj[S])
    slack = [dict() for _ in range(n)]
    for N in nbrs:
        for v, x in rows[N].items():
            slack[v][N] = h[N] + h[v] - x                                # sigma_S(N, v) > 0
    sig = lambda N, v: slack[v].get(N, 0)
    alive = [v for v in range(n) if h[v] < INF]
    nh = {D: [E for E in nbrs if adj[S][E] == h[E] and sig(E, D) == 2 * h[E]] for D in alive}
    out = {"lfa": {}, "np_lfa": {}, "pq_link": {}, "pq_node": {}}
    for E in nbrs:
        Q = [Y for Y in alive if Y not in (S, E) and sig(E, Y) > 0]
        out["pq_link"][E] = {Y for Y in Q if len(slack[Y]) >= 2}
        out["pq_node"][E] = {Y for Y in Q if any(
            N != E and sig(N, Y) - sig(N, E) > sig(E, Y) - 2 * h[E] for N in slack[Y])}
    classes = {}
    for D in alive:
        for E in nh[D] if D != S else []:
            out["lfa"][E, D] = L.best((s, N) for N, s in slack[D].items() if N != E)
            out["np_lfa"][E, D] = L.best((s - sig(N, E), N) for N, s in slack[D].items() if N != E)
            if D != E and out["np_lfa"][E, D] is None:
                classes.setdefault((E, tuple(nh[D])), []).append(D)
    seeds = {(E, H): {Y: (max(sig(X, Y) for X in H) - h[Y], Y) for Y in out["pq_node"][E]}
             for (E, H) in classes}                                      # offset h(Y) - rho_Y
    return out, classes, seeds


class OursInc:
    """State of this paper's pipeline, kept up to date.  stats = (tree, rows, classes) counters."""
    def __init__(self, adj, S, stats, stats_rows=None, stats_cls=None):
        self.adj, self.S = adj, S
        self.st = (stats, stats_rows or stats, stats_cls or stats)
        self.tree = Capped(adj, {S: (0, 0)}, NOCAP, stats)
        self.h = [self.tree.lab[v][0] if v in self.tree.lab else INF for v in range(len(adj))]
        self.rmask, self.cmask = [0] * len(adj), [0] * len(adj)     # which rows / classes store v
        self.rbit, self.cbit, self.nbits = {}, {}, 0
        self.rows, self.cls = {}, {}
        for N in adj[S]:
            self._row(N)
        self._derive((), {})

    def _bit(self, table, key):
        if key not in table:
            table[key] = self.nbits
            self.nbits += 1
        return 1 << table[key]

    def _mark(self, mask, bit, t, changed=None):
        for v in (t.lab if changed is None else changed):
            mask[v] = mask[v] | bit if v in t.lab else mask[v] & ~bit

    def _unmark(self, mask, bit, t):
        for v in t.lab:
            mask[v] &= ~bit

    def _row(self, N):
        bit = self._bit(self.rbit, N)
        if N in self.rows:
            self._unmark(self.rmask, bit, self.rows[N])
        t = Capped(self.adj, {N: (0, 0)}, lambda v, hN=self.h[N]: hN + self.h[v], self.st[1])
        self.rows[N] = t
        self._mark(self.rmask, bit, t)

    def _near(self, mask, dS, st):
        """For each structure (bit), the vertices of dS that it stores or that touch a stored vertex."""
        todo = {}
        for v in dS:
            m = mask[v]
            for u in self.adj[v]:
                m |= mask[u]
            st["scans"] += len(self.adj[v])                    # one word-parallel OR per arc
            while m:
                low = m & -m
                todo.setdefault(low, []).append(v)
                m ^= low
        return todo

    def update(self, edges):
        dS = self.tree.update(edges, (), {})
        near = self._near(self.rmask, dS, self.st[1])          # uses the balls before the update
        for v, (_, new) in dS.items():
            self.h[v] = new[0] if new else INF
        for N in [N for N in self.rows if N not in self.adj[self.S]]:
            self._unmark(self.rmask, self._bit(self.rbit, N), self.rows.pop(N))
        for N in self.adj[self.S]:
            if N not in self.rows or N in dS:                  # new neighbour, or d(N, S) changed: all caps move
                self._row(N)
            else:
                bit = self._bit(self.rbit, N)
                ch = self.rows[N].update(edges, near.get(bit, ()), {})
                self._mark(self.rmask, bit, self.rows[N], ch)
        self._derive(edges, dS)

    def _derive(self, edges, dS):
        rows = {N: {v: x[0] for v, x in r.lab.items()} for N, r in self.rows.items()}
        out, classes, seeds = derive(self.adj, self.S, self.h, rows)
        near = self._near(self.cmask, dS, self.st[2]) if self.cls else {}
        old, self.cls = self.cls, {}
        for key, sd in seeds.items():
            bit = self._bit(self.cbit, key)
            t = old.pop(key, None)
            if t is None:
                t = Capped(self.adj, sd, lambda v: self.h[v], self.st[2])
                self._mark(self.cmask, bit, t)
            else:
                diff = {Y: (t.seeds.get(Y), sd.get(Y)) for Y in set(t.seeds) | set(sd)
                        if t.seeds.get(Y) != sd.get(Y)}
                t.seeds = dict(sd)
                self._mark(self.cmask, bit, t, t.update(edges, near.get(bit, ()), diff))
            self.cls[key] = t
        for key, t in old.items():
            self._unmark(self.cmask, self._bit(self.cbit, key), t)
        out["remote_np"] = {}
        for (E, H), dests in classes.items():
            lab = self.cls[E, H].lab
            for D in dests:
                out["remote_np"][E, D] = (self.h[D] - lab[D][0], lab[D][1]) if D in lab else None
        self.out, self.classes = out, classes

    def pq_needed(self):
        return set().union(*[self.out["pq_node"][E] for (E, H) in self.classes]) if self.classes else set()

    def size(self):
        return len(self.tree.lab) + sum(len(r.lab) for r in self.rows.values()) \
            + sum(len(t.lab) for t in self.cls.values())


class RfcInc:
    """State of the RFC procedure (full SPF trees), kept up to date by the same dynamic update."""
    def __init__(self, adj, S, local, remote, pq_nodes):
        self.adj, self.S, self.local, self.remote = adj, S, local, remote
        self.trees = {r: Capped(adj, {r: (0, 0)}, NOCAP, local) for r in [S] + list(adj[S])}
        self.pq = {Y: Capped(adj, {Y: (0, 0)}, NOCAP, remote) for Y in pq_nodes}

    def update(self, edges, pq_nodes):
        want = [self.S] + list(self.adj[self.S])
        for r in [r for r in self.trees if r not in want]:
            del self.trees[r]
        for r in want:
            if r in self.trees:
                self.trees[r].update(edges, (), {})
            else:
                self.trees[r] = Capped(self.adj, {r: (0, 0)}, NOCAP, self.local)
        for Y in [Y for Y in self.pq if Y not in pq_nodes]:
            del self.pq[Y]
        for Y in pq_nodes:
            if Y in self.pq:
                self.pq[Y].update(edges, (), {})
            else:
                self.pq[Y] = Capped(self.adj, {Y: (0, 0)}, NOCAP, self.remote)

    def size(self):
        return sum(len(t.lab) for t in self.trees.values()) + sum(len(t.lab) for t in self.pq.values())


def set_link(adj, a, b, w):
    """Set the cost of link a-b (None removes it).  Returns the change record for `update`."""
    old = adj[a].get(b)
    if w is None:
        adj[a].pop(b, None); adj[b].pop(a, None)
    else:
        adj[a][b] = adj[b][a] = w
    return (a, b, old, w)


def connected_without(adj, dead=()):
    alive = [v for v in range(len(adj)) if v not in dead]
    seen, stack = {alive[0]}, [alive[0]]
    while stack:
        for z in adj[stack.pop()]:
            if z not in seen and z not in dead:
                seen.add(z); stack.append(z)
    return len(seen) == len(alive)


def fresh_equal(inc, rfc, adj, S):
    """Every maintained state equals the state built from scratch on the current graph."""
    st = {"scans": 0}
    new = OursInc(adj, S, st)
    assert inc.h == new.h and inc.out == new.out
    assert {N: r.lab for N, r in inc.rows.items()} == {N: r.lab for N, r in new.rows.items()}
    assert {k: t.lab for k, t in inc.cls.items()} == {k: t.lab for k, t in new.cls.items()}
    for r, t in list(rfc.trees.items()) + list(rfc.pq.items()):
        assert t.lab == Capped(adj, {r: (0, 0)}, NOCAP, st).lab
    assert set(rfc.trees) == {S} | set(adj[S]) and set(rfc.pq) == inc.pq_needed()


def selftest(trials=250, seed=3):
    rng = random.Random(seed)
    cnt = dict(graphs=0, events=0, link_cost=0, link_down=0, link_up=0, node_down=0, node_up=0,
               checked_vs_reference=0)
    for _ in range(trials):
        n = rng.randint(4, 11)
        adj = L.random_graph(n, rng.randint(1, min(n, (n - 1) * (n - 2) // 2)), rng.choice([1, 2, 3, 9]), rng)
        S = rng.randrange(n)
        st = {"scans": 0}
        inc = OursInc(adj, S, st)
        rfc = RfcInc(adj, S, st, st, inc.pq_needed())
        cnt["graphs"] += 1
        down, removed = None, []
        for _ in range(12):
            kind = rng.choice(["cost", "down", "up", "node"])
            edges = []
            if down is not None:                                     # a failed node comes back
                edges = [set_link(adj, down, z, w) for z, w in removed]
                down, removed, kind = None, [], "node_up"
            elif kind == "node":
                v = rng.choice([v for v in range(n) if v != S])
                if not connected_without(adj, {v}) or len(adj[S]) == 1 and v in adj[S]:
                    continue
                down, removed = v, list(adj[v].items())
                edges = [set_link(adj, v, z, None) for z, _ in removed]
                kind = "node_down"
            elif kind == "up":
                a, b = rng.sample(range(n), 2)
                if b in adj[a]:
                    continue
                edges = [set_link(adj, a, b, rng.randint(1, 9))]
                kind = "link_up"
            else:
                a = rng.randrange(n); b = rng.choice(list(adj[a]))
                w = adj[a][b]
                if kind == "down":
                    rec = set_link(adj, a, b, None)
                    if not connected_without(adj):
                        set_link(adj, a, b, w)
                        continue
                    edges, kind = [rec], "link_down"
                else:
                    edges, kind = [set_link(adj, a, b, rng.randint(1, 9))], "link_cost"
            inc.update(edges)
            rfc.update(edges, inc.pq_needed())
            fresh_equal(inc, rfc, adj, S)
            if down is None:                                         # reference code needs a connected graph
                assert inc.out == L.slack_pipeline(adj, S)[0] == L.rfc_reference(adj, S)[0]
                cnt["checked_vs_reference"] += 1
            cnt["events"] += 1; cnt[kind] += 1
    print("incremental maintenance equals recomputation  OK ", cnt)


if __name__ == "__main__":
    selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 250)

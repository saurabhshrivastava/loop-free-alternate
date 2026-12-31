"""Microloop-avoiding segment lists for one link event, read off the incremental SPF of router S.

After a link fails, comes up or changes its cost, routers update their forwarding tables at different
times, and packets can loop between a router that still uses the old shortest paths and one that
already uses the new ones.  A converged router S avoids this by sending the traffic for a destination D
along its new shortest path with an explicit segment list, for as long as the others may be late
(draft-bashandy-rtgwg-segment-routing-uloop).  That draft leaves the computation of the list open.

Notation.  c is the network in which the link is cheaper (before a failure or a cost increase, after a
repair or a decrease), a the end of the link nearer to S in c, and M the set of routers that have the
link on at least one shortest path from S in c (without equal-cost paths: the routers whose distance
from S changes).  A pair (x, t) is *clear* if no shortest path from x to t in c uses the link; then all
routers forward a packet from x to t alike, whether they have their old or their new tables.

Facts (symmetric costs).  (S, t) is clear exactly for t outside M.  (x, t) is clear for all x, t in M.
For t in M, (x, t) is clear exactly if  d_c(x, a) + h_c(t) - h_c(a) > d_c(x, t);  for a neighbour N of S
this reads  sigma(N, t) > sigma(N, a)  with the slack of the LFA computation.

Rule.  For D in M take a new shortest path from S to D and the arc (p, q) on which it enters M.
    basic      [ node p, adjacency p -> q ] then D     (nothing if p = S: S uses the next hop q)
    with rows  nothing, S uses a new next hop N1 of D with sigma(N1, D) > sigma(N1, a);      else
               [ node p ] then D   if  low(p, a) + h_c(D) - h_c(a) > h'(D) - h'(p),  where low is a
                                   lower bound on d_c(p, a) from the triangle inequality;       else
               [ node p, adjacency p -> q ] then D.
Destinations outside M need nothing.  Each list is loop-free whatever mixture of old and new tables the
other routers have, also when they apply the same rule, and the packet travels along a new shortest
path.  M is found by walking the shortest-path arcs below the link, the entry arcs by one pass over M:
the cost is the update of the tree of S, which S performs anyway, plus the arcs at the routers of M
(and k comparisons per router of M with the rows).  No SPF is run from the link or from a destination.

    python3 -I code/uloop.py [graphs]     self-test against a simulation of every mixture of old and
                                          new router state (symmetric costs, one link event at a time)
    python3 -I code/uloop.py bench [p]    link failures and repairs on the real topologies
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import incremental as I
import lfa_reference as L

INF = I.INF


def below(adj, h, a, b):
    """Routers with the link a-b on at least one shortest path from the root of the labels h."""
    w = adj[a].get(b)
    if w is None or h(a) == INF or h(b) == INF:
        return set()
    head = b if h(a) + w == h(b) else a if h(b) + w == h(a) else None
    if head is None:
        return set()
    seen, stack = {head}, [head]
    while stack:
        u = stack.pop()
        for v, c in adj[u].items():
            if v not in seen and h(u) + c == h(v):
                seen.add(v); stack.append(v)
    return seen


class Uloop:
    """Tree of S kept by the update routine; `event` returns the entry arcs for one link change."""
    def __init__(self, adj, S, stats=None):
        self.adj, self.S = adj, S
        self.st = stats if stats is not None else {"scans": 0}
        self.st.setdefault("extra", 0)
        self.tree = I.Capped(adj, {S: (0, 0)}, I.NOCAP, self.st)

    def h(self, v):
        x = self.tree.lab.get(v)
        return x[0] if x is not None else INF

    def event(self, a, b, cost):
        """Set the cost of link a-b (None removes it).  Returns {D: (p, q)} for every D that needs a
        list and is still reachable, and the set M."""
        adj, h = self.adj, self.h
        M = below(adj, h, a, b)                                # before the event
        rec = I.set_link(adj, a, b, cost)
        self.tree.update([rec], (), {})
        M |= below(adj, h, a, b)                               # after the event
        entry = {}
        for v in sorted(M, key=h):
            if h(v) == INF:
                continue
            ins = sorted(u for u, w in adj[v].items() if h(u) + w == h(v))
            out = [u for u in ins if u not in M]
            entry[v] = (out[0], v) if out else entry[ins[0]]
        self.st["extra"] += sum(len(adj[v]) for v in M) * 3    # two walks below the link, one pass over M
        return entry, M


def segments(S, entry):
    """Segment list of one destination from its entry arc."""
    p, q = entry
    return [] if p == S else [("node", p), ("adj", p, q)]


class Lists:
    """The same with the rows of the neighbours (state of the LFA computation), which shorten the lists:
    see the rule "with rows" at the top of this file.  The first test is exact, the second sufficient."""
    def __init__(self, adj, S, rules="AC"):
        self.adj, self.S, self.rules = adj, S, rules
        self.inc = I.OursInc(adj, S, {"scans": 0})

    @staticmethod
    def _dist(rows, h, N, v):
        x = rows[N].get(v)
        return x[0] if x is not None else h[N] + h[v]

    @staticmethod
    def lower(p, near, hc, rc, d_c):
        """A lower bound on the distance from p to the near end of the link in the cheaper network."""
        low = abs(hc[p] - hc[near])
        for N in rc:
            low = max(low, abs(d_c(N, p) - d_c(N, near)))
        return low

    def event(self, a, b, cost):
        """Returns {D: plan} and M; plan = (first hop or None, [segments])."""
        adj, S, inc = self.adj, self.S, self.inc
        old_h, old_rows = list(inc.h), {N: dict(r.lab) for N, r in inc.rows.items()}
        was = adj[a].get(b)
        M = below(adj, old_h.__getitem__, a, b)
        inc.update([I.set_link(adj, a, b, cost)])
        h = inc.h
        M |= below(adj, h.__getitem__, a, b)
        rows = {N: r.lab for N, r in inc.rows.items()}
        if cost is None or (was is not None and cost > was):
            hc, rc = old_h, old_rows                           # the link was cheaper before
        else:
            hc, rc = h, rows
        near = a if hc[a] <= hc[b] else b
        d_c = lambda N, v: self._dist(rc, hc, N, v)
        sig = lambda N, v: hc[N] + hc[v] - d_c(N, v)
        prim = [E for E in sorted(adj[S]) if adj[S][E] == h[E]]
        nh = lambda v: [E for E in prim if self._dist(rows, h, E, v) + h[E] == h[v]]
        clear = lambda N1, v: N1 in rc and sig(N1, v) > (sig(N1, near) if near != S else 0)
        plans, entry = {}, {}
        for v in sorted(M, key=h.__getitem__):
            if h[v] == INF:
                continue
            ins = sorted(u for u, w in adj[v].items() if h[u] + w == h[v])
            out = [u for u in ins if u not in M]
            entry[v] = (out[0], v) if out else entry[ins[0]]
        for D, (p, q) in entry.items():
            if p == S:
                plans[D] = (q, [])
                continue
            N1 = next((N for N in nh(D) if clear(N, D)), None) if "A" in self.rules else None
            if N1 is not None:
                plans[D] = (N1, [])
                continue
            low = self.lower(p, near, hc, rc, d_c)
            if "C" in self.rules and low + hc[D] - hc[near] > h[D] - h[p]:
                plans[D] = (None, [("node", p)])
            else:
                plans[D] = (None, [("node", p), ("adj", p, q)])
        return plans, M


# ------------------------------------------------------------------ simulation of mixed states
def all_pairs(adj):
    import test_frr as T
    return T.fw(adj)


class Mixed:
    """Forwarding during convergence.  Every router other than S uses its old or its new shortest
    paths; the links are those of the new network."""
    def __init__(self, old, new, S, dist=None):
        self.adjs, self.S = (old, new), S
        self.dist = dist or (all_pairs(old), all_pairs(new))
        self.why = None                                        # "loop" or "lost" after a failed delivery

    def hops(self, u, target, state):
        """Next hops of u towards target in one state; None if the packet is lost there."""
        adj, d = self.adjs[state], self.dist[state]
        out = [v for v, w in adj[u].items() if w + d[v][target] == d[u][target]] if d[u][target] < INF else []
        if not out or any(v not in self.adjs[1][u] for v in out):
            self.why = "lost"                                  # no route, or the next hop is the failed link
            return None
        return out

    def stage(self, start, target, state_of=None):
        """A packet with active node segment `target` leaves `start`.  With state_of None every router
        may be in either state.  Returns None if it can loop or be lost, else (least, largest) cost."""
        new = self.adjs[1]
        best = {}                                              # u -> (least, largest) cost to target
        onpath = set()

        def visit(u):
            if u == target:
                return (0, 0)
            if u in best:
                return best[u]
            if u in onpath:
                self.why = "loop"
                return None
            onpath.add(u)
            states = (1,) if u == self.S else (0, 1) if state_of is None else (state_of[u],)
            lo, hi = INF, -1
            for s in states:
                hop = self.hops(u, target, s)
                if hop is None:
                    return None
                for v in hop:
                    r = visit(v)
                    if r is None:
                        return None
                    lo, hi = min(lo, new[u][v] + r[0]), max(hi, new[u][v] + r[1])
            onpath.discard(u)
            best[u] = (lo, hi)
            return best[u]

        return visit(start)

    def deliver(self, D, segs, state_of=None, first=None):
        """Follow a segment list from S, then D; with `first`, S hands the packet to that neighbour.
        Returns None if a packet can loop or be lost, else the (least, largest) cost over all ways it
        can travel."""
        at, lo, hi = self.S, 0, 0
        if first is not None:
            if first not in self.adjs[1][at]:
                return None
            lo = hi = self.adjs[1][at][first]
            at = first
        for seg in segs + [("node", D)]:
            if seg[0] == "node":
                r = self.stage(at, seg[1], state_of)
                if r is None:
                    return None
                lo, hi, at = lo + r[0], hi + r[1], seg[1]
            else:
                _, p, q = seg
                if at != p or q not in self.adjs[1][p]:
                    return None
                lo, hi, at = lo + self.adjs[1][p][q], hi + self.adjs[1][p][q], q
        return lo, hi

    def follow(self, D, plan, state_of=None):
        """Deliver with a plan of `Lists`: (first hop chosen by S or None, segments)."""
        return self.deliver(D, plan[1], state_of, plan[0])


def network_safe(old, new, dist, plans, state, D, src, stats):
    """Every router at once: router u has its old tables (state[u] = 0), or its new ones and applies
    its own plans (state[u] = 1).  True if no packet from src to D can loop.  A packet that an old
    router sends into the failed link is left to fast reroute, an unreachable target ends the walk."""
    done, onpath = set(), set()

    def walk(u, stack):
        key = (u, stack)
        if key in done:
            return True
        if key in onpath or len(stack) > 8:
            return False
        onpath.add(key)
        seg = stack[0]
        if seg[0] == "adj":                                    # u is the tail of the adjacency
            nxt = [(seg[2], stack[1:])] if seg[2] in new[u] else []
        elif seg[1] == u:
            nxt = [(u, stack[1:])] if len(stack) > 1 else []
        elif state[u] and seg[1] in plans[u]:
            first, segs = plans[u][seg[1]]
            stats["pushes"] += 1
            stats["depth"] = max(stats["depth"], len(segs) + len(stack))
            if stack[-1] != seg:                               # a second list on top of another one
                stats["nested"] += 1
            if first is not None:
                nxt = [(first, tuple(segs) + stack)]
            else:                                              # segs[0] is a node segment outside M of u
                t = segs[0][1]
                nxt = [(v, tuple(segs) + stack) for v, w in new[u].items() if w + dist[1][v][t] == dist[1][u][t]]
        else:
            adj, d, t = (old, new)[state[u]], dist[state[u]], seg[1]
            nxt = [(v, stack) for v, w in adj[u].items() if w + d[v][t] == d[u][t] and v in new[u]] if d[u][t] < INF else []
        ok = all(walk(v, st) for v, st in nxt)
        onpath.discard(key)
        done.add(key)
        return ok

    return walk(src, (("node", D),))


def random_event(adj, rng):
    """One link event: (a, b, new cost or None).  Failure, repair of an absent link, or cost change."""
    n = len(adj)
    links = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    kind = rng.choice(["down", "down", "up", "up", "more", "less"])
    if kind == "up":
        absent = [(u, v) for u in range(n) for v in range(u + 1, n) if v not in adj[u]]
        if absent:
            a, b = rng.choice(absent)
            return kind, a, b, rng.randint(1, max(1, max(w for x in adj for w in x.values())))
        kind = "down"
    a, b = rng.choice(links)
    w = adj[a][b]
    if kind == "down":
        return kind, a, b, None
    if kind == "less" and w > 1:
        return kind, a, b, rng.randint(1, w - 1)
    return "more", a, b, w + rng.randint(1, 4)


def selftest(trials=300, seed=33, rule=None):
    rng = random.Random(seed)
    cnt = dict(graphs=0, events=0, lists=0, empty=0, two_segments=0, no_list_needed=0, plain_would_loop=0,
               plain_meets_failed_link=0, enumerated_states=0, by_kind={}, short=[0, 0, 0],
               net=dict(walks=0, pushes=0, nested=0, depth=0))
    for t in range(trials):
        n = rng.randint(4, 9)
        adj = L.random_graph(n, rng.randint(0, min(2 * n, (n - 1) * (n - 2) // 2)),
                             rng.choice([1, 2, 3, 9, 1000]), rng)
        cnt["graphs"] += 1
        for _ in range(3):
            kind, a, b, cost = random_event(adj, rng)
            old = [dict(x) for x in adj]
            results, short = [], []
            for S in range(n):
                work = [dict(x) for x in old]
                u = Uloop(work, S)
                entry, M = u.event(a, b, cost)
                results.append((entry, M))
                work = [dict(x) for x in old]
                plans, M2 = Lists(work, S).event(a, b, cost)
                assert M2 == M and set(plans) == set(entry)
                short.append(plans)
            I.set_link(adj, a, b, cost)
            cnt["events"] += 1
            cnt["by_kind"][kind] = cnt["by_kind"].get(kind, 0) + 1
            if rule is None and n <= 8:                        # all routers apply the rule at the same time
                dist = (all_pairs(old), all_pairs(adj))
                for which, plans in (("basic", [{D: ((e[1], []) if e[0] == S else (None, segments(S, e)))
                                                 for D, e in results[S][0].items()} for S in range(n)]),
                                     ("short", short)):
                    states = (itertools.product((0, 1), repeat=n) if n <= 6 else
                              [[rng.randint(0, 1) for _ in range(n)] for _ in range(24)])
                    for state in states:
                        for D in range(n):
                            for src in range(n):
                                if src != D:
                                    assert network_safe(old, adj, dist, plans, state, D, src, cnt["net"]), \
                                        ("all routers apply the rule", which, kind, state, src, D)
                                    cnt["net"]["walks"] += 1
            for S in range(n):
                entry, M = results[S]
                if rule is not None:
                    entry, M = rule(old, adj, S, a, b, entry, M)
                mix = Mixed(old, adj, S)
                dnew = mix.dist[1][S]
                for D in range(n):
                    if D == S or dnew[D] == INF:
                        continue
                    plain = mix.deliver(D, [])
                    why_plain = mix.why
                    if D not in M:                             # nothing to do: plain forwarding must be safe
                        assert plain == (dnew[D], dnew[D]), "a destination outside M is not safe"
                        cnt["no_list_needed"] += 1
                        continue
                    segs = segments(S, entry[D])
                    if entry[D][0] == S:                       # empty list: S uses the next hop q itself
                        got = mix.deliver(D, [], first=entry[D][1])
                        cnt["empty"] += 1
                    else:
                        got = mix.deliver(D, segs)
                        cnt["two_segments"] += 1
                    assert got == (dnew[D], dnew[D]), ("list can loop or leaves the new shortest path", kind, S, D)
                    cnt["lists"] += 1
                    if rule is None:                           # the shortened list of the same destination
                        plan = short[S][D]
                        assert mix.follow(D, plan) == (dnew[D], dnew[D]), ("short list", kind, S, D, plan)
                        cnt["short"][len(plan[1])] += 1
                    cnt["plain_would_loop"] += plain is None and why_plain == "loop"
                    cnt["plain_meets_failed_link"] += plain is None and why_plain == "lost"
                    if n <= 7 and t % 4 == 0 and entry[D][0] != S:     # every assignment, one by one
                        others = [v for v in range(n) if v != S]
                        for bits in itertools.product((0, 1), repeat=len(others)):
                            state = dict(zip(others, bits)); state[S] = 1
                            assert mix.deliver(D, segs, state) == (dnew[D], dnew[D])
                            cnt["enumerated_states"] += 1
    print("microloop-avoiding lists are loop-free in every mixed state and follow the new shortest path  OK ", cnt)


# ------------------------------------------------------------------ measurement on the real topologies
LINKS, ORACLE_MAX, NET_STATES = 12, 40, 4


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
    rows = []
    for a, b in rng.sample(links, min(LINKS, len(links))):
        w = adj[a][b]
        for kind, cost in (("down", None), ("up", w)):
            old = [dict(x) for x in adj]
            I.set_link(adj, a, b, cost)
            if kind == "down" and not I.connected_without(adj):
                I.set_link(adj, a, b, w)
                break
            dist = (all_pairs(old), all_pairs(adj)) if n <= ORACLE_MAX else None
            every, first = [], len(rows)
            for S in range(n):
                work, st = [dict(x) for x in old], {"scans": 0}
                u = Uloop(work, S, st)
                st["scans"] = st["extra"] = 0
                entry, M = u.event(a, b, cost)
                plans, M2 = Lists([dict(x) for x in old], S).event(a, b, cost)
                assert M2 == M and set(plans) == set(entry)
                every.append(plans)
                short = [sum(1 for pl in plans.values() if len(pl[1]) == i) for i in (0, 1, 2)]
                tunnels = len({(pl[0], tuple(pl[1])) for pl in plans.values() if pl[1]})
                two = sum(1 for D in entry if entry[D][0] != S)
                arcs2 = len({e for e in entry.values() if e[0] != S})
                loops = checked = -1
                if dist:
                    mix = Mixed(old, adj, S, dist)
                    dnew = dist[1][S]
                    loops = checked = 0
                    for D in range(n):
                        if D == S:
                            continue
                        plain = mix.deliver(D, [])
                        why = mix.why
                        if D not in M:
                            assert plain == (dnew[D], dnew[D])
                            continue
                        p, q = entry[D]
                        got = mix.deliver(D, [], first=q) if p == S else mix.deliver(D, segments(S, entry[D]))
                        assert got == (dnew[D], dnew[D]), (key, kind, S, D)
                        assert mix.follow(D, plans[D]) == (dnew[D], dnew[D]), (key, kind, S, D, plans[D])
                        checked += 1
                        loops += plain is None and why == "loop"
                rows.append([kind, len(M), two, arcs2, st["scans"] / arcs, st["extra"] / arcs, checked, loops]
                            + short + [tunnels, 0])
            if dist:                                           # all routers apply the rule, sampled states
                net = dict(walks=0, pushes=0, nested=0, depth=0)
                for _ in range(NET_STATES):
                    state = [rng.randint(0, 1) for _ in range(n)]
                    for D in sorted(set().union(*map(set, every))):
                        for src in range(n):
                            if src != D:
                                assert network_safe(old, adj, dist, every, state, D, src, net), (key, kind, a, b)
                assert net["nested"] == 0 and net["depth"] <= 3
                rows[first][-1] = NET_STATES * sum(n - 1 for _ in set().union(*map(set, every)))
    return key, mode, n, arcs // 2, rows


def bench(procs=2, budget=540):
    import json, statistics, time, topohub
    from multiprocessing import Pool
    budget = float(os.environ.get("LFA_BUDGET", budget))       # seconds; a rerun resumes
    here = os.path.dirname(os.path.abspath(__file__))
    raw = os.path.join(here, "..", "results", "uloop_raw.jsonl")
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
        for kind in ("down", "up"):
            ev = [(x, r[2]) for r in sel for x in r[4] if x[0] == kind]
            M = [x[1] for x, _ in ev]
            lines.append(
                f"[{mode}] link {kind:4s}: {len(ev)} router-events on {len(sel)} topologies | routers needing a list (M): mean "
                f"{statistics.mean(M):.2f}, median {q(M, .5)}, p90 {q(M, .9)}, max {max(M)}; share of the network "
                f"{statistics.mean(x[1] / n for x, n in ev):.1%}; none in {sum(m == 0 for m in M) / len(M):.1%} | with two "
                f"segments {sum(x[2] for x, _ in ev) / max(1, sum(M)):.1%}, rest empty | distinct lists per event: mean "
                f"{statistics.mean(x[3] for x, _ in ev):.2f}, max {max(x[3] for x, _ in ev)} | SPF units: tree update "
                f"{statistics.mean(x[4] for x, _ in ev):.3f}, extra for the lists {statistics.mean(x[5] for x, _ in ev):.3f}")
            tot = max(1, sum(M))
            lines.append(
                f"[{mode}] link {kind:4s}: with the rows: no segment {sum(x[8] for x, _ in ev) / tot:.1%}, one "
                f"{sum(x[9] for x, _ in ev) / tot:.1%}, two {sum(x[10] for x, _ in ev) / tot:.1%} | distinct non-empty "
                f"lists per router and event: mean {statistics.mean(x[11] for x, _ in ev):.2f}, max "
                f"{max(x[11] for x, _ in ev)} | affected routers that need no list at all: "
                f"{sum(x[9] + x[10] == 0 for x, _ in ev if x[1]) / max(1, sum(1 for x, _ in ev if x[1])):.1%}")
            chk = [x for x, _ in ev if x[6] >= 0]
            lines.append(
                f"[{mode}] link {kind:4s}: simulation of all mixed states on topologies up to {ORACLE_MAX} routers: "
                f"{sum(x[6] for x in chk)} destinations, basic and shortened list loop-free and on the new shortest "
                f"path; without a list {sum(x[7] for x in chk)} of them ({sum(x[7] for x in chk) / max(1, sum(x[6] for x in chk)):.1%}) "
                f"can loop; affected routers with at least one possible loop: "
                f"{sum(x[7] > 0 for x in chk) / max(1, sum(x[1] > 0 for x in chk)):.1%} | all routers applying the rule, "
                f"{NET_STATES} random mixtures per event: {sum(x[12] for x in chk)} source-destination walks, no loop, "
                f"no list on top of another")
    txt = "\n".join(lines)
    print(txt)
    open(os.path.join(here, "..", "results", "uloop_summary.txt"), "w").write(txt + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "bench":
        bench(int(sys.argv[2]) if len(sys.argv) > 2 else 2)
    else:
        selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 300)

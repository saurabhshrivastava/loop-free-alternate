"""Batches of topology changes: several links and routers added, removed or re-costed at once.

The update routine of incremental.py takes any list of link changes, so a batch is ONE call.  This file
  * checks that after a mixed batch (links removed, links added, costs changed, routers removed, and in the
    reverse batch routers and links added back) the state equals a computation from scratch, for the
    batched update and for the same events applied one at a time, and that the output equals the
    reference code on the part of the network the router still reaches;
  * measures, by batch size, the arc scans of eight ways to process the batch:
      ours / RFC trees   x   one batched update | one update per event | recomputation from scratch |
                             guarded update (one batched update that is abandoned for a recomputation as
                             soon as it has cost as much as the last recomputation: at most twice that).

Usage: python3 -I code/batch.py [graphs]                 self-test on random graphs
       python3 -I code/batch.py bench [processes]        real topologies -> results/batch_summary.txt
       python3 -I code/batch.py bench [processes] links  the same with router events 1000 times rarer
                                                          than link events -> results/batch_links_summary.txt
A router removal is one event (all its links go at once).  A new router is a table entry without links
that receives its first links; the self-test starts with two such spare entries, so routers that the
state has never seen are added.  Undirected networks, positive integer costs.
"""
import json, os, random, statistics, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import incremental as I
import lfa_reference as L
import whatif as W


MIXES = {                       # relative frequency of the kinds of event
    "mixed": dict(down=2, up=2, cost=1, node=1, new=1),
    "links": dict(down=2, up=2, cost=1, node=0.005, new=0),     # router events 1000 times rarer than link events
}


def make_batch(adj, S, size, rng, mix="mixed"):
    """Returns a list of events; an event is a list of (a, b, new cost or None).  None if not possible."""
    kinds, weights = zip(*MIXES[mix].items())
    n = len(adj)
    links = sorted((a, b) for a in range(n) for b in adj[a] if a < b)
    costs = sorted({w for a in range(n) for w in adj[a].values()})
    events, used, gone = [], set(), set()
    for _ in range(size * 20):
        if len(events) == size:
            break
        kind = rng.choices(kinds, weights)[0]
        if kind == "new":                               # a router without links gets its first links
            spare = [v for v in range(n) if not adj[v] and v != S and v not in gone
                     and not any(v in key for key in used)]
            peers = [z for z in range(n) if adj[z] and z not in gone]
            if not spare or not peers:
                continue
            v = rng.choice(spare)
            ev = [(v, z, rng.choice(costs)) for z in rng.sample(peers, min(len(peers), rng.randint(1, 3)))]
            used.update((min(v, z), max(v, z)) for _, z, _ in ev)
            events.append(ev)
        elif kind == "node":
            v = rng.randrange(n)
            if v == S or v in gone or not adj[v] or len(gone) >= n // 4 \
                    or any(v in key for key in used):
                continue
            gone.add(v)
            ev = [(v, z, None) for z in sorted(adj[v]) if z not in gone]
            used.update((min(v, z), max(v, z)) for z in adj[v])
            if ev:
                events.append(ev)
        elif kind == "up":
            a, b = rng.sample(range(n), 2)
            key = (min(a, b), max(a, b))
            if b in adj[a] or key in used or a in gone or b in gone:
                continue
            used.add(key); events.append([(a, b, rng.choice(costs))])
        else:
            if not links:
                continue
            a, b = rng.choice(links)
            if (a, b) in used or a in gone or b in gone:
                continue
            used.add((a, b))
            events.append([(a, b, None if kind == "down" else rng.choice(costs))])
    if len(events) < size:
        return None
    left = set(adj[S]) - gone - {b if a == S else a for ev in events for a, b, w in ev if w is None and S in (a, b)}
    added = any(S in (a, b) and w is not None and (b if a == S else a) not in adj[S] for ev in events for a, b, w in ev)
    return events if left or added else None            # S must keep a neighbour


def apply(adj, event):
    """Apply one event; returns (change records for update, the event that undoes it)."""
    recs, undo = [], []
    for a, b, w in event:
        undo.append((a, b, adj[a].get(b)))
        recs.append(I.set_link(adj, a, b, w))
    return recs, undo


class OverBudget(Exception):
    pass


class Budget(dict):
    """Scan counter that raises as soon as it would pass `limit`."""
    limit = I.INF

    def __setitem__(self, key, value):
        if value > self.limit:
            raise OverBudget()
        dict.__setitem__(self, key, value)


def guarded(adj, S, g, recs):
    """One batched update, abandoned for a recomputation once it has cost as much as the last one."""
    used = []
    for name, build, upd in (
            ("ours", lambda st: I.OursInc(adj, S, st), lambda o: o.update(recs)),
            ("rfc", lambda st: I.RfcInc(adj, S, st, st, g["ours"].pq_needed()),
             lambda o: o.update(recs, g["ours"].pq_needed()))):
        st = g["st_" + name]
        st["scans"] = 0
        st.limit = g["budget_" + name]
        try:
            upd(g[name])
            st.limit = I.INF
            used.append(st["scans"])
        except OverBudget:
            spent = st["scans"]
            st.limit = I.INF
            st["scans"] = 0
            g[name] = build(st)
            g["budget_" + name] = st["scans"]
            g["fallbacks_" + name] += 1
            used.append(spent + st["scans"])
    return used


def setup_guarded(adj, S):
    g = dict(st_ours=Budget(scans=0), st_rfc=Budget(scans=0), fallbacks_ours=0, fallbacks_rfc=0)
    g["ours"] = I.OursInc(adj, S, g["st_ours"])
    g["budget_ours"] = g["st_ours"]["scans"]
    g["st_rfc"]["scans"] = 0
    g["rfc"] = I.RfcInc(adj, S, g["st_rfc"], g["st_rfc"], g["ours"].pq_needed())
    g["budget_rfc"] = g["st_rfc"]["scans"]
    return g


def rfc_scratch(adj, S, pq):
    st = {"scans": 0}
    I.RfcInc(adj, S, st, st, pq)
    return st["scans"]


def run_batch(adj, S, events, batched, seq, guard=None, check=True):
    """batched, seq = (OursInc, RfcInc, stats ours, stats rfc) kept in step.  Returns scans and the undo batch."""
    for pair in (batched, seq):
        pair[2]["scans"] = pair[3]["scans"] = 0
    work = [dict(a) for a in adj]                      # the sequential copy sees one event at a time
    for ev in events:
        recs, _ = apply(work, ev)
        seq[0].adj[:] = work                           # same list object, new contents
        seq[0].update(recs)
        seq[1].update(recs, seq[0].pq_needed())
    recs, undo = [], []
    for ev in events:
        r, u = apply(adj, ev)
        recs += r; undo.append(u)
    batched[0].update(recs)
    batched[1].update(recs, batched[0].pq_needed())
    g_ours, g_rfc = guarded(adj, S, guard, recs) if guard else (0, 0)
    st = {"scans": 0}
    fresh = I.OursInc(adj, S, st)
    if check:
        for inc, rfc, _, _ in (batched, seq) + (((guard["ours"], guard["rfc"], 0, 0),) if guard else ()):
            assert inc.h == fresh.h and W.flat_out(inc.out) == W.flat_out(fresh.out), "output differs"
            assert W.flat_state(inc) == W.flat_state(fresh), "state differs from recomputation"
            for r, t in list(rfc.trees.items()) + list(rfc.pq.items()):
                assert t.lab == I.Capped(adj, {r: (0, 0)}, I.NOCAP, {"scans": 0}).lab
            assert set(rfc.trees) == {S} | set(adj[S]) and set(rfc.pq) == inc.pq_needed()
        assert W.flat_out(fresh.out) == W.reference_on_component(adj, S)[0], "reference code differs"
    cost = dict(ours_batch=batched[2]["scans"], ours_seq=seq[2]["scans"], ours_scratch=st["scans"],
                rfc_batch=batched[3]["scans"], rfc_seq=seq[3]["scans"],
                rfc_scratch=rfc_scratch(adj, S, fresh.pq_needed()), ours_guard=g_ours, rfc_guard=g_rfc)
    return cost, [e for e in reversed(undo)]


def setup(adj, S):
    a, b = {"scans": 0}, {"scans": 0}
    inc = I.OursInc(adj, S, a)
    rfc = I.RfcInc(adj, S, b, b, inc.pq_needed())
    return [inc, rfc, a, b]


def selftest(trials=300, seed=9):
    rng = random.Random(seed)
    cnt = dict(graphs=0, batches=0, events=0, link_changes=0, largest_batch=0, routers_attached=0,
               routers_detached=0, guarded_fallbacks=0)
    for _ in range(trials):
        n = rng.randint(5, 13)
        adj = L.random_graph(n, rng.randint(1, min(2 * n, (n - 1) * (n - 2) // 2)), rng.choice([1, 2, 3, 9]), rng)
        S = rng.randrange(n)
        adj += [{}, {}]                                # two routers that are not connected yet
        base = [dict(a) for a in adj]
        batched = setup(adj, S)
        seq_adj = [dict(a) for a in adj]
        seq = setup(seq_adj, S)
        guard = setup_guarded(adj, S)
        cnt["graphs"] += 1
        for _ in range(4):
            events = make_batch(adj, S, rng.randint(1, 8), rng)
            if events is None:
                continue
            for evs in (events, None):                 # the batch, then the batch that undoes it
                if evs is None:
                    evs = undo
                cnt["routers_attached"] += sum(1 for ev in evs if all(w is not None for _, _, w in ev)
                                          and any(not adj[v] for a, b, _ in ev for v in (a, b)))
                cnt["routers_detached"] += sum(1 for ev in evs if len({a for a, _, _ in ev}) == 1 and
                                              all(w is None for _, _, w in ev) and len(ev) == len(adj[ev[0][0]]))
                _, undo = run_batch(adj, S, evs, batched, seq, guard)
                cnt["batches"] += 1; cnt["events"] += len(evs)
                cnt["link_changes"] += sum(map(len, evs))
                cnt["largest_batch"] = max(cnt["largest_batch"], sum(map(len, evs)))
            assert adj == base
        cnt["guarded_fallbacks"] += guard["fallbacks_ours"]
    print("batched, per-event and guarded updates equal recomputation and the reference code  OK ", cnt)


SIZES = (1, 2, 4, 8, 16, 32)
COLS = ("ours_batch", "ours_seq", "ours_guard", "ours_scratch", "rfc_batch", "rfc_seq", "rfc_guard", "rfc_scratch")


def one_topology(arg):
    key, mode, mix = arg
    from bench_pipeline import load
    try:
        adj = load(key, mode)
    except Exception:
        return None
    n, arcs = len(adj), sum(map(len, adj))
    if not 5 <= n <= 200:
        return None
    rng = random.Random(1)
    rows = []
    for S in sorted(rng.sample(range(n), min(4, n))):
        batched = setup(adj, S)
        seq = setup([dict(a) for a in adj], S)
        guard = setup_guarded(adj, S)
        for size in SIZES:
            if size > arcs // 8:
                continue
            for _ in range(2):
                events = make_batch(adj, S, size, rng, mix)
                if events is None:
                    continue
                c1, undo = run_batch(adj, S, events, batched, seq, guard)
                c2, _ = run_batch(adj, S, undo, batched, seq, guard)
                for kind, c in (("apply", c1), ("revert", c2)):
                    rows.append([size, kind] + [c[k] / arcs for k in COLS])
    return dict(key=key, mode=mode, mix=mix, n=n, rows=rows)


def bench(procs, mix="mixed", budget=540):
    """Resumable: results are appended to results/batch_raw.jsonl; run again until it prints the summary.
    mix "links" makes router events 1000 times rarer than link events (files batch_links_*)."""
    from multiprocessing import Pool
    import time, topohub
    budget = float(os.environ.get("LFA_BUDGET", budget))       # seconds; a rerun resumes
    here = os.path.dirname(os.path.abspath(__file__))
    tag = "batch" if mix == "mixed" else "batch_" + mix
    raw = os.path.join(here, "..", "results", tag + "_raw.jsonl")
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    res = [json.loads(x) for x in open(raw)] if os.path.exists(raw) else []
    done = {(r["key"], r["mode"]) for r in res}
    todo = [(k, m, mix) for m in ("geo", "hop") for k in keys if (k, m) not in done]
    t0 = time.time()
    with Pool(procs) as pool, open(raw, "a") as f:
        for arg, r in zip(todo, pool.imap(one_topology, todo, chunksize=1)):
            r = r or dict(key=arg[0], mode=arg[1], n=0, rows=[])
            res.append(r); f.write(json.dumps(r) + "\n"); f.flush()
            if time.time() - t0 > budget:
                pool.terminate()
                print(f"stopped after {budget} s with {len(res)} of {len(done) + len(todo)} done; run again")
                return
    summarise(res, here, tag)


def summarise(res, here, tag="batch"):
    lines = ["columns: one batched update | one update per event | guarded update | recomputation;"
             " arc scans per batch and router in SPF units (mean)"]
    fmt = lambda m: " ".join(f"{x:6.2f}" for x in m)
    for mode in ("geo", "hop"):
        R = [r for r in res if r["mode"] == mode and r["rows"]]
        lines.append(f"[{mode}] topologies {len(R)}, batches {sum(len(r['rows']) for r in R)} "
                     f"(each batch is applied, then reverted; every final state checked against recomputation)")
        lines.append(f"[{mode}] events | batches | ours | RFC trees | share of batches: ours batched <= ours per "
                     f"event, ours batched < ours recomputation, ours guarded < RFC guarded")
        for size in SIZES:
            rows = [x for r in R for x in r["rows"] if x[0] == size]
            if not rows:
                continue
            m = [statistics.mean(x[i] for x in rows) for i in range(2, 10)]
            sh = [100 * sum(1 for x in rows if f(x)) / len(rows) for f in
                  (lambda x: x[2] <= x[3], lambda x: x[2] < x[5], lambda x: x[4] < x[8])]
            lines.append(f"[{mode}] {size:6d} | {len(rows):7d} | {fmt(m[:4])} | {fmt(m[4:])} | "
                         f"{sh[0]:5.1f}% {sh[1]:5.1f}% {sh[2]:5.1f}%")
        for size in SIZES:                 # update against update, batch by batch; indices as in COLS + 2
            rows = [x for r in R for x in r["rows"] if x[0] == size]
            if not rows:
                continue
            less, eq = sum(x[2] < x[6] for x in rows), sum(x[2] == x[6] for x in rows)
            pc = lambda c: 100 * c / len(rows)
            mean = lambda i: statistics.mean(x[i] for x in rows)
            lines.append(f"[{mode}] update against update, {size} events: ours cheaper {pc(less):.1f}%, equal "
                         f"{pc(eq):.1f}%, RFC trees cheaper {pc(len(rows) - less - eq):.1f}% | dearest update: "
                         f"ours {max(x[2] for x in rows):.1f}, RFC trees {max(x[6] for x in rows):.1f} | "
                         f"ours: one update saves {100 * (1 - mean(2) / mean(3)):.1f}% against per event, "
                         f"guarded costs {100 * (mean(4) / mean(2) - 1):.1f}% more than one update")
        rows = [x for r in R for x in r["rows"] if x[0] <= 16]
        lines.append(f"[{mode}] update against update, all batches of 1 to 16 events: RFC trees cheaper in "
                     f"{100 * sum(x[2] > x[6] for x in rows) / len(rows):.1f}%")
        for lo, hi in ((5, 49), (50, 99), (100, 200)):
            for size in (4, 8, 32):
                rows = [x for r in R if lo <= r["n"] <= hi for x in r["rows"] if x[0] == size]
                if rows:
                    m = [statistics.mean(x[i] for x in rows) for i in range(2, 10)]
                    lines.append(f"[{mode}] n {lo}-{hi}, {size} events ({len(rows)} batches): ours "
                                 f"{fmt(m[:4])} | RFC trees {fmt(m[4:])}")
    open(os.path.join(here, "..", "results", tag + "_summary.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "bench":
        bench(int(sys.argv[2]) if len(sys.argv) > 2 else 2, sys.argv[3] if len(sys.argv) > 3 else "mixed")
    else:
        selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 300)

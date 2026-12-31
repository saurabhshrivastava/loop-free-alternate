"""Single-failure tables: a longer first run that turns the first failure into a table patch.

First run (per router S, on the current "base" topology):
  build the state of incremental.py, then for EVERY link and EVERY other router f (also those whose
  failure disconnects the network), apply the failure with the incremental routine, record
      d_out[f]    the entries of the output that change   (alternates, PQ sets, remote alternates)
      d_state[f]  the stored labels that change           (tree of S, rows, class searches)
  and roll back.
When f fails:      patch the output with d_out[f]         cost |d_out[f]| writes, no search, no queue
When f returns:    undo the patch                         same cost
Second failure while f is down: patch the state with d_state[f] (again no search) and continue with
the incremental routine of incremental.py; the tables are rebuilt in the background.

`python3 -I code/whatif.py [graphs]` checks, on random graphs, that for every failure the patched output
and the patched state equal a computation from scratch on the failed network, that the patched output
equals the reference code of lfa_reference.py run on the part of the network S still reaches, and that
undoing restores the base exactly.
`python3 -I code/whatif.py bench [processes] [seconds]` measures the real topologies (resumable).
Undirected networks with positive integer costs.
"""
import json, os, random, statistics, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import incremental as I
import lfa_reference as L

MISSING = None


def flat_out(out):
    """The output as one dictionary of entries."""
    f = {}
    for kind in ("lfa", "np_lfa", "remote_np"):
        for (E, D), val in out[kind].items():
            f[kind, E, D] = val if val is not None else "none"
    for kind in ("pq_link", "pq_node"):
        for E, members in out[kind].items():
            for Y in members:
                f[kind, E, Y] = True
    return f


def flat_state(inc):
    s = {("tree", v): x for v, x in inc.tree.lab.items()}
    for N, r in inc.rows.items():
        for v, x in r.lab.items():
            s["row", N, v] = x
    for key, t in inc.cls.items():
        for v, x in t.lab.items():
            s["class", key, v] = x
    return s


def diff(old, new):
    return {k: (old.get(k, MISSING), new.get(k, MISSING)) for k in old.keys() | new.keys()
            if old.get(k, MISSING) != new.get(k, MISSING)}


def patch(table, d, undo=False):
    for k, (old, new) in d.items():
        val = old if undo else new
        if val is MISSING:
            table.pop(k, None)
        else:
            table[k] = val


def failures(adj, S):
    """Every single link and every single router other than S, except a failure that leaves S alone.
    Failures that disconnect the network are included: S then keeps the routers it still reaches."""
    n = len(adj)
    for a in range(n):
        for b in sorted(adj[a]):
            if a < b and not (len(adj[S]) == 1 and S in (a, b)):
                yield ("link", a, b)
    for v in range(n):
        if v != S and not (len(adj[S]) == 1 and v in adj[S]):
            yield ("node", v)


def reference_on_component(adj, S):
    """Output of the reference code (both functions) on the part of the network that S still reaches."""
    comp, stack = {S}, [S]
    while stack:
        for z in adj[stack.pop()]:
            if z not in comp:
                comp.add(z); stack.append(z)
    comp = sorted(comp)
    idx = {v: i for i, v in enumerate(comp)}
    sub = [{idx[z]: w for z, w in adj[v].items()} for v in comp]
    out = L.slack_pipeline(sub, idx[S])[0]
    assert out == L.rfc_reference(sub, idx[S])[0]
    f = {}
    for kind in ("lfa", "np_lfa", "remote_np"):
        for (E, D), val in out[kind].items():
            f[kind, comp[E], comp[D]] = (val[0], comp[val[1]]) if val is not None else "none"
    for kind in ("pq_link", "pq_node"):
        for E, members in out[kind].items():
            for Y in members:
                f[kind, comp[E], comp[Y]] = True
    return f, len(comp)


def fail(adj, f):
    """Apply failure f to adj; returns (change records for the update, records that undo it)."""
    if f[0] == "link":
        _, a, b = f
        w = adj[a][b]
        return [I.set_link(adj, a, b, None)], [(a, b, w)]
    v = f[1]
    removed = list(adj[v].items())
    return [I.set_link(adj, v, z, None) for z, _ in removed], [(v, z, w) for z, w in removed]


def build_tables(adj, S, check=None):
    """First run.  Returns (inc, base_out, base_state, tables, cost) with tables[f] = (d_out, d_state)."""
    st = [{"scans": 0} for _ in range(3)]
    inc = I.OursInc(adj, S, st[0], st[1], st[2])
    cost = {"build": sum(s["scans"] for s in st), "tables": 0, "per_failure": {}}
    base_out, base_state = flat_out(inc.out), flat_state(inc)
    tables = {}
    for f in list(failures(adj, S)):
        for s in st:
            s["scans"] = 0
        edges, back = fail(adj, f)
        inc.update(edges)
        scans = sum(s["scans"] for s in st)
        cost["tables"] += scans
        cost["per_failure"][f] = scans
        tables[f] = (diff(base_out, flat_out(inc.out)), diff(base_state, flat_state(inc)))
        if check:
            check(adj, S, f, inc, base_out, base_state, tables[f])
        inc.update([I.set_link(adj, a, b, w) for a, b, w in back])      # roll back (a journal would do)
        assert flat_out(inc.out) == base_out and flat_state(inc) == base_state
    return inc, base_out, base_state, tables, cost


def _check(adj, S, f, inc, base_out, base_state, table, cnt):
    d_out, d_state = table
    fresh = I.OursInc(adj, S, {"scans": 0})                    # the failed network, from scratch
    out, state = dict(base_out), dict(base_state)
    patch(out, d_out); patch(state, d_state)
    assert out == flat_out(fresh.out), ("patched output differs from recomputation", S, f)
    assert state == flat_state(fresh), ("patched state differs from recomputation", S, f)
    ref, reached = reference_on_component(adj, S)
    assert out == ref, ("reference code", S, f)
    cnt["disconnecting"] += reached < len(adj) - (f[0] == "node")
    patch(out, d_out, undo=True); patch(state, d_state, undo=True)
    assert out == base_out and state == base_state
    cnt["failures"] += 1; cnt[f[0]] += 1
    cnt["empty_patches"] += not d_out
    cnt["entries"] += len(d_out)


def selftest(trials=200, seed=5):
    rng = random.Random(seed)
    cnt = dict(graphs=0, routers=0, failures=0, link=0, node=0, disconnecting=0, empty_patches=0, entries=0)
    for _ in range(trials):
        n = rng.randint(4, 12)
        adj = L.random_graph(n, rng.randint(0, min(n, (n - 1) * (n - 2) // 2)), rng.choice([1, 2, 3, 9]), rng)
        cnt["graphs"] += 1
        for S in rng.sample(range(n), min(3, n)):
            build_tables(adj, S, check=lambda *a: _check(*a, cnt))
            cnt["routers"] += 1
    print("single-failure tables equal recomputation  OK ", cnt)


# ------------------------------------------------------------------------------------------ benchmark
ROUTERS = 6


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
    res = dict(key=key, mode=mode, n=n, links=arcs // 2, routers=[])
    for S in sorted(rng.sample(range(n), min(ROUTERS, n))):
        inc, base_out, base_state, tables, cost = build_tables(adj, S)
        alt = lambda d: sum(1 for k in d if k[0] in ("lfa", "np_lfa", "remote_np"))
        per = [(f[0], len(d_out), alt(d_out), len(d_state), cost["per_failure"][f] / arcs)
               for f, (d_out, d_state) in tables.items()]
        res["routers"].append(dict(
            build=cost["build"] / arcs, tables=cost["tables"] / arcs, failures=len(tables),
            possible=arcs // 2 + n - 1, out=len(base_out), alt=alt(base_out), state=len(base_state), per=per))
    return res


def bench(procs, budget):
    from multiprocessing import Pool
    import topohub
    here = os.path.dirname(os.path.abspath(__file__))
    raw = os.path.join(here, "..", "results", "whatif_raw.jsonl")
    done = set()
    if os.path.exists(raw):
        for line in open(raw):
            r = json.loads(line)
            done.add((r["key"], r["mode"]))
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    todo = [(k, m) for m in ("geo", "hop") for k in keys if (k, m) not in done]
    t0 = time.time()
    with Pool(procs) as pool, open(raw, "a") as f:
        for job, r in zip(todo, pool.imap(one_topology, todo, chunksize=1)):
            f.write(json.dumps(r if r is not None else dict(key=job[0], mode=job[1], routers=[])) + "\n")
            f.flush()
            if time.time() - t0 > budget:
                pool.terminate()
                print("time budget reached; run again to continue"); break
    summarise(raw, os.path.join(here, "..", "results", "whatif_summary.txt"))


def summarise(raw, path):
    lines = []
    for mode in ("geo", "hop"):
        R = [json.loads(l) for l in open(raw)]
        R = [r for r in R if r.get("mode") == mode and r["routers"]]
        ro = [x for r in R for x in r["routers"]]
        if not ro:
            continue
        per = [p for x in ro for p in x["per"]]
        mean = statistics.mean
        q = lambda v, f: sorted(v)[min(len(v) - 1, int(f * len(v)))]
        tab_out = [sum(p[1] for p in x["per"]) / max(1, x["out"]) for x in ro]
        tab_alt = [sum(p[2] for p in x["per"]) / max(1, x["alt"]) for x in ro]
        tab_state = [sum(p[3] for p in x["per"]) / max(1, x["state"]) for x in ro]
        lines.append(
            f"[{mode}] topologies {len(R)} routers {len(ro)} | failures tabulated {sum(x['failures'] for x in ro)} "
            f"(every link and every other router) | first run, SPF units per router: "
            f"state {mean(x['build'] for x in ro):.2f}, tables {mean(x['tables'] for x in ro):.1f} "
            f"(median {statistics.median(x['tables'] for x in ro):.1f}, max {max(x['tables'] for x in ro):.0f}); "
            f"ratio tables/state mean {mean(x['tables'] / x['build'] for x in ro):.1f}")
        lines.append(
            f"[{mode}] table size / base size, mean over routers: output entries {mean(tab_out):.2f} "
            f"(alternates only {mean(tab_alt):.2f}), state labels {mean(tab_state):.2f}; max {max(tab_out):.1f} / {max(tab_state):.1f}")
        for kind in ("link", "node"):
            pk = [p for p in per if p[0] == kind]
            if not pk:
                continue
            o, a, s, c = [p[1] for p in pk], [p[2] for p in pk], [p[3] for p in pk], [p[4] for p in pk]
            lines.append(
                f"[{mode}] {kind} failures {len(pk)} | output entries to patch: mean {mean(o):.1f} median {q(o, .5)} "
                f"p90 {q(o, .9)} max {max(o)}; alternates only: mean {mean(a):.1f} median {q(a, .5)}; "
                f"no change at all in {100 * sum(1 for x in o if x == 0) / len(o):.1f}% | state labels to patch: "
                f"mean {mean(s):.1f} median {q(s, .5)} | same event by the incremental routine: mean {mean(c):.2f} SPF units")
        o, al, st = [p[1] for p in per], [p[2] for p in per], [p[3] for p in per]
        rec = [x["build"] * 2 * r["links"] for r in R for x in r["routers"] for p in x["per"]]
        upd = [p[4] * 2 * r["links"] for r in R for x in r["routers"] for p in x["per"]]
        lines.append(
            f"[{mode}] all failures {len(per)} | entries to patch: mean {mean(o):.1f} median {q(o, .5)} "
            f"p90 {q(o, .9)} p99 {q(o, .99)} max {max(o)}; alternates only: mean {mean(al):.1f}; "
            f"no change at all in {100 * sum(1 for x in o if x == 0) / len(o):.1f}% | state labels to patch: "
            f"mean {mean(st):.1f} | arc scans per failure: recomputation {mean(rec):.1f}, update routine "
            f"{mean(upd):.1f}")
        base_out = mean(x["out"] for x in ro); base_alt = mean(x["alt"] for x in ro)
        lines.append(f"[{mode}] base output per router: {base_out:.0f} entries ({base_alt:.0f} alternates), "
                     f"state {mean(x['state'] for x in ro):.0f} labels")
    open(path, "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "bench":
        bench(int(sys.argv[2]) if len(sys.argv) > 2 else 2, float(sys.argv[3]) if len(sys.argv) > 3 else 1e9)
    else:
        selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 200)

"""Incremental maintenance on the real topologies: one link down / up, one node down / up.

For sampled routers S and sampled events the script records arc scans of
  scratch_rfc   RFC 5286/7490/8102 recomputed from scratch (lfa_reference.rfc_reference)
  scratch_ours  this paper recomputed from scratch (lfa_reference.slack_pipeline)
  inc_rfc_local  dynamic update of the SPF trees of S and of its neighbours (RFC 5286/7490 state)
  inc_rfc_remote dynamic update / construction of the SPF trees of the PQ nodes (RFC 8102 state)
  inc_ours       dynamic update of S's tree, the slack rows and the per-class searches (tree/rows/classes)
All are reported in SPF units (scans / number of arcs).  Link-down outputs are compared with the
reference code; every seventh event the whole incremental state is compared with a rebuild.

Usage: python3 -I code/bench_incremental.py [processes] [time budget in seconds]
       Writes results/incremental_events.jsonl (raw, resumable), incremental_real.csv and
       incremental_summary.txt; rerun until it reports that all combinations are done.
"""
import os, random, statistics, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L
import incremental as I

ROUTERS, LINKS, NODES = 6, 12, 6
COLS = ["scratch_rfc", "scratch_ours", "inc_rfc_local", "inc_rfc_remote", "inc_ours_tree", "inc_ours_rows",
        "inc_ours_classes", "changed_h"]


def compact(adj, dead):
    keep = [v for v in range(len(adj)) if v != dead]
    idx = {v: i for i, v in enumerate(keep)}
    return [{idx[z]: w for z, w in adj[v].items() if z != dead} for v in keep], idx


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
    rows = []                                      # (event kind, values in SPF units ...)
    size = [0, 0]
    build = [0, 0, 0]
    checked = 0
    for S in sorted(rng.sample(range(n), min(ROUTERS, n))):
        st = [{"scans": 0} for _ in range(5)]      # ours tree, rows, classes; rfc local, remote
        inc = I.OursInc(adj, S, st[0], st[1], st[2])
        rfc = I.RfcInc(adj, S, st[3], st[4], inc.pq_needed())
        base_out, sb = L.slack_pipeline(adj, S)
        _, sa = L.rfc_reference(adj, S)
        assert inc.out == base_out
        build[0] += sum(s["scans"] for s in st[:3]) / arcs; build[1] += (st[3]["scans"] + st[4]["scans"]) / arcs
        build[2] += 1
        size[0] += inc.size(); size[1] += rfc.size()
        base = (sa["scans"], sb["scans"])

        def step(kind, edges, scratch):
            nonlocal checked
            for s in st:
                s["scans"] = 0
            before = list(inc.h)
            inc.update(edges)
            rfc.update(edges, inc.pq_needed())
            vals = [scratch[0], scratch[1], st[3]["scans"], st[4]["scans"], st[0]["scans"], st[1]["scans"],
                    st[2]["scans"]]
            rows.append([kind] + [x / arcs for x in vals] + [sum(a != b for a, b in zip(before, inc.h)) / n])
            checked += 1
            if checked % 7 == 0:
                I.fresh_equal(inc, rfc, adj, S)

        for a, b in rng.sample(links, min(LINKS, len(links))):
            w = adj[a][b]
            rec = I.set_link(adj, a, b, None)
            if not I.connected_without(adj):
                I.set_link(adj, a, b, w)
                continue
            out, s2 = L.slack_pipeline(adj, S)
            _, s1 = L.rfc_reference(adj, S)
            step("link_down", [rec], (s1["scans"], s2["scans"]))
            assert inc.out == out
            step("link_up", [I.set_link(adj, a, b, w)], base)
            assert inc.out == base_out
        for v in rng.sample([v for v in range(n) if v != S], min(NODES, n - 1)):
            if not I.connected_without(adj, {v}) or (len(adj[S]) == 1 and v in adj[S]):
                continue
            removed = list(adj[v].items())
            sub, idx = compact(adj, v)
            edges = [I.set_link(adj, v, z, None) for z, _ in removed]
            _, s1 = L.rfc_reference(sub, idx[S])
            _, s2 = L.slack_pipeline(sub, idx[S])
            step("node_down", edges, (s1["scans"], s2["scans"]))
            step("node_up", [I.set_link(adj, v, z, w) for z, w in removed], base)
            assert inc.out == base_out
    return key, mode, n, arcs // 2, rows, size, build


if __name__ == "__main__":
    import json, topohub
    here = os.path.dirname(os.path.abspath(__file__))
    raw = os.path.join(here, "..", "results", "incremental_events.jsonl")
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    jobs = [(k, mode) for k in keys for mode in ("geo", "hop")]
    done = set()
    if os.path.exists(raw):
        done = {tuple(json.loads(l)[:2]) for l in open(raw)}
    todo = [j for j in jobs if j not in done]
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 1e9          # seconds; rerun to resume
    import time
    t0 = time.time()
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool, open(raw, "a") as f:
        for job, r in zip(todo, pool.imap(one_topology, todo, chunksize=1)):
            f.write(json.dumps(list(job) + (list(r[2:]) if r else [None])) + "\n"); f.flush()
            if time.time() - t0 > budget:
                pool.terminate()
                break
    lines_raw = [json.loads(l) for l in open(raw)]
    print(f"{len(lines_raw)} of {len(jobs)} topology/weight combinations done", file=sys.stderr)
    if len(lines_raw) < len(jobs):
        sys.exit(0)
    res = [tuple(l) for l in lines_raw if l[2] is not None]
    csv = open(os.path.join(here, "..", "results", "incremental_real.csv"), "w")
    print("topology,weights,n,m,event,events," + ",".join(COLS) + ",state_ours,state_rfc", file=csv)
    allrows = {}
    for key, mode, n, m, rows, size, build in res:
        for kind in ("link_down", "link_up", "node_down", "node_up"):
            sel = [r[1:] for r in rows if r[0] == kind]
            if sel:
                means = [sum(c) / len(sel) for c in zip(*sel)]
                print(",".join([key, mode, str(n), str(m), kind, str(len(sel))] + [f"{x:.4f}" for x in means]
                               + [str(size[0]), str(size[1])]), file=csv)
            allrows.setdefault((mode, kind), []).extend(sel)
    lines = []
    for mode in ("geo", "hop"):
        sel = [r for r in res if r[1] == mode]
        lines.append(f"[{mode}] topologies {len(sel)}; initial build per router (SPF units): ours "
                     f"{sum(r[6][0] for r in sel) / sum(r[6][2] for r in sel):.2f}, RFC trees "
                     f"{sum(r[6][1] for r in sel) / sum(r[6][2] for r in sel):.2f}; stored labels: ours "
                     f"{sum(r[5][0] for r in sel)}, RFC trees {sum(r[5][1] for r in sel)}")
        for kind in ("link_down", "link_up", "node_down", "node_up"):
            ev = allrows.get((mode, kind), [])
            c = list(zip(*ev))
            ours = [a + b + d for a, b, d in zip(c[4], c[5], c[6])]
            rfcinc = [a + b for a, b in zip(c[2], c[3])]
            q = lambda xs, p: sorted(xs)[min(len(xs) - 1, int(p * len(xs)))]
            lines.append(
                f"[{mode}] {kind:9s} events {len(ev):6d} | scratch RFC {statistics.mean(c[0]):6.2f} ours "
                f"{statistics.mean(c[1]):5.2f} | incremental RFC trees {statistics.mean(rfcinc):6.3f} "
                f"(local {statistics.mean(c[2]):.3f} remote {statistics.mean(c[3]):.3f}) | incremental ours "
                f"{statistics.mean(ours):6.3f} (tree {statistics.mean(c[4]):.3f} rows {statistics.mean(c[5]):.3f} "
                f"classes {statistics.mean(c[6]):.3f}) | ours median {q(ours, .5):.3f} p90 {q(ours, .9):.3f} "
                f"max {max(ours):.2f} | RFC-inc median {q(rfcinc, .5):.3f} p90 {q(rfcinc, .9):.3f} "
                f"max {max(rfcinc):.2f} | events with no change in h: {sum(x == 0 for x in c[7]) / len(ev):.1%}")
    txt = "\n".join(lines)
    print(txt, file=sys.stderr)
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "incremental_summary.txt"),
         "w").write(txt + "\n")

"""TI-LFA (RFC 9855) on the real topologies: cost of code/tilfa.py and length of the segment lists.

Per router: arc scans of tilfa() in SPF units, the number of SPF runs that a direct evaluation of the
RFC 9855 definitions needs (cost model, not a measured implementation):
    1 (S) + k (neighbours, for P-spaces) + one post-convergence SPF per protected link and per
    protected node + one SPF per destination (its Q-space),
and the histogram of segment-list lengths.  On topologies with at most 40 routers every repair path
is also checked against the brute-force oracle of tilfa.py.

Usage: python3 -I code/bench_tilfa.py [processes]   -> results/tilfa_real.csv, results/tilfa_summary.txt
       python3 -I code/bench_tilfa.py srlg [processes]   -> results/tilfa_srlg_summary.txt
The second form protects shared-risk groups.  The topologies carry no such data, so the links of every
router are paired in the order of the neighbours' numbers and each pair fails together.
"""
import os, random, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tilfa as TL


def one(arg):
    key, mode = arg
    from bench_pipeline import load
    try:
        adj = load(key, mode)
    except Exception:
        return None
    n, arcs = len(adj), sum(map(len, adj))
    if not 5 <= n <= 200:
        return None
    routers = list(range(n))                                   # every router, as bench_pipeline.py real
    r = dict(scans=0, walk=0, direct=0, routers=len(routers), checked=0,
             link=[0] * 5, node=[0] * 5, link_none=0, node_none=0)
    for S in routers:
        out, st = TL.tilfa(adj, S)
        r["scans"] += st["scans"] / arcs
        r["walk"] += st["walk"] / n
        prot = [E for E in adj[S] if any(e == E for (e, _) in out["link"])]
        r["direct"] += 1 + len(adj[S]) + 2 * len(prot) + (n - 1)
        for m in ("link", "node"):
            for v in out[m].values():
                if v is None:
                    r[m + "_none"] += 1
                else:
                    r[m][min(v["segments"], 4)] += 1
        if n <= 40:
            TL.oracle_check(adj, S, out)
            r["checked"] += 1
    return [key, mode, n, arcs // 2, r]


def one_srlg(arg):
    key, mode = arg
    from bench_pipeline import load
    try:
        adj = load(key, mode)
    except Exception:
        return None
    n, arcs = len(adj), sum(map(len, adj))
    if not 5 <= n <= 200:
        return None
    routers = list(range(n))                                   # every router, as bench_pipeline.py real
    r = dict(routers=0, groups=0, extra=0.0, seg=[0] * 5, none=0, checked=0, paths_checked=0, inside_not_q=0,
             affected=0.0)
    for S in routers:
        nb = sorted(adj[S])
        groups = [frozenset(nb[i:i + 2]) for i in range(0, len(nb) - 1, 2)]
        if not groups:
            continue
        out, st = TL.tilfa(adj, S, check_rule=False, groups=groups)
        base = TL.tilfa(adj, S, check_rule=False)[1]
        r["routers"] += 1; r["groups"] += len(groups)
        r["extra"] += (st["scans"] - base["scans"]) / arcs
        for v in out["srlg"].values():
            if v is None:
                r["none"] += 1
            else:
                r["seg"][min(v["segments"], 4)] += 1
        if n <= 40:
            c = TL.oracle_check(adj, S, out, groups)
            r["checked"] += 1; r["paths_checked"] += c["srlg"]; r["inside_not_q"] += c["srlg_inside_not_q"]
    return [key, mode, n, arcs // 2, r]


def srlg_main(procs):
    import topohub
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    jobs = [(k, mode) for k in keys for mode in ("geo", "hop")]
    with Pool(procs) as pool:
        res = [x for x in pool.imap(one_srlg, jobs, chunksize=2) if x]
    lines = []
    for mode in ("geo", "hop"):
        sel = [x[4] for x in res if x[1] == mode]
        k = sum(r["routers"] for r in sel)
        seg = [sum(r["seg"][i] for r in sel) for i in range(5)]
        pct = " ".join(f"{100 * x / sum(seg):.2f}%" for x in seg)
        lines.append(
            f"[{mode}] topologies {len(sel)} routers {k} groups {sum(r['groups'] for r in sel)} (pairs of links) | "
            f"searches for all groups of a router: {sum(r['extra'] for r in sel) / k:.3f} SPF units; evaluated as "
            f"defined: one SPF per group, {sum(r['groups'] for r in sel) / k:.2f} per router | {sum(seg)} repair "
            f"paths, segments 0/1/2/3/4+: {pct}; no path after failure: {sum(r['none'] for r in sel)} | oracle: "
            f"{sum(r['paths_checked'] for r in sel)} paths of {sum(r['checked'] for r in sel)} routers equal the RFC 9855 "
            f"definitions; a router of the affected set on the path outside the Q-space in "
            f"{sum(r['inside_not_q'] for r in sel)} of them")
    txt = "\n".join(lines)
    print(txt)
    open(os.path.join(here, "..", "results", "tilfa_srlg_summary.txt"), "w").write(txt + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "srlg":
        srlg_main(int(sys.argv[2]) if len(sys.argv) > 2 else 2)
        raise SystemExit
    import topohub
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    jobs = [(k, mode) for k in keys for mode in ("geo", "hop")]
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as pool:
        res = [x for x in pool.imap(one, jobs, chunksize=2) if x]
    with open(os.path.join(here, "..", "results", "tilfa_real.csv"), "w") as f:
        print("topology,weights,n,m,routers,ours_spf_units,path_steps_per_n,direct_spf_runs,"
              "link_0,link_1,link_2,link_3,link_4plus,link_unprotectable,"
              "node_0,node_1,node_2,node_3,node_4plus,node_unprotectable,oracle_checked_routers", file=f)
        for key, mode, n, m, r in res:
            k = r["routers"]
            print(",".join(map(str, [key, mode, n, m, k, f"{r['scans'] / k:.3f}", f"{r['walk'] / k:.3f}",
                                     f"{r['direct'] / k:.1f}"] + r["link"] + [r["link_none"]] + r["node"]
                               + [r["node_none"], r["checked"]])), file=f)
    lines = []
    for mode in ("geo", "hop"):
        sel = [x[4] for x in res if x[1] == mode]
        k = sum(r["routers"] for r in sel)
        link = [sum(r["link"][i] for r in sel) for i in range(5)]
        node = [sum(r["node"][i] for r in sel) for i in range(5)]
        pct = lambda xs: " ".join(f"{100 * x / sum(xs):.2f}%" for x in xs)
        lines.append(f"[{mode}] topologies {len(sel)} routers {k} | ours {sum(r['scans'] for r in sel) / k:.2f} SPF units "
                     f"(+ {sum(r['walk'] for r in sel) / k:.2f} n path steps) | direct evaluation "
                     f"{sum(r['direct'] for r in sel) / k:.1f} SPF runs | oracle-checked routers "
                     f"{sum(r['checked'] for r in sel)}")
        lines.append(f"[{mode}] link protection: {sum(link)} repair paths, segments 0/1/2/3/4+: {pct(link)}; "
                     f"no path after failure: {sum(r['link_none'] for r in sel)}")
        lines.append(f"[{mode}] node protection: {sum(node)} repair paths, segments 0/1/2/3/4+: {pct(node)}; "
                     f"no path after failure: {sum(r['node_none'] for r in sel)}")
    txt = "\n".join(lines)
    print(txt)
    open(os.path.join(here, "..", "results", "tilfa_summary.txt"), "w").write(txt + "\n")

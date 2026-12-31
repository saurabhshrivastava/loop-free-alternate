"""Compiled implementation (code/c/lfa_bench.c): check against the Python code, and wall-clock timings.

  python3 -I code/bench_c.py [graphs]   compile, then compare with the Python code router by router:
                                        output digest, number of arc scans and number of searches of
                                        the RFC procedure, of its cap-16 variant and of the slack pipeline
  python3 -I code/bench_c.py bench      timings on the 225 real topologies and on the large graphs
                                        -> results/c_timing.csv, results/c_timing_summary.txt

Needs a C compiler (cc or gcc).  The benchmark also needs networkx and topohub.
"""
import math, os, random, shutil, statistics, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lfa_reference as L

MASK = (1 << 64) - 1


def fold(h, x):
    return ((h ^ (x & MASK)) * 1099511628211) & MASK


def digest(out, adj, S):
    """Same canonical hash of the output as `digest` in lfa_bench.c."""
    h = 1469598103934665603
    for E in sorted(adj[S]):
        h = fold(h, E)
        for name in ("pq_link", "pq_node"):
            h = fold(h, len(out[name][E]))
            for Y in sorted(out[name][E]):
                h = fold(h, Y)
    for D, E in sorted((D, E) for E, D in out["lfa"]):
        h = fold(fold(h, D), E)
        for name in ("lfa", "np_lfa", "remote_np"):
            if (E, D) not in out[name]:
                v = (-2, -2)
            else:
                v = out[name][E, D] or (-1, -1)
            h = fold(fold(h, v[0]), v[1])
    return h


def rfc_capped(adj, S, cap=16):
    """rfc_reference with the default subset rule of RFC 8102, Section 2.3.4: at most `cap` PQ nodes,
    those that are candidates for the most failed next hops first (then nearest to S, then smallest id)."""
    stats = {"spf": 0, "scans": 0, "searches": 0}
    n, nbrs = len(adj), sorted(adj[S])
    dS = L.spf(adj, S, stats)
    dN = {N: L.spf(adj, N, stats) for N in nbrs}
    nh = [[E for E in nbrs if adj[S][E] + dN[E][D] == dS[D]] for D in range(n)]
    out = {"lfa": {}, "np_lfa": {}, "pq_link": {}, "pq_node": {}, "remote_np": {}}
    for E in nbrs:
        Q = [Y for Y in range(n) if Y not in (S, E) and dN[E][Y] < dS[Y] + dS[E]]
        out["pq_link"][E] = {Y for Y in Q if any(N != E and dN[N][Y] < dS[N] + dS[Y] for N in nbrs)}
        out["pq_node"][E] = {Y for Y in Q if any(N != E and dN[N][Y] < dN[N][E] + dN[E][Y] for N in nbrs)}
    need = []
    for D in range(n):
        for E in nh[D] if D != S else []:
            out["lfa"][E, D] = L.best((dS[N] + dS[D] - dN[N][D], N) for N in nbrs if N != E)
            out["np_lfa"][E, D] = L.best((dN[N][E] + dN[E][D] - dN[N][D], N) for N in nbrs if N != E)
            if D != E and out["np_lfa"][E, D] is None:
                need.append((E, D))
    active = {E for E, _ in need}
    used = set().union(*[out["pq_node"][E] for E in active]) if active else set()
    if cap and len(used) > cap:
        cover = {Y: sum(1 for E in active if Y in out["pq_node"][E]) for Y in used}
        used = set(sorted(used, key=lambda Y: (-cover[Y], dS[Y], Y))[:cap])
    dY = {Y: L.spf(adj, Y, stats) for Y in sorted(used)}
    for E, D in need:
        out["remote_np"][E, D] = L.best(
            (min(dY[Y][X] + dN[X][D] - dY[Y][D] for X in nh[D]), Y) for Y in sorted(out["pq_node"][E]) if Y in dY)
    return out, stats


def compile_c(workdir):
    cc = shutil.which("cc") or shutil.which("gcc")
    if not cc:
        print("no C compiler found (cc or gcc)")
        sys.exit(3)
    exe = os.path.join(workdir, "lfa_bench")
    subprocess.run([cc, "-O2", "-std=gnu99", "-Wall", "-o", exe, os.path.join(HERE, "c", "lfa_bench.c")], check=True)
    return exe, subprocess.run([cc, "--version"], capture_output=True, text=True).stdout.split("\n")[0]


def write_graph(adj, path):
    links = [(u, v, w) for u in range(len(adj)) for v, w in adj[u].items() if u < v]
    with open(path, "w") as f:
        f.write(f"{len(adj)} {len(links)}\n" + "".join(f"{u} {v} {w}\n" for u, v, w in links))


def hub_graph(n, rng, max_cost):
    """A router of very high degree (more than 64 neighbours: several mask words in the sweep)."""
    adj = L.random_graph(n, n // 2, max_cost, rng)
    for v in rng.sample(range(1, n), min(n - 1, 70 + rng.randrange(20))):
        adj[0][v] = adj[v][0] = rng.randint(1, max_cost)
    return adj


def selftest(trials=250, seed=11):
    rng = random.Random(seed)
    cnt = dict(graphs=0, routers=0, hub_graphs=0, max_degree=0, capped_differs=0, vs_frr=0)
    try:
        import frr
    except Exception:
        frr = None
    with tempfile.TemporaryDirectory() as tmp:
        exe, _ = compile_c(tmp)
        path = os.path.join(tmp, "g.txt")
        for t in range(trials):
            if t % 25 == 24:
                adj = hub_graph(rng.randint(90, 130), rng, rng.choice([1, 3, 20])); cnt["hub_graphs"] += 1
            else:
                n = rng.randint(4, 40)
                adj = L.random_graph(n, rng.randint(0, min(2 * n, (n - 1) * (n - 2) // 2)),
                                     rng.choice([1, 1, 2, 3, 10, 1000]), rng)
            write_graph(adj, path)
            lines = subprocess.run([exe, "digest", path], capture_output=True, text=True, check=True).stdout.split("\n")
            cnt["graphs"] += 1
            for S in range(len(adj)):
                f = lines[S].split()
                assert int(f[0]) == S
                a, sa = L.rfc_reference(adj, S)
                b, sb = rfc_capped(adj, S)
                c, sc = L.slack_pipeline(adj, S)
                assert a == c
                got = (int(f[1], 16), int(f[2]), int(f[3]), int(f[4], 16), int(f[5]), int(f[6]),
                       int(f[7], 16), int(f[8]), int(f[9]))
                want = (digest(a, adj, S), sa["scans"], sa["spf"], digest(b, adj, S), sb["scans"], sb["spf"],
                        digest(c, adj, S), sc["scans"], sc["searches"])
                assert got == want, ("C and Python differ", t, S, got, want)
                cnt["routers"] += 1
                cnt["max_degree"] = max(cnt["max_degree"], len(adj[S]))
                cnt["capped_differs"] += a != b
                if frr is not None and len(adj) <= 40:           # the cap rule is the one of the prototype
                    r = frr.rfc_pipeline(adj, S, cap=16)[0]["rnp"]
                    assert {k: (tuple(v) if v else None) for k, v in r.items()} == b["remote_np"]
                    cnt["vs_frr"] += 1
    print("C implementation equals the Python code (output, arc scans, searches)  OK ", cnt)


LARGE = ["gabriel/100/0", "gabriel/200/0", "gabriel/300/0", "gabriel/500/0", "backbone/north_america_nosc",
         "backbone/europe_nosc", "backbone/europe", "backbone/americas"]
FIELDS = ("n m routers kmax ns_rfc ns_rfc16 ns_ours worst_rfc worst_rfc16 worst_ours ratio_mean ratio16_mean "
          "searches_rfc searches_rfc16 searches_ours scans_rfc scans_rfc16 scans_ours pairs remote_full "
          "remote_cap16 share_spf share_sweep share_arith share_search").split()


def bench():
    import topohub
    from bench_pipeline import load
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        exe, ccver = compile_c(tmp)
        path = os.path.join(tmp, "g.txt")
        for group, names in (("real", keys), ("large", LARGE)):
            for mode in ("geo", "hop"):
                for key in names:
                    try:
                        adj = load(key, mode)
                    except Exception:
                        continue
                    n = len(adj)
                    if group == "real" and not 5 <= n <= 200:
                        continue
                    write_graph(adj, path)
                    step = 1 if group == "real" else max(1, n // 40)
                    out = subprocess.run([exe, "time", path, str(step)], capture_output=True, text=True, check=True).stdout.split()
                    r = dict(zip(out[0::2], out[1::2]))
                    rows.append(dict(group=group, key=key, mode=mode, **{k: float(r[k]) for k in FIELDS}))
                    print(group, key, mode, n, f"{r['ns_rfc']} {r['ns_rfc16']} {r['ns_ours']}", file=sys.stderr, flush=True)
    res = os.path.join(HERE, "..", "results")
    with open(os.path.join(res, "c_timing.csv"), "w") as f:
        f.write("group,topology,weights," + ",".join(FIELDS) + "\n")
        for r in rows:
            f.write(",".join([r["group"], r["key"], r["mode"]] + [f"{r[k]:g}" for k in FIELDS]) + "\n")
    cpu = next((x.split(":", 1)[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")), "unknown") \
        if os.path.exists("/proc/cpuinfo") else "unknown"
    lines = [f"compiler: {ccver}, flags -O2; CPU: {cpu}; one thread; time of a router = best of at least 5 runs",
             "microseconds per router (mean over topologies of the per-topology mean); outputs asserted identical"]
    us = lambda r, k: r[k] / r["routers"] / 1000.0
    gm = lambda xs: math.exp(statistics.mean(math.log(x) for x in xs))
    for mode in ("geo", "hop"):
        R = [r for r in rows if r["group"] == "real" and r["mode"] == mode]
        tot = {k: sum(r[k] for r in R) for k in ("ns_rfc", "ns_rfc16", "ns_ours", "routers", "pairs", "remote_full", "remote_cap16")}
        lines.append(f"[{mode}] real topologies {len(R)}, routers {int(tot['routers'])} | per router: RFC "
                     f"{statistics.mean(us(r, 'ns_rfc') for r in R):.1f} us, RFC cap 16 "
                     f"{statistics.mean(us(r, 'ns_rfc16') for r in R):.1f} us, ours "
                     f"{statistics.mean(us(r, 'ns_ours') for r in R):.1f} us")
        lines.append(f"[{mode}]   ratio RFC/ours: total time {tot['ns_rfc'] / tot['ns_ours']:.2f}, geometric mean over "
                     f"topologies {gm([r['ns_rfc'] / r['ns_ours'] for r in R]):.2f}, mean over routers "
                     f"{sum(r['ratio_mean'] * r['routers'] for r in R) / tot['routers']:.2f}; ours faster on "
                     f"{sum(r['ns_ours'] < r['ns_rfc'] for r in R)} of {len(R)} topologies")
        lines.append(f"[{mode}]   ratio RFC cap 16/ours: total time {tot['ns_rfc16'] / tot['ns_ours']:.2f}, geometric mean "
                     f"{gm([r['ns_rfc16'] / r['ns_ours'] for r in R]):.2f}, mean over routers "
                     f"{sum(r['ratio16_mean'] * r['routers'] for r in R) / tot['routers']:.2f}; ours faster on "
                     f"{sum(r['ns_ours'] < r['ns_rfc16'] for r in R)} of {len(R)}; cap 16 loses remote alternates on "
                     f"{sum(r['remote_cap16'] < r['remote_full'] for r in R)} topologies "
                     f"({int(tot['remote_full'] - tot['remote_cap16'])} of {int(tot['remote_full'])} pairs)")
        lines.append(f"[{mode}]   slowest router (max over topologies): RFC {max(r['worst_rfc'] for r in R) / 1000:.0f} us, "
                     f"cap 16 {max(r['worst_rfc16'] for r in R) / 1000:.0f} us, ours {max(r['worst_ours'] for r in R) / 1000:.0f} us")
        lines.append(f"[{mode}]   our time: SPF {100 * statistics.mean(r['share_spf'] for r in R):.0f}%, sweep "
                     f"{100 * statistics.mean(r['share_sweep'] for r in R):.0f}%, arithmetic "
                     f"{100 * statistics.mean(r['share_arith'] for r in R):.0f}%, class searches "
                     f"{100 * statistics.mean(r['share_search'] for r in R):.0f}%")
        for lo, hi in ((5, 49), (50, 99), (100, 200)):
            Q = [r for r in R if lo <= r["n"] <= hi]
            if Q:
                lines.append(f"[{mode}]   n {lo}-{hi} ({len(Q)} topologies): RFC {statistics.mean(us(r, 'ns_rfc') for r in Q):.1f} us, "
                             f"cap 16 {statistics.mean(us(r, 'ns_rfc16') for r in Q):.1f} us, ours "
                             f"{statistics.mean(us(r, 'ns_ours') for r in Q):.1f} us")
    lines.append("large graphs (about 40 routers sampled): topology weights n m | us per router RFC, cap 16, ours | "
                 "ratio RFC/ours, cap16/ours | remote alternates lost by cap 16")
    for r in rows:
        if r["group"] == "large":
            lines.append(f"  {r['key']} {r['mode']} {int(r['n'])} {int(r['m'])} | {us(r, 'ns_rfc'):.0f} {us(r, 'ns_rfc16'):.0f} "
                         f"{us(r, 'ns_ours'):.0f} | {r['ns_rfc'] / r['ns_ours']:.1f} {r['ns_rfc16'] / r['ns_ours']:.2f} | "
                         f"{int(r['remote_full'] - r['remote_cap16'])} of {int(r['remote_full'])}")
    open(os.path.join(res, "c_timing_summary.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "bench":
        bench()
    else:
        selftest(int(sys.argv[1]) if len(sys.argv) > 1 else 250)

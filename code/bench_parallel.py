"""Multi-core MODEL (not a measurement): time on P cores for each procedure, in SPF units,
taking arc scans as time, one search as an indivisible sequential job, ideal scheduling, and
ignoring set arithmetic.  Dependencies between stages are respected:
  RFC exhaustive / cap-16 : {SPF at S, k neighbour SPFs} -> {p PQ-node SPFs}
  path-walk (US 9,225,629): {SPF at S, k neighbour SPFs} -> per failure class a CHAIN of reverse SPFs
  slack pipeline          : SPF at S -> rows (k truncated searches, or one sweep) -> suffix searches
  slack, many-core variant: {SPF at S, k full neighbour SPFs} -> suffix searches (better of the two)
Usage: python3 -I bench_parallel.py > ../results/parallel_model.csv"""
import sys, os, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import topohub
import frr
from bench_pipeline import load

CORES = (1, 2, 4, 8, 16, 64, 10 ** 9)


def lpt(jobs, P):
    """Makespan of longest-processing-time-first list scheduling."""
    if not jobs:
        return 0.0
    loads = [0.0] * min(P, len(jobs))
    for j in sorted(jobs, reverse=True):
        i = loads.index(min(loads))
        loads[i] += j
    return max(loads)


def profile(adj, S):
    arcs = sum(map(len, adj))
    k = len(adj[S])
    rows, suf, sweep = [], [], []
    o_row, o_ball, o_sweep = frr.slack_row, frr.ball_union_search, frr.grouped_sweep
    def w_row(*a, **kw):
        b = a[4].scan; r = o_row(*a, **kw); rows.append((a[4].scan - b) / arcs); return r
    def w_ball(*a, **kw):
        b = a[4].scan; r = o_ball(*a, **kw); suf.append((a[4].scan - b) / arcs); return r
    def w_sweep(*a, **kw):
        b = a[4].scan; r = o_sweep(*a, **kw); sweep.append((a[4].scan - b) / arcs); return r
    frr.slack_row, frr.ball_union_search, frr.grouped_sweep = w_row, w_ball, w_sweep
    try:
        out, _ = frr.slack_pipeline(adj, S, rows="single")
        suf_single = list(suf)
        frr.slack_pipeline(adj, S, rows="grouped")
    finally:
        frr.slack_row, frr.ball_union_search, frr.grouped_sweep = o_row, o_ball, o_sweep
    Es = {E for (E, D) in out["rnp"]}
    pq = set()
    for E in Es:
        pq |= out["pq_node"][E]
    chains = []
    frr.pathwalk_pipeline(adj, S, generous=True, stats=chains)
    return dict(k=k, p=len(pq), rows=rows, suf=suf_single, sweep=sum(sweep), chains=chains)


def times(pr, P):
    k, p = pr["k"], pr["p"]
    first = math.ceil((1 + k) / P)
    rfc = first + math.ceil(p / P)
    cap = first + math.ceil(min(p, 16) / P)
    ch = pr["chains"]
    walk = first + max(max(ch, default=0), math.ceil(sum(ch) / P))
    ours = 1 + min(pr["sweep"], lpt(pr["rows"], P)) + lpt(pr["suf"], P)
    # many-core variant: full neighbour SPFs concurrently with the SPF at S (as the RFC does),
    # then the union-of-balls searches; never worse than `ours` when P = 1 is excluded
    wide = first + lpt(pr["suf"], P)
    return rfc, cap, walk, ours, min(ours, wide)


if __name__ == "__main__":
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    sets = {"real225-geo": [], "real225-hop": []}
    for mode in ("geo", "hop"):
        keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
        keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
        for key in keys:
            try:
                adj = load(key, mode)
            except Exception:
                continue
            if 5 <= len(adj) <= 200:
                sets["real225-" + mode] += [profile(adj, S) for S in range(len(adj))]
    for key in ("gabriel/500/0", "backbone/europe", "backbone/americas"):
        adj = load(key, "geo")
        rs = sorted(random.Random(1).sample(range(len(adj)), 40))
        sets[key + "-geo"] = [profile(adj, S) for S in rs]
    print("instances,routers,cores,rfc_exhaustive,rfc_cap16,path_walk,slack_pipeline,"
          "slack_best_variant,width_rfc,width_ours")
    for name, prs in sets.items():
        L = len(prs)
        wr = sum(max(1 + pr["k"], pr["p"]) for pr in prs) / L          # cores RFC can use
        wo = sum(max(len(pr["rows"]), len(pr["suf"]), 1) for pr in prs) / L
        for P in CORES:
            t = [sum(x) / L for x in zip(*(times(pr, P) for pr in prs))]
            print(f"{name},{L},{'inf' if P > 10 ** 6 else P}," + ",".join(f"{x:.2f}" for x in t) + f",{wr:.1f},{wo:.1f}", flush=True)

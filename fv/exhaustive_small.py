"""Exhaustive small-scope check of the real code (bounded verification, not a proof).

Every connected undirected graph on n labelled routers with integer costs 1..W is generated, for
every (n, W) in the scope below, and for every router S the two functions of code/lfa_reference.py
(the listing printed in the paper and in the Internet-Draft) are compared with the brute-force oracle
of code/test_frr.py (Floyd-Warshall plus the RFC inequalities, no shared code with the algorithms).

Usage: python3 -I fv/exhaustive_small.py [scope]     scope = quick (default) | full
  quick: n=3 W<=4, n=4 W<=3, n=5 W<=2, n=6 W<=1, every router as S          about 1 minute
  full : adds n=5 W<=3 (every router as S) and n=7 W<=1 (S = router 0;
         every labelled graph is generated, so this covers every S up to renaming)   about 30 minutes
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "code"))
import lfa_reference as L
import test_frr as T


def graphs(n, W):
    pairs = list(itertools.combinations(range(n), 2))
    for costs in itertools.product(range(W + 1), repeat=len(pairs)):      # 0 = no link
        adj = [dict() for _ in range(n)]
        for (u, v), c in zip(pairs, costs):
            if c:
                adj[u][v] = adj[v][u] = c
        seen, stack = {0}, [0]
        while stack:
            for z in adj[stack.pop()]:
                if z not in seen:
                    seen.add(z); stack.append(z)
        if len(seen) == n:
            yield adj


def run(n, W, sources):
    c = dict(graphs=0, routers=0, pairs=0, pairs_ecmp=0, remote_queries=0, remote_found=0)
    for adj in graphs(n, W):
        D = T.fw(adj)
        c["graphs"] += 1
        for S in (range(n) if sources == "all" else [0]):
            ref, nh = T.oracle(adj, S, D)
            for fn in (L.rfc_reference, L.slack_pipeline):
                out, _ = fn(adj, S)
                ok = (out["lfa"] == ref["lfa"] and out["np_lfa"] == ref["np"]
                      and {k: frozenset(v) for k, v in out["pq_link"].items()} == ref["pq_link"]
                      and {k: frozenset(v) for k, v in out["pq_node"].items()} == ref["pq_node"]
                      and out["remote_np"] == ref["rnp"])
                assert ok, (fn.__name__, adj, S)
            c["routers"] += 1
            c["pairs"] += len(ref["lfa"])
            c["pairs_ecmp"] += sum(len(nh[d]) >= 2 for (_, d) in ref["lfa"])
            c["remote_queries"] += len(ref["rnp"])
            c["remote_found"] += sum(v is not None for v in ref["rnp"].values())
    print(f"n={n} W<={W} sources={sources}: OK {c}", flush=True)
    return c


if __name__ == "__main__":
    scope = sys.argv[1] if len(sys.argv) > 1 else "quick"
    plan = [(3, 4, "all"), (4, 3, "all"), (5, 2, "all"), (6, 1, "all")]
    if scope == "full":
        plan += [(5, 3, "all"), (7, 1, "S=0")]
    total = dict(graphs=0, routers=0, pairs=0)
    for n, W, src in plan:
        c = run(n, W, src)
        for k in total:
            total[k] += c[k]
    print(f"exhaustive small-scope check ({scope}) OK: {total['graphs']} graphs, {total['routers']} routers, "
          f"{total['pairs']} (failed next hop, destination) pairs, both functions equal to the oracle")

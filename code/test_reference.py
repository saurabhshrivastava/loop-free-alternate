"""Cross-check of lfa_reference.py (the listing printed in the paper and in the Internet-Draft)
against the independent brute-force oracle of test_frr.py (Floyd-Warshall + the RFC inequalities).
Run:  python3 -I code/test_reference.py [random graphs, default 700]"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L
import test_frr as T


def main(trials):
    rng = random.Random(77)
    cnt = dict(graphs=0, routers=0, pairs=0, remote_queries=0, remote_found=0, remote_queries_ecmp=0)
    graphs = T.structured_graphs()
    for _ in range(trials):
        n = rng.randint(3, 12)
        graphs.append(T.rand_graph(n, rng.random() * rng.choice([.2, .6, 1]),
                                   rng.choice([1, 2, 3, 9, 40]), False, rng))
    for adj in graphs:
        D = T.fw(adj)
        cnt["graphs"] += 1
        for S in range(len(adj)):
            ref, nh = T.oracle(adj, S, D)
            for fn in (L.rfc_reference, L.slack_pipeline):
                out, _ = fn(adj, S)
                assert out["lfa"] == ref["lfa"], fn.__name__
                assert out["np_lfa"] == ref["np"], fn.__name__
                assert {k: frozenset(v) for k, v in out["pq_link"].items()} == ref["pq_link"], fn.__name__
                assert {k: frozenset(v) for k, v in out["pq_node"].items()} == ref["pq_node"], fn.__name__
                assert out["remote_np"] == ref["rnp"], fn.__name__
            cnt["routers"] += 1
            cnt["pairs"] += len(ref["lfa"])
            cnt["remote_queries"] += len(ref["rnp"])
            cnt["remote_found"] += sum(v is not None for v in ref["rnp"].values())
            cnt["remote_queries_ecmp"] += sum(len(nh[d]) >= 2 for (_, d) in ref["rnp"])
    print("lfa_reference.py: both functions agree with the oracle  OK ", cnt)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 700)

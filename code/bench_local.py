"""Local LFAs only (RFC 5286): arcs scanned by the per-neighbour-SPF procedure vs
  rows     one truncated search per neighbour (IAC-like)
  grouped  one word-parallel sweep (all rows; gives link, downstream and node protection)
  rank2    one rank-2 search (best link-protecting LFA only; cost independent of the degree)
  hop      BFS + two OR-passes (hop-count networks only)
on routers of high degree.  Outputs are cross-checked.
Usage: python3 -I bench_local.py > ../results/local_lfa.csv"""
import sys, os, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from frr import Work, spf, slack_row, grouped_sweep, best_lfa_one_search, hop_masks, spt_info


def graph(kind, n, deg, W, seed):
    rng = random.Random(seed)
    if kind == "gnm":
        g = nx.gnm_random_graph(n, n * deg // 2, seed=seed)
    else:                                   # preferential attachment: a few very high-degree routers
        g = nx.barabasi_albert_graph(n, deg // 2, seed=seed)
    g = g.subgraph(max(nx.connected_components(g), key=len)).copy()
    g = nx.convert_node_labels_to_integers(g)
    adj = [dict() for _ in range(g.number_of_nodes())]
    for u, v in g.edges():
        w = rng.randint(1, W)
        adj[u][v] = w; adj[v][u] = w
    return adj


if __name__ == "__main__":
    print("graph,n,m,W,routers,avg_degree,spf_units_rfc,spf_units_rows,spf_units_grouped,spf_units_rank2,spf_units_hop,"
          "t_rfc,t_rows,t_grouped,t_rank2,t_hop", flush=True)
    for kind, n, deg in (("gnm", 2000, 8), ("gnm", 2000, 32), ("ba", 2000, 8), ("ba", 5000, 8)):
        for W in (1, 10, 1000):
            adj = graph(kind, n, deg, W, 3)
            nn = len(adj); m = sum(map(len, adj)) // 2
            routers = sorted(range(nn), key=lambda v: -len(adj[v]))[:10]
            sc = dict(rfc=0, rows=0, grouped=0, rank2=0, hop=0); tt = dict(rfc=0.0, rows=0.0, grouped=0.0, rank2=0.0, hop=0.0)
            for S in routers:
                nbrs = sorted(adj[S]); k = len(nbrs)
                wk = Work(); t = time.perf_counter()
                h = spf(adj, S, wk); rows = {N: spf(adj, N, wk) for N in nbrs}
                valid = [sum(1 << i for i, N in enumerate(nbrs) if rows[N][v] < h[N] + h[v]) for v in range(nn)]
                tt["rfc"] += time.perf_counter() - t; sc["rfc"] += wk.scan
                R = [2 * h[N] for N in nbrs]
                wk = Work(); t = time.perf_counter()
                h = spf(adj, S, wk)
                v1 = [0] * nn
                for i, N in enumerate(nbrs):
                    for v in slack_row(adj, h, N, R[i], wk):
                        v1[v] |= 1 << i
                tt["rows"] += time.perf_counter() - t; sc["rows"] += wk.scan
                wk = Work(); t = time.perf_counter()
                h = spf(adj, S, wk); G = grouped_sweep(adj, h, nbrs, R, wk)
                v2 = [0] * nn
                for v in range(nn):
                    for l, mk in G[v]:
                        v2[v] |= mk
                tt["grouped"] += time.perf_counter() - t; sc["grouped"] += wk.scan
                valid[S] = v1[S] = v2[S] = 0
                assert valid == v1 == v2
                wk = Work(); t = time.perf_counter()
                out, _ = best_lfa_one_search(adj, S, wk)
                tt["rank2"] += time.perf_counter() - t; sc["rank2"] += wk.scan
                for (E, D), res in out.items():
                    others = valid[D] & ~(1 << nbrs.index(E))
                    assert (res is not None) == (others != 0)
                if W == 1:
                    wk = Work(); t = time.perf_counter()
                    hh, order, m0, m1, am = hop_masks(adj, S, wk)
                    tt["hop"] += time.perf_counter() - t; sc["hop"] += wk.scan
                    m1[S] = 0
                    assert m1 == valid
            u = 2 * m * len(routers)
            avgk = sum(len(adj[S]) for S in routers) / len(routers)
            print(f"{kind}-{n}-{deg},{nn},{m},{W},{len(routers)},{avgk:.0f}," +
                  ",".join(f"{sc[x] / u:.1f}" if sc[x] else "" for x in ("rfc", "rows", "grouped", "rank2", "hop")) + "," +
                  ",".join(f"{tt[x]:.2f}" if tt[x] else "" for x in ("rfc", "rows", "grouped", "rank2", "hop")), flush=True)

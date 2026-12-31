"""Per-router benchmark: textbook RFC 5286/7490/8102 procedure (exhaustive and cap-16), the
path-walk procedure of US 9,225,629 as we read it (walk = from every PQ node, walk1 = from one),
and the slack pipeline (single rows / grouped sweep / existence contract).
Every run asserts identical output.  Usage:
  python3 -I bench_pipeline.py real   > ../results/pipeline_real.csv
  python3 -I bench_pipeline.py large  > ../results/pipeline_large.csv
"""
import sys, os, time, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx, topohub
from frr import rfc_pipeline, slack_pipeline, pathwalk_pipeline

KEYS = ["lfa", "np", "pq_link", "pq_link_choice", "pq_node", "rnp"]


def load(key, mode):
    g = nx.Graph(nx.node_link_graph(topohub.get(key), edges="edges"))
    g.remove_edges_from(nx.selfloop_edges(g))
    if not nx.is_connected(g):
        g = g.subgraph(max(nx.connected_components(g), key=len)).copy()
    g = nx.convert_node_labels_to_integers(g)
    adj = [dict() for _ in range(g.number_of_nodes())]
    for u, v, d in g.edges(data=True):
        w = 1 if mode == "hop" else max(1, math.ceil(d.get("dist", 1)))
        adj[u][v] = w; adj[v][u] = w
    return adj


def run(key, mode, sample=None):
    adj = load(key, mode)
    n = len(adj); m = sum(map(len, adj)) // 2
    routers = list(range(n))
    if sample and n > sample:
        routers = sorted(random.Random(1).sample(routers, sample))
    names = ("rfc", "r16", "walk", "walk1", "single", "grouped", "exists")
    T = {x: 0.0 for x in names}
    Sc = {x: 0 for x in names}
    Se = {x: 0 for x in names}
    cov = dict(pairs=0, np_lfa=0, rnp_ex=0, rnp_16=0, lfa=0, link_rlfa=0)
    skipped = 0
    for S in routers:
        t = time.perf_counter(); a, wa = rfc_pipeline(adj, S); T["rfc"] += time.perf_counter() - t
        t = time.perf_counter(); c, wc = rfc_pipeline(adj, S, cap=16); T["r16"] += time.perf_counter() - t
        t = time.perf_counter(); b1, w1 = slack_pipeline(adj, S, rows="single"); T["single"] += time.perf_counter() - t
        t = time.perf_counter(); b2, w2 = slack_pipeline(adj, S, rows="grouped"); T["grouped"] += time.perf_counter() - t
        t = time.perf_counter(); b3, w3 = slack_pipeline(adj, S, rows="grouped", contract="exists"); T["exists"] += time.perf_counter() - t
        t = time.perf_counter(); p1, wp1 = pathwalk_pipeline(adj, S, generous=True); T["walk"] += time.perf_counter() - t
        t = time.perf_counter(); p2, wp2 = pathwalk_pipeline(adj, S, generous=False); T["walk1"] += time.perf_counter() - t
        for pr, v in a["rnp"].items():
            assert (v is None) == (p1["rnp"][pr] is None) == (p2["rnp"][pr] is None)
        for kk in KEYS:
            assert a[kk] == b1[kk] == b2[kk], (key, S, kk)
        for kk in KEYS[:-1]:
            assert a[kk] == b3[kk]
        for pr, v in a["rnp"].items():
            assert (v is None) == (b3["rnp"][pr] is None)
        for name, w in (("rfc", wa), ("r16", wc), ("walk", wp1), ("walk1", wp2), ("single", w1), ("grouped", w2), ("exists", w3)):
            Sc[name] += w.scan; Se[name] += w.full + w.trunc
        skipped += w3.skipped
        for pr, v in a["lfa"].items():
            E, Dd = pr
            if E == Dd:
                continue
            cov["pairs"] += 1
            cov["lfa"] += v is not None
            cov["link_rlfa"] += (v is None) and len(a["pq_link"][E]) > 0
            if a["np"][pr] is not None:
                cov["np_lfa"] += 1
            else:
                cov["rnp_ex"] += a["rnp"][pr] is not None
                cov["rnp_16"] += c["rnp"][pr] is not None
    return [key, mode, n, m, len(routers)] + \
           [Se[x] for x in names] + [Sc[x] for x in names] + [f"{T[x]:.3f}" for x in names] + \
           [skipped] + [cov[x] for x in ("pairs", "lfa", "link_rlfa", "np_lfa", "rnp_ex", "rnp_16")]


_N = ("rfc", "rfc16", "walk", "walk1", "single", "grouped", "exists")
HDR = "topology,weights,n,m,routers," + ",".join("searches_" + x for x in _N) + "," + \
      ",".join("scan_" + x for x in _N) + "," + ",".join("t_" + x for x in _N) + ",skipped_searches," \
      "pairs,lfa,link_rlfa_only,np_lfa,np_rlfa_exhaustive,np_rlfa_cap16"

if __name__ == "__main__":
    what = sys.argv[1]
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    print(HDR, flush=True)
    if what == "real":
        keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
        keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
        for key in keys:
            for mode in ("geo", "hop"):
                try:
                    adj = load(key, mode)
                except Exception:
                    continue
                if 5 <= len(adj) <= 200:
                    print(",".join(map(str, run(key, mode))), flush=True)
    else:
        for key in sys.argv[2:]:
            for mode in ("geo", "hop"):
                print(",".join(map(str, run(key, mode, sample=40))), flush=True)

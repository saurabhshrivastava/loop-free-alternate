"""Exact distance labels (hub labels by pruned landmark labelling) as an "expensive first run": a negative result.

A 2-hop labelling stores for every router v a list L(v) of (hub, distance) pairs such that
d(u, v) = min over common hubs x of d(u, x) + d(x, v).  It is the exact form of an embedding: after a
long first run every RFC inequality is a label intersection and no SPF is needed.  This script measures,
on the real topologies, what that costs compared with the slack rows:

  ops_labels  operations to evaluate the local-LFA inequalities of one router from labels:
              one intersection (|L(N)| + |L(D)| steps) per neighbour N and destination D
  ops_rows    arc scans of the SPF and the grouped sweep that give the same information

and what happens to the labels after one link failure (number of routers whose label changes).
Labels are built with the pruned Dijkstra of Akiba, Iwata and Yoshida (SIGMOD 2013), hubs in order of
decreasing degree.  Usage: python3 -I code/labels_experiment.py  -> results/labels_summary.txt
"""
import heapq, os, random, statistics, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L


def query(la, lb):
    best = float("inf")
    for x, d in la.items():
        e = lb.get(x)
        if e is not None and d + e < best:
            best = d + e
    return best


def pll(adj):
    n = len(adj)
    lab = [dict() for _ in range(n)]
    for x in sorted(range(n), key=lambda v: (-len(adj[v]), v)):
        dist, pq = {x: 0}, [(0, x)]
        while pq:
            d, v = heapq.heappop(pq)
            if d > dist[v] or query(lab[x], lab[v]) <= d:      # pruned: already covered by earlier hubs
                continue
            lab[v][x] = d
            for z, w in adj[v].items():
                if d + w < dist.get(z, float("inf")):
                    dist[z] = d + w
                    heapq.heappush(pq, (d + w, z))
    return lab


def main():
    import topohub
    from bench_pipeline import load
    root = os.path.join(os.path.dirname(topohub.__file__), "data")
    keys = ["sndlib/" + f[:-5] for f in sorted(os.listdir(root + "/sndlib"))]
    keys += ["topozoo/" + f[:-5] for f in sorted(os.listdir(root + "/topozoo"))]
    lines = []
    for mode in ("geo", "hop"):
        rng = random.Random(1)
        size, ratio, changed, topo = [], [], [], 0
        for key in keys:
            try:
                adj = load(key, mode)
            except Exception:
                continue
            n = len(adj)
            if not 5 <= n <= 200:
                continue
            topo += 1
            lab = pll(adj)
            for u in rng.sample(range(n), min(n, 6)):          # labels are exact
                st = {"spf": 0, "scans": 0, "searches": 0}
                h = L.spf(adj, u, st)
                assert all(query(lab[u], lab[v]) == h[v] for v in range(n))
            size.append(sum(map(len, lab)) / n)
            for S in rng.sample(range(n), min(n, 6)):
                st = {"spf": 0, "scans": 0, "searches": 0}
                h = L.spf(adj, S, st)
                L.grouped_sweep(adj, h, sorted(adj[S]), st)
                ops = sum(len(lab[N]) + len(lab[D]) for N in adj[S] for D in range(n) if D != S)
                ratio.append(ops / st["scans"])
            links = [(a, b) for a in range(n) for b in adj[a] if a < b]
            for a, b in rng.sample(links, min(6, len(links))):
                w = adj[a].pop(b); adj[b].pop(a)
                lab2 = pll(adj)
                changed.append(sum(lab[v] != lab2[v] for v in range(n)) / n)
                adj[a][b] = adj[b][a] = w
        lines.append(
            f"[{mode}] topologies {topo} | label size per router: mean {statistics.mean(size):.1f} entries, "
            f"max {max(size):.1f} | local LFAs of one router: label operations / arc scans of SPF + sweep: "
            f"mean {statistics.mean(ratio):.1f}, median {statistics.median(ratio):.1f}, min {min(ratio):.2f} | "
            f"after one link failure the labels of {100 * statistics.mean(changed):.0f}% of the routers change "
            f"(labels rebuilt with the same hub order)")
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "labels_summary.txt")
    open(out, "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()

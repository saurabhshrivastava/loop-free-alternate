"""Loop-free alternates for one router S of an undirected network,
computed twice:

  rfc_reference(adj, S)   RFC 5286, RFC 7490 and RFC 8102 evaluated
                          as written: one SPF per neighbour and one
                          per candidate tunnel endpoint.
  slack_pipeline(adj, S)  this document: one SPF, one sweep for all
                          neighbour rows, one truncated multi-source
                          search per failure class.

Both return the same dictionary, so
    rfc_reference(adj, S)[0] == slack_pipeline(adj, S)[0]
is the correctness check.  adj[u] = {v: cost} with positive integer
costs, vertices 0..n-1, adj[u][v] == adj[v][u].  Standard library
only.  Run the file for a self-test.
"""

import bisect, heapq, random


def spf(adj, src, stats):
    """Dijkstra from src; returns the list of distances."""
    dist = [None] * len(adj)
    pq = [(0, src)]
    while pq:
        d, v = heapq.heappop(pq)
        if dist[v] is not None:
            continue
        dist[v] = d
        for z, w in adj[v].items():
            stats["scans"] += 1
            if dist[z] is None:
                heapq.heappush(pq, (d + w, z))
    stats["spf"] += 1
    return dist


def best(pairs):
    """Largest positive value, ties to the smaller id; None if no
    value is positive."""
    top = None
    for value, who in pairs:
        if value > 0 and (
            top is None
            or value > top[0]
            or (value == top[0] and who < top[1])
        ):
            top = (value, who)
    return top


def rfc_reference(adj, S):
    """The RFC text, inequality by inequality.  E is a failed primary
    next hop of destination D."""
    stats = {"spf": 0, "scans": 0, "searches": 0}
    n, nbrs = len(adj), sorted(adj[S])
    dS = spf(adj, S, stats)
    dN = {
        N: spf(adj, N, stats) for N in nbrs
    }  # RFC 5286: one SPF per neighbour
    nh = [
        [E for E in nbrs if adj[S][E] + dN[E][D] == dS[D]]
        for D in range(n)
    ]  # ECMP sets
    out = {
        "lfa": {},
        "np_lfa": {},
        "pq_link": {},
        "pq_node": {},
        "remote_np": {},
    }
    for E in nbrs:  # RFC 7490 and RFC 8102 spaces
        Q = [
            Y
            for Y in range(n)
            if Y not in (S, E) and dN[E][Y] < dS[Y] + dS[E]
        ]
        out["pq_link"][E] = {
            Y
            for Y in Q
            if any(
                N != E and dN[N][Y] < dS[N] + dS[Y] for N in nbrs
            )
        }
        out["pq_node"][E] = {
            Y
            for Y in Q
            if any(
                N != E and dN[N][Y] < dN[N][E] + dN[E][Y]
                for N in nbrs
            )
        }
    dY = {}
    for D in range(n):
        for E in nh[D] if D != S else []:
            out["lfa"][E, D] = best(
                (dS[N] + dS[D] - dN[N][D], N)  # Inequality 1
                for N in nbrs
                if N != E
            )
            out["np_lfa"][E, D] = best(
                (dN[N][E] + dN[E][D] - dN[N][D], N)  # Inequality 3
                for N in nbrs
                if N != E
            )
            if (
                D != E and out["np_lfa"][E, D] is None
            ):  # RFC 8102: remote, node-protecting
                margins = []
                for Y in sorted(out["pq_node"][E]):
                    if Y not in dY:
                        dY[Y] = spf(
                            adj, Y, stats
                        )  # forward SPF at the PQ node
                    margins.append(
                        (
                            min(
                                dY[Y][X] + dN[X][D] - dY[Y][D]
                                for X in nh[D]
                            ),
                            Y,
                        )
                    )
                out["remote_np"][E, D] = best(margins)
    return out, stats


def grouped_sweep(adj, h, nbrs, stats):
    """Grouped sweep.  Returns slack[v] = {N: sigma_S(N, v)} for the
    neighbours N with positive slack."""
    order = sorted(
        nbrs, key=lambda N: (2 * h[N], N)
    )  # bit i <-> i-th neighbour by radius
    radius = [2 * h[N] for N in order]  # R_N = g(N) + h(N) = 2 h(N)
    full = (1 << len(order)) - 1
    pend = [dict() for _ in adj]  # pend[v][label] = bitmask
    settled = [0] * len(adj)
    slack = [dict() for _ in adj]
    pq = []
    for i, N in enumerate(order):
        pend[N][0] = 1 << i
        heapq.heappush(pq, (0, h[N], N))
    while pq:
        lab, _, v = heapq.heappop(pq)
        mask = pend[v].pop(lab, 0) & ~settled[v]
        if not mask:
            continue
        settled[v] |= mask  # one group (v, lab, mask)
        for i in range(len(order)):
            if mask >> i & 1:
                slack[v][order[i]] = radius[i] - lab
        for z, w in adj[v].items():
            stats["scans"] += 1
            nl = (
                lab + w + h[v] - h[z]
            )  # reduced cost of the arc is >= 0
            keep = full & ~(
                (1 << bisect.bisect_right(radius, nl)) - 1
            )  # neighbours with R > nl
            m2 = mask & ~settled[z] & keep
            if m2:
                if nl not in pend[z]:
                    pend[z][nl] = 0
                    heapq.heappush(pq, (nl, h[z], z))
                pend[z][nl] |= m2
    stats["searches"] += 1
    return slack


def union_of_balls(adj, h, seeds, K, targets, stats):
    """Truncated multi-source search.  seeds = {Y: start label}.
    Returns {v: (label, Y)}."""
    found, todo = {}, set(targets)
    pq = [(b, Y, Y) for Y, b in seeds.items() if b < K]
    heapq.heapify(pq)
    while pq and todo:
        lab, Y, v = heapq.heappop(pq)
        if v in found:
            continue
        found[v] = (lab, Y)
        todo.discard(v)
        for z, w in adj[v].items():
            stats["scans"] += 1
            nl = lab + w + h[v] - h[z]
            if z not in found and nl < K:
                heapq.heappush(pq, (nl, Y, z))
    stats["searches"] += 1
    return found


def slack_pipeline(adj, S):
    """This paper.  Same output as rfc_reference."""
    stats = {"spf": 0, "scans": 0, "searches": 0}
    n, nbrs = len(adj), sorted(adj[S])
    h = spf(adj, S, stats)  # the only full SPF
    slack = grouped_sweep(adj, h, nbrs, stats)  # all neighbour rows
    sig = lambda N, v: slack[v].get(N, 0)  # sigma_S(N, v)
    nh = [
        [
            E
            for E in nbrs
            if adj[S][E] == h[E] and sig(E, D) == 2 * h[E]
        ]
        for D in range(n)
    ]
    out = {
        "lfa": {},
        "np_lfa": {},
        "pq_link": {},
        "pq_node": {},
        "remote_np": {},
    }
    for E in nbrs:  # Theorem 6: arithmetic on the rows
        Q = [
            Y for Y in range(n) if Y not in (S, E) and sig(E, Y) > 0
        ]
        out["pq_link"][E] = {Y for Y in Q if len(slack[Y]) >= 2}
        out["pq_node"][E] = {
            Y
            for Y in Q
            if any(
                N != E
                and sig(N, Y) - sig(N, E) > sig(E, Y) - 2 * h[E]
                for N in slack[Y]
            )
        }
    classes = {}
    for D in range(n):
        for E in nh[D] if D != S else []:
            out["lfa"][E, D] = best(
                (s, N) for N, s in slack[D].items() if N != E
            )
            out["np_lfa"][E, D] = best(
                (s - sig(N, E), N)
                for N, s in slack[D].items()
                if N != E
            )
            if D != E and out["np_lfa"][E, D] is None:
                classes.setdefault((E, tuple(nh[D])), []).append(D)
    for (
        E,
        H,
    ), dests in classes.items():  # Theorem 11: one search per class
        rho = {
            Y: 2 * h[Y] - max(sig(X, Y) for X in H)
            for Y in out["pq_node"][E]
        }
        K = max(rho.values(), default=0)
        found = union_of_balls(
            adj,
            h,
            {Y: K - r for Y, r in rho.items()},
            K,
            dests,
            stats,
        )
        for D in dests:
            out["remote_np"][E, D] = (
                (K - found[D][0], found[D][1])
                if D in found
                else None
            )
    return out, stats


def random_graph(n, extra, max_cost, rng):
    """Connected undirected graph: a random tree plus `extra` random
    links."""
    adj = [dict() for _ in range(n)]
    links = {(rng.randrange(v), v) for v in range(1, n)}
    while len(links) < n - 1 + extra:
        u, v = sorted(rng.sample(range(n), 2))
        links.add((u, v))
    for u, v in links:
        adj[u][v] = adj[v][u] = rng.randint(1, max_cost)
    return adj


if __name__ == "__main__":
    rng = random.Random(2026)
    for n, extra, max_cost, trials in (
        (8, 4, 3, 300),
        (30, 20, 10, 40),
        (200, 120, 20, 3),
    ):
        rfc_scans = our_scans = routers = 0
        for _ in range(trials):
            adj = random_graph(n, extra, max_cost, rng)
            for S in range(n):
                a, sa = rfc_reference(adj, S)
                b, sb = slack_pipeline(adj, S)
                assert a == b, "outputs differ"
                rfc_scans += sa["scans"]
                our_scans += sb["scans"]
                routers += 1
        print(
            f"n={n:4d}  routers={routers:5d}  identical output  "
            f"arc scans: RFC {rfc_scans}, ours {our_scans}, "
            f"ratio {rfc_scans / our_scans:.2f}"
        )

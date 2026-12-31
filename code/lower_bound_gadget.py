"""Checks of the two reductions behind the conditional lower bounds.

(1) Orthogonal Vectors -> counting loop-free alternates (function gadget, unit costs).
(2) Hitting Set -> existence of a node-protecting LFA (function hs_gadget, costs 1 and 2); see below.

(1):

Given A (k vectors) and B (n vectors) in {0,1}^d, build the unit-cost network
    S - a          for every a in A        (the k neighbours that are candidates)
    S - p - b      for every b in B        (p is the unique primary next hop of every b)
    a - c, c - b   for every coordinate c with a[c] = 1, resp. b[c] = 1
Claim: neighbour a is a loop-free alternate (RFC 5286 Inequality 1) for destination b, is node
protecting against p (Inequality 3), and b lies in the Q-space of the link S-a (RFC 7490), each if and
only if a and b are NOT orthogonal.  Hence "some destination has fewer than k alternates" is
exactly "an orthogonal pair exists".

Run: python3 -I code/lower_bound_gadget.py [instances, default 300]
"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lfa_reference as L
import test_frr as T


def gadget(A, B):
    d = len(A[0])
    used = [c for c in range(d) if any(a[c] for a in A) or any(b[c] for b in B)]
    S, p = 0, 1
    va = {i: 2 + i for i in range(len(A))}
    vb = {j: 2 + len(A) + j for j in range(len(B))}
    vc = {c: 2 + len(A) + len(B) + i for i, c in enumerate(used)}
    adj = [dict() for _ in range(2 + len(A) + len(B) + len(used))]
    def link(u, v):
        adj[u][v] = adj[v][u] = 1
    link(S, p)
    for i, a in enumerate(A):
        link(S, va[i])
        for c in used:
            if a[c]:
                link(va[i], vc[c])
    for j, b in enumerate(B):
        link(p, vb[j])
        for c in used:
            if b[c]:
                link(vb[j], vc[c])
    return adj, S, p, va, vb


def hs_gadget(A, B):
    """Hitting Set: is there a in A with a.b != 0 for every b in B?
       S - N_b (2), S - E_a (2), N_b - c (1) if b[c], c - E_a (1) if a[c], E_a - D_a (1),
       N_b - q (1), q - D_a (2).   E_a is the unique primary next hop of D_a.
       Claim: neighbour N_b is node protecting for D_a iff a.b = 0, and no E_a' is; hence D_a has
       NO node-protecting LFA iff a hits every b."""
    d = len(A[0])
    used = [c for c in range(d) if any(a[c] for a in A) or any(b[c] for b in B)]
    S, q = 0, 1
    vE = {i: 2 + i for i in range(len(A))}
    vD = {i: 2 + len(A) + i for i in range(len(A))}
    vN = {j: 2 + 2 * len(A) + j for j in range(len(B))}
    vc = {c: 2 + 2 * len(A) + len(B) + i for i, c in enumerate(used)}
    adj = [dict() for _ in range(2 + 2 * len(A) + len(B) + len(used))]
    def link(u, v, w):
        adj[u][v] = adj[v][u] = w
    for i, a in enumerate(A):
        link(S, vE[i], 2); link(vE[i], vD[i], 1); link(q, vD[i], 2)
        for c in used:
            if a[c]:
                link(vE[i], vc[c], 1)
    for j, b in enumerate(B):
        link(S, vN[j], 2); link(vN[j], q, 1)
        for c in used:
            if b[c]:
                link(vN[j], vc[c], 1)
    return adj, S, vE, vD, vN


def main_hs(trials):
    rng = random.Random(6)
    stats = dict(instances=0, destinations=0, unprotected=0, yes_instances=0)
    for _ in range(trials):
        k, n, d = rng.randint(1, 6), rng.randint(1, 7), rng.randint(1, 5)
        dens = rng.choice([.3, .6, .9])
        A = [[int(rng.random() < dens) for _ in range(d)] for _ in range(k)]
        B = [[int(rng.random() < dens) for _ in range(d)] for _ in range(n)]
        adj, S, vE, vD, vN = hs_gadget(A, B)
        D = T.fw(adj)
        out, _ = L.slack_pipeline(adj, S)
        yes = False
        for i, a in enumerate(A):
            e, t = vE[i], vD[i]
            assert [E for E in adj[S] if adj[S][E] + D[E][t] == D[S][t]] == [e]       # unique next hop E_a
            for j, b in enumerate(B):
                orth = not any(s and u for s, u in zip(a, b))
                assert (D[vN[j]][t] < D[vN[j]][e] + D[e][t]) == orth                  # Inequality 3
            for i2 in range(len(A)):
                if i2 != i:
                    assert not D[vE[i2]][t] < D[vE[i2]][e] + D[e][t]                  # other E never protects
            hits_all = all(any(s and u for s, u in zip(a, b)) for b in B)
            assert (out["np_lfa"][e, t] is None) == hits_all                          # what our pipeline reports
            stats["destinations"] += 1; stats["unprotected"] += hits_all; yes |= hits_all
        stats["instances"] += 1; stats["yes_instances"] += yes
    print("hitting-set gadget OK ", stats)


def main(trials):
    rng = random.Random(5)
    stats = dict(instances=0, pairs=0, orthogonal_pairs=0, yes_instances=0)
    for _ in range(trials):
        k, n, d = rng.randint(1, 7), rng.randint(1, 9), rng.randint(1, 6)
        dens = rng.choice([.2, .5, .8])
        A = [[int(rng.random() < dens) for _ in range(d)] for _ in range(k)]
        B = [[int(rng.random() < dens) for _ in range(d)] for _ in range(n)]
        adj, S, p, va, vb = gadget(A, B)
        D = T.fw(adj)
        st = {"spf": 0, "scans": 0, "searches": 0}
        h = L.spf(adj, S, st)
        rows = L.grouped_sweep(adj, h, sorted(adj[S]), st)          # our sweep: rows[v] = {N: slack > 0}
        out, _ = L.slack_pipeline(adj, S)
        yes = False
        for j, b in enumerate(B):
            y = vb[j]
            assert h[y] == 2 and [E for E in adj[S] if 1 + D[E][y] == D[S][y]] == [p]   # unique next hop p
            for i, a in enumerate(A):
                x = va[i]
                nonorth = any(s and t for s, t in zip(a, b))
                assert (D[x][y] < D[x][S] + D[S][y]) == nonorth                 # RFC 5286 Inequality 1
                assert (D[x][y] < D[x][p] + D[p][y]) == nonorth                 # Inequality 3 (failed node p)
                assert (D[y][x] < D[y][S] + D[S][x]) == nonorth                 # RFC 7490 Q-space of S-a
                assert (x in rows[y]) == nonorth                                # what our sweep outputs
                stats["pairs"] += 1
                stats["orthogonal_pairs"] += not nonorth
                yes |= not nonorth
            lfas = set(rows[y]) - {p}
            assert (len(lfas) < len(A)) == any(not any(s and t for s, t in zip(a, b)) for a in A)
        stats["instances"] += 1
        stats["yes_instances"] += yes
    print("orthogonal-vectors gadget OK ", stats)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
    main_hs(int(sys.argv[1]) if len(sys.argv) > 1 else 300)

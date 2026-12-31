"""SMT proofs (Z3, linear real arithmetic) of the point-wise statements behind the micro-loop-free
segment lists (Lemma "clear pairs" and Theorem "loop-free segment lists", part (c)).

The statements mention the routers S, a, b (the changed link a-b, of cost w in the network G_c in which
it is cheaper) and at most three more.  Their proofs use only the triangle inequalities among these
routers, symmetry, and d(a,b) <= w, so the distances are arbitrary reals subject to exactly these axioms;
`unsat` for the negated claim means that no network of any size violates the statement.

    in M(v)        the link is on a shortest path from S to v:   h(v) = h(a) + w + d(b,v)
    clear(x,t)     no shortest path from x to t uses the link:   d(x,a) + w + d(b,t) > d(x,t)  and
                                                                 d(x,b) + w + d(a,t) > d(x,t)

Run:  python3 -I fv/z3_clear_pairs.py
"""
from z3 import Real, Solver, And, Not, Implies, sat, unsat

RESULTS = []


def metric(names, symmetric=True):
    d = {(x, y): Real(f"d_{x}_{y}") for x in names for y in names}
    ax = []
    for x in names:
        ax.append(d[x, x] == 0)
        for y in names:
            if x != y:
                ax.append(d[x, y] > 0)
                if symmetric:
                    ax.append(d[x, y] == d[y, x])
            for z in names:
                ax.append(d[x, z] <= d[x, y] + d[y, z])
    return d, ax


def prove(name, axioms, hyps, claim, weaker=()):
    s = Solver(); s.add(axioms); s.add(hyps)
    assert s.check() == sat, f"{name}: hypotheses are inconsistent (vacuous)"
    s.add(Not(claim))
    ok = s.check() == unsat
    extra = ""
    for label, ax2, hyp2 in weaker:
        t = Solver(); t.add(ax2); t.add(hyp2); t.add(Not(claim))
        nec = t.check() == sat
        ok = ok and nec
        extra += f"; without '{label}': {'counterexample exists' if nec else 'STILL HOLDS'}"
    RESULTS.append(ok)
    print(f"{'PROVED' if ok else 'FAILED'}  {name}{extra}")


def setting(names, symmetric=True):
    d, ax = metric(names, symmetric)
    w = Real("w")
    ax = ax + [w > 0, d["a", "b"] <= w, d["b", "a"] <= w, d["S", "a"] <= d["S", "b"]]
    h = lambda v: d["S", v]
    inM = lambda v: h(v) == h("a") + w + d["b", v]
    clear = lambda x, t: And(d[x, "a"] + w + d["b", t] > d[x, t], d[x, "b"] + w + d["a", t] > d[x, t])
    return d, ax, w, h, inM, clear


# Lemma (b): all of M is clear for a destination in M.  Symmetry is needed.  (Z3 constants are
# identified by name, so the claim built for the symmetric setting is the same formula in the other.)
d, ax, w, h, inM, clear = setting(["S", "a", "b", "x", "t"])
_, ax_asym, *_ = setting(["S", "a", "b", "x", "t"], symmetric=False)
prove("Lemma clear pairs (b): x, t in M  =>  (x, t) clear", ax, [inM("x"), inM("t")], clear("x", "t"),
      weaker=[("symmetric costs", ax_asym, [inM("x"), inM("t")])])

# Lemma (b), first part: S itself is clear for t exactly if t is outside M.
prove("Lemma clear pairs (b): (S, t) clear  <=>  t not in M", ax, [], clear("S", "t") == Not(inM("t")))

# Lemma (c): one comparison decides whether a pair is clear.
prove("Lemma clear pairs (c): t in M  =>  ((x, t) clear  <=>  d(x,a) + h(t) - h(a) > d(x,t))", ax,
      [inM("t")], clear("x", "t") == (d["x", "a"] + h("t") - h("a") > d["x", "t"]))

# Lemma (c) for a neighbour N of S: the comparison of two slacks.
d, ax, w, h, inM, clear = setting(["S", "a", "b", "N", "t"])
slack = lambda N, v: d[N, "S"] + d["S", v] - d[N, v]
prove("Lemma clear pairs (c): t in M  =>  ((N, t) clear  <=>  slack(N,t) > slack(N,a))", ax,
      [inM("t")], clear("N", "t") == (slack("N", "t") > slack("N", "a")))

# Lemma (a): clear pairs are inherited along shortest paths (no symmetry used).
d, ax, w, h, inM, clear = setting(["S", "a", "b", "x", "y", "t"], symmetric=False)
prove("Lemma clear pairs (a): (x, t) clear and y on a shortest path from x to t  =>  (y, t) clear", ax,
      [clear("x", "t"), d["x", "t"] == d["x", "y"] + d["y", "t"]], clear("y", "t"))

# Theorem (c): the one-segment test with a lower bound l on d(p,a) and the new distance from p to D.
d, ax, w, h, inM, clear = setting(["S", "a", "b", "p", "D"])
l, new_pD = Real("l"), Real("new_pD")
prove("Theorem loop-free lists (c): l <= d(p,a), new d(p,D) >= d(p,D), l + h(D) - h(a) > new d(p,D)  =>  (p, D) clear",
      ax, [inM("D"), l <= d["p", "a"], new_pD >= d["p", "D"], l + h("D") - h("a") > new_pD], clear("p", "D"))
# ... and with l = d(p,a) and an unchanged distance the test is exact
prove("Theorem loop-free lists (c): exact for l = d(p,a) when the distance from p to D is unchanged", ax,
      [inM("D")], clear("p", "D") == (d["p", "a"] + h("D") - h("a") > d["p", "D"]))

print(f"{sum(RESULTS)} of {len(RESULTS)} statements proved")
raise SystemExit(0 if all(RESULTS) else 1)

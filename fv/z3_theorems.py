"""SMT proofs (Z3, linear real arithmetic) of the point-wise statements of the slack calculus.

Every statement below mentions a fixed handful of routers.  The only facts about the network that its
proof uses are the triangle inequalities among those routers (plus symmetry where stated), so we let the
distances be arbitrary reals subject to exactly those axioms and ask Z3 to find a counterexample.
`unsat` means: no network of any size, with any positive real costs, violates the statement.

For each theorem we also check
  * that the hypotheses are satisfiable (the proof is not vacuous), and
  * where marked, that dropping a hypothesis makes the statement false (the hypothesis is needed).

Run:  python3 -I fv/z3_theorems.py
"""
import itertools, sys
from z3 import Real, Solver, And, Or, Not, Implies, If, sat, unsat

RESULTS = []


class Metric:
    """A quasi-metric on named points: d(x,x)=0, d>0 off the diagonal, triangle inequality."""
    def __init__(self, names, symmetric=False):
        self.names = names
        self.d = {(a, b): Real(f"d_{a}_{b}") for a in names for b in names}
        ax = []
        for a in names:
            ax.append(self.d[a, a] == 0)
            for b in names:
                if a != b:
                    ax.append(self.d[a, b] > 0)
                    if symmetric:
                        ax.append(self.d[a, b] == self.d[b, a])
                for c in names:
                    ax.append(self.d[a, c] <= self.d[a, b] + self.d[b, c])
        self.axioms = ax

    def __call__(self, a, b):
        return self.d[a, b]

    # the paper's notation, source S
    def h(self, v): return self.d["S", v]
    def g(self, v): return self.d[v, "S"]
    def R(self, x): return self.g(x) + self.h(x)
    def dr(self, x, v): return self.d[x, v] + self.h(x) - self.h(v)          # reduced quasi-metric
    def slack(self, f, a, v): return self.d[a, f] + self.d[f, v] - self.d[a, v]   # sigma_f(a, v)
    def on_sp(self, a, x, b): return self.d[a, b] == self.d[a, x] + self.d[x, b]  # x on a shortest a-b path


def prove(name, m, hyps, claim, needed=()):
    """claim follows from metric axioms + hyps; hyps are consistent; each `needed` hypothesis is necessary."""
    s = Solver(); s.add(m.axioms); s.add(hyps)
    assert s.check() == sat, f"{name}: hypotheses are inconsistent (vacuous)"
    s.add(Not(claim))
    r = s.check()
    ok = r == unsat
    extra = ""
    for label, weaker_axioms, weaker_hyps in needed:
        t = Solver(); t.add(weaker_axioms); t.add(weaker_hyps); t.add(Not(claim))
        nec = t.check() == sat
        ok = ok and nec
        extra += f"; without '{label}': {'counterexample exists' if nec else 'STILL HOLDS'}"
    RESULTS.append((name, ok))
    print(f"{'PROVED' if ok else 'FAILED'}  {name}{extra}")
    if not ok and r == sat:
        print("   counterexample:", s.model())


def zmin(xs):
    out = xs[0]
    for x in xs[1:]:
        out = If(x < out, x, out)
    return out


def zmax(xs):
    out = xs[0]
    for x in xs[1:]:
        out = If(x > out, x, out)
    return out


# ---------------------------------------------------------------- Proposition 1 (three balls)
m = Metric(["S", "N", "E", "D"])
nh = m.on_sp("S", "E", "D")                     # E is on a shortest S-D path (e.g. a primary next hop)
prove("Prop 1  downstream   <=>  d'(N,D) < h(N)", m, [],
      (m("N", "D") < m("S", "D")) == (m.dr("N", "D") < m.h("N")))
prove("Prop 1  loop-free    <=>  d'(N,D) < R_N", m, [],
      (m("N", "D") < m("N", "S") + m("S", "D")) == (m.dr("N", "D") < m.R("N")))
prove("Prop 1  node-protecting <=> d'(N,D) < d'(N,E)   (E on a shortest S-D path)", m, [nh],
      (m("N", "D") < m("N", "E") + m("E", "D")) == (m.dr("N", "D") < m.dr("N", "E")),
      needed=[("E on a shortest S-D path", m.axioms, [])])
prove("Prop 1  d'(N,E) <= R_N, so node protection implies loop-freeness", m, [nh],
      And(m.dr("N", "E") <= m.R("N"),
          Implies(m("N", "D") < m("N", "E") + m("E", "D"), m("N", "D") < m("N", "S") + m("S", "D"))))

# ---------------------------------------------------------------- slack = R - d'  (eq. slackball), Prop 5
m = Metric(["S", "N", "v"])
prove("eq. (1)  sigma_S(N,v) = R_N - d'(N,v)", m, [], m.slack("S", "N", "v") == m.R("N") - m.dr("N", "v"))
prove("Prop 5  d(N,v) = g(N) + h(v) - sigma_S(N,v)  and  0 <= sigma_S(N,v) <= R_N", m, [],
      And(m("N", "v") == m.g("N") + m.h("v") - m.slack("S", "N", "v"),
          m.slack("S", "N", "v") >= 0, m.slack("S", "N", "v") <= m.R("N")))
ms = Metric(["S", "N", "v"], symmetric=True)
w = Real("w_SN")
prove("Prop 5  undirected link S-N of cost w:  sigma_S(N,v) <= 2w", ms, [w >= ms("S", "N")],
      ms.slack("S", "N", "v") <= 2 * w)

# ---------------------------------------------------------------- Lemma 2 (descent identity)
m = Metric(["S", "A", "X", "D"])
onp = m.on_sp("S", "A", "D")
prove("Lemma 2  sigma_A(X,D) = d'(X,A) - d'(X,D) = sigma_S(X,D) - sigma_S(X,A)   (A on a shortest S-D path)",
      m, [onp],
      And(m.slack("A", "X", "D") == m.dr("X", "A") - m.dr("X", "D"),
          m.slack("A", "X", "D") == m.slack("S", "X", "D") - m.slack("S", "X", "A")),
      needed=[("A on a shortest S-D path", m.axioms, [])])
prove("Cor 4(a)  monotonicity: sigma_S(X,A) <= sigma_S(X,D)", m, [onp],
      m.slack("S", "X", "A") <= m.slack("S", "X", "D"))

# ---------------------------------------------------------------- Theorem 3 (ball theorem), |A| = 1, 2, 3
for r in (1, 2, 3):
    A = [f"A{i}" for i in range(r)]
    m = Metric(["S", "X", "D"] + A)
    hyp = [m.on_sp("S", a, "D") for a in A]
    avoid_all = And([m("X", "D") < m("X", a) + m(a, "D") for a in A])       # no shortest X-D path meets A
    rho = zmin([m.dr("X", a) for a in A])
    prove(f"Thm 3  ball theorem, {r} protected vertices: avoid all  <=>  d'(X,D) < rho_X", m, hyp,
          And(avoid_all == (m.dr("X", "D") < rho),
              rho - m.dr("X", "D") == zmin([m.slack(a, "X", "D") for a in A])))

# ---------------------------------------------------------------- Theorem 6 (remote-LFA sets from slack rows)
ms = Metric(["S", "E", "N", "Y"], symmetric=True)
prove("Thm 6(a)  Q-space (undirected):  d(Y,E) < d(Y,S)+d(S,E)  <=>  sigma_S(E,Y) > 0", ms, [],
      (ms("Y", "E") < ms("Y", "S") + ms("S", "E")) == (ms.slack("S", "E", "Y") > 0))
m = Metric(["S", "E", "N", "Y"])
prove("Thm 6     extended P-space:  d(N,Y) < d(N,S)+d(S,Y)  <=>  sigma_S(N,Y) > 0", m, [],
      (m("N", "Y") < m("N", "S") + m("S", "Y")) == (m.slack("S", "N", "Y") > 0))
prove("Thm 6(c)  node-protecting ext. P:  d(N,Y) < d(N,E)+d(E,Y)  <=>  "
      "sigma_S(N,Y)-sigma_S(N,E) > sigma_S(E,Y)-R_E", m, [],
      (m("N", "Y") < m("N", "E") + m("E", "Y")) ==
      (m.slack("S", "N", "Y") - m.slack("S", "N", "E") > m.slack("S", "E", "Y") - m.R("E")))
prove("Thm 6     a link-protecting PQ node needs two loop-free neighbours (N != E both with positive slack)",
      ms, [ms("Y", "E") < ms("Y", "S") + ms("S", "E"), ms("N", "Y") < ms("N", "S") + ms("S", "Y")],
      And(ms.slack("S", "E", "Y") > 0, ms.slack("S", "N", "Y") > 0))

# ---------------------------------------------------------------- Lemma 7 (branch lemma)
names = ["E", "b", "Y", "D"]
ms = Metric(names, symmetric=True)
md = Metric(names, symmetric=False)
hy = lambda q: [q.on_sp("Y", "b", "E"), q.on_sp("D", "b", "E")]
prove("Lemma 7  branch lemma (undirected): b on shortest Y-E and D-E paths  =>  sigma_E(Y,D) >= 2 d(b,E) > 0",
      ms, hy(ms), And(ms.slack("E", "Y", "D") >= 2 * ms("b", "E"), ms.slack("E", "Y", "D") > 0),
      needed=[("symmetric costs", md.axioms, hy(md)),
              ("b on the shortest D-E path", ms.axioms, hy(ms)[:1])])

# ---------------------------------------------------------------- Lemma 9 (truncation) and reduced costs
m = Metric(["S", "N", "u", "v"])
prove("Lemma 9  truncation: u on a shortest N-v path  =>  sigma_S(N,u) >= sigma_S(N,v)  (balls are prefix-closed)",
      m, [m.on_sp("N", "u", "v")], m.slack("S", "N", "u") >= m.slack("S", "N", "v"))
wuv = Real("w_uv")
prove("reduced arc cost  w'(u,v) = w(u,v)+h(u)-h(v) >= 0, and d' obeys the triangle inequality",
      m, [wuv >= m("u", "v")],
      And(wuv + m.h("u") - m.h("v") >= 0, m.dr("N", "v") <= m.dr("N", "u") + m.dr("u", "v"), m.dr("u", "v") >= 0))

# ---------------------------------------------------------------- Theorem 11 (union of balls): seeds and labels
for r in (1, 2):
    H = [f"E{i}" for i in range(r)]
    m = Metric(["S", "Y", "D"] + H)
    hyp = [m.on_sp("S", e, "D") for e in H]                      # every member of H is a primary next hop of D
    K = Real("K")
    rho = m.R("Y") - zmax([m.slack("S", "Y", e) for e in H])     # the radius used by the search
    label = K - rho + m.dr("Y", "D")                             # label of D when reached from seed Y
    suffix = And([m("Y", "D") < m("Y", e) + m(e, "D") for e in H])   # RFC 8102 condition, all next hops
    prove(f"Thm 11  union of balls, {r} primary next hop(s): label(Y->D) < K  <=>  RFC 8102 suffix condition; "
          "margin = K - label", m, hyp,
          And(suffix == (label < K), K - label == zmin([m.slack(e, "Y", "D") for e in H])))

# ---------------------------------------------------------------- Theorem 12 (rank-2): seeds and labels
m = Metric(["S", "N", "D"])
C = Real("C")
label = C - m.R("N") + m.dr("N", "D")
prove("Thm 12  rank-2 search: label(N->D) = C - sigma_S(N,D), so label < C  <=>  N loop-free for D", m, [],
      And(label == C - m.slack("S", "N", "D"), (label < C) == (m("N", "D") < m("N", "S") + m("S", "D"))))

print()
bad = [n for n, ok in RESULTS if not ok]
print(f"{len(RESULTS) - len(bad)} of {len(RESULTS)} statements proved" + ("" if not bad else f"; FAILED: {bad}"))
sys.exit(1 if bad else 0)

------------------------------ MODULE LFADefs ------------------------------
(***************************************************************************)
(* Undirected weighted graphs on 1..N with the computing router S = 1, and *)
(* the RFC 5286 / 7490 / 8102 conditions written as in the RFCs.           *)
(* Nothing here refers to the algorithms; this is the specification they   *)
(* are checked against.                                                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets
CONSTANTS N, MaxW
ASSUME N \in Nat /\ N >= 2 /\ MaxW \in Nat /\ MaxW >= 1

Nodes == 1..N
S     == 1
INF   == N * MaxW + 1                       \* exceeds every finite distance
Pairs == {p \in Nodes \X Nodes : p[1] < p[2]}
Weights == [Pairs -> 0..MaxW]               \* 0 = no link

Cost(w, u, v) == IF u < v THEN w[<<u, v>>] ELSE w[<<v, u>>]
Adj(w, u)     == {v \in Nodes \ {u} : Cost(w, u, v) > 0}
Min2(a, b)    == IF a <= b THEN a ELSE b
SetMin(X)     == CHOOSE x \in X : \A y \in X : x <= y
SetMax(X)     == CHOOSE x \in X : \A y \in X : x >= y

(* All-pairs distances by the Floyd-Warshall recurrence. *)
RECURSIVE FW(_, _)
FW(w, k) ==
  IF k = 0
  THEN [u \in Nodes |-> [v \in Nodes |->
          IF u = v THEN 0 ELSE IF Cost(w, u, v) > 0 THEN Cost(w, u, v) ELSE INF]]
  ELSE LET p == FW(w, k - 1) IN
       [u \in Nodes |-> [v \in Nodes |->
          Min2(p[u][v], IF p[u][k] >= INF \/ p[k][v] >= INF THEN INF ELSE Min2(INF, p[u][k] + p[k][v]))]]
Dist(w) == FW(w, N)

(* Symmetry reduction.  Vertices 2..N are interchangeable (S = 1 is fixed), and every property checked *)
(* is invariant under renaming them, so it is enough to explore one labelling per isomorphism class.   *)
(* Canon keeps the labellings whose weighted degrees are non-decreasing over 2..N; every graph has one. *)
RECURSIVE PSum(_, _, _)
PSum(w, u, k) == IF k = 0 THEN 0 ELSE PSum(w, u, k - 1) + (IF k = u THEN 0 ELSE Cost(w, u, k))
WDeg(w, u) == PSum(w, u, N)
Canon(w)   == \A u \in 2..(N - 1) : WDeg(w, u) <= WDeg(w, u + 1)
Connected(d) == \A u, v \in Nodes : d[u][v] < INF

(* ---- definitions of the RFCs (d = distances, w = link costs) ---- *)
Nbrs(w)        == Adj(w, S)
NH(w, d, D)    == {X \in Nbrs(w) : Cost(w, S, X) + d[X][D] = d[S][D]}       \* primary next hops (ECMP set)
LoopFree(d, Nb, D)      == d[Nb][D] < d[Nb][S] + d[S][D]                    \* RFC 5286 Inequality 1
Downstream(d, Nb, D)    == d[Nb][D] < d[S][D]                               \* RFC 5286 Inequality 2
NodeProt(d, Nb, X, D)   == d[Nb][D] < d[Nb][X] + d[X][D]                    \* RFC 5286 Inequality 3
QSpace(d, X)            == {Y \in Nodes \ {S, X} : d[Y][X] < d[Y][S] + d[S][X]}                 \* RFC 7490
ExtP(w, d, X)           == {Y \in Nodes : \E Nb \in Nbrs(w) \ {X} : d[Nb][Y] < d[Nb][S] + d[S][Y]}
NodeExtP(w, d, X)       == {Y \in Nodes : \E Nb \in Nbrs(w) \ {X} : d[Nb][Y] < d[Nb][X] + d[X][Y]} \* RFC 8102
PQLink(w, d, X)         == QSpace(d, X) \cap ExtP(w, d, X)
PQNode(w, d, X)         == QSpace(d, X) \cap NodeExtP(w, d, X)
SuffixOK(d, Y, D, HH)   == \A X \in HH : d[Y][D] < d[Y][X] + d[X][D]        \* RFC 8102, all primary next hops
SuffixMargin(d, Y, D, HH) == SetMin({d[Y][X] + d[X][D] - d[Y][D] : X \in HH})

(* ---- quantities the algorithms work with ---- *)
Slack(d, A, V)   == d[A][S] + d[S][V] - d[A][V]             \* sigma_S(A, V)
Rad(d, A)        == d[A][S] + d[S][A]                       \* R_A
RedCost(w, d, u, v) == Cost(w, u, v) + d[S][u] - d[S][v]    \* w'(u, v) >= 0
RedDist(d, A, V) == d[A][V] + d[S][A] - d[S][V]             \* d'(A, V)
=============================================================================

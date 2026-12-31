---------------------------- MODULE UnionOfBalls ----------------------------
(***************************************************************************)
(* The union-of-balls search (Theorem 11, pseudocode B.6): one truncated   *)
(* multi-source search per failure class (E, H) decides the RFC 8102       *)
(* suffix condition for every destination of the class and returns an      *)
(* endpoint of maximum margin.                                             *)
(*                                                                         *)
(* TLC explores every connected weighted graph on 1..N with costs 1..MaxW, *)
(* every failure class, and every order in which equal labels can leave    *)
(* the queue, and checks the result against the RFC text (LFADefs).        *)
(***************************************************************************)
EXTENDS LFADefs
VARIABLES wt, d, E, H, tg, queue, settled, pc
vars == <<wt, d, E, H, tg, queue, settled, pc>>

Cands    == PQNode(wt, d, E)                                        \* candidate endpoints for failure E
Rho(Y)   == Rad(d, Y) - SetMax({Slack(d, Y, X) : X \in H})          \* radius of the ball of Y
K        == IF Cands = {} THEN 0 ELSE SetMax({Rho(Y) : Y \in Cands})
Seeds    == {<<K - Rho(Y), Y, Y>> : Y \in {Z \in Cands : K - Rho(Z) < K}}
ClassDests == {D \in Nodes \ {S, E} : NH(wt, d, D) = H}             \* destinations of the class
Targets  == tg                                                      \* those the caller asks about
Classes(w, dd) == UNION { {<<X, NH(w, dd, D)>> : D \in {DD \in Nodes \ {S, X} : X \in NH(w, dd, DD)}} : X \in Nbrs(w) }

Init ==
  /\ wt \in Weights
  /\ Canon(wt)
  /\ d = Dist(wt)
  /\ Connected(d)
  /\ \E c \in Classes(wt, d) : E = c[1] /\ H = c[2]
  /\ tg \in SUBSET ClassDests /\ tg # {}       \* the pipeline asks only about destinations without a local alternate
  /\ queue = Seeds
  /\ settled = [v \in {} |-> <<0, 0>>]
  /\ pc = "run"

MinLab == SetMin({e[1] : e \in queue})

(* Remove any entry of minimum label.  If its vertex is already settled, drop it;   *)
(* otherwise settle the vertex and relax its arcs, keeping only labels below K.      *)
Step ==
  /\ pc = "run" /\ queue # {}
  /\ \E e \in queue :
       /\ e[1] = MinLab
       /\ LET lab == e[1]  src == e[2]  v == e[3] IN
          IF v \in DOMAIN settled
          THEN /\ queue' = queue \ {e}
               /\ UNCHANGED settled
          ELSE /\ settled' = [x \in DOMAIN settled \cup {v} |-> IF x = v THEN <<lab, src>> ELSE settled[x]]
               /\ queue' = (queue \ {e}) \cup
                    {<<lab + RedCost(wt, d, v, z), src, z>> :
                       z \in {y \in Adj(wt, v) \ (DOMAIN settled \cup {v}) : lab + RedCost(wt, d, v, y) < K}}
  /\ UNCHANGED <<wt, d, E, H, tg, pc>>

Finish == /\ pc = "run" /\ queue = {} /\ pc' = "done" /\ UNCHANGED <<wt, d, E, H, tg, queue, settled>>
(* the implementation stops as soon as every destination of the class is settled *)
EarlyStop == /\ pc = "run" /\ Targets \subseteq DOMAIN settled /\ pc' = "done"
             /\ UNCHANGED <<wt, d, E, H, tg, queue, settled>>
Done == pc = "done" /\ UNCHANGED vars
Next == Step \/ Finish \/ EarlyStop \/ Done
Spec == Init /\ [][Next]_vars

(* ------------------------------ properties ------------------------------ *)
MinLabel(v) == SetMin({K - Rho(Y) + RedDist(d, Y, v) : Y \in Cands} \cup {K})

(* Labels are final when a vertex is settled (label-setting), at every step. *)
LabelsExact == \A v \in DOMAIN settled : settled[v][1] = MinLabel(v) /\ settled[v][1] < K

(* At the end: a destination is settled iff the RFC 8102 condition has a solution, *)
(* and the endpoint reported is a valid one of maximum margin.                      *)
Correct ==
  pc = "done" =>
    \A D \in Targets :
      /\ (D \in DOMAIN settled) <=> (\E Y \in Cands : SuffixOK(d, Y, D, H))
      /\ D \in DOMAIN settled =>
           LET Y == settled[D][2] IN
             /\ Y \in Cands /\ SuffixOK(d, Y, D, H)
             /\ K - settled[D][1] = SuffixMargin(d, Y, D, H)
             /\ \A Y2 \in Cands : SuffixMargin(d, Y2, D, H) <= SuffixMargin(d, Y, D, H)

(* Non-vacuity probes: TLC must REFUTE these (see the .cfg files). *)
NeverProtects == ~(pc = "done" /\ \E D \in Targets : D \in DOMAIN settled)
NeverFails    == ~(pc = "done" /\ \E D \in Targets : D \notin DOMAIN settled)
NeverTies     == Cardinality(H) = 1
=============================================================================

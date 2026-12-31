------------------------------ MODULE RankTwo ------------------------------
(***************************************************************************)
(* Rank-2 search (Theorem 12, pseudocode B.8): the best link-protecting    *)
(* LFA of every destination from one search in which a vertex is expanded  *)
(* at most twice.  Queue order (label, neighbour, vertex) as implemented.  *)
(***************************************************************************)
EXTENDS LFADefs, Sequences
VARIABLES wt, d, queue, recs, expansions, pc
vars == <<wt, d, queue, recs, expansions, pc>>

NB == Nbrs(wt)
C  == SetMax({Rad(d, i) : i \in NB})

Init ==
  /\ wt \in Weights
  /\ Canon(wt)
  /\ d = Dist(wt)
  /\ Connected(d)
  /\ queue = {<<C - Rad(d, i), i, i>> : i \in {j \in NB : C - Rad(d, j) < C}}     \* <<label, neighbour, vertex>>
  /\ recs = [v \in Nodes |-> <<>>]                 \* up to two <<label, neighbour>> pairs per vertex
  /\ expansions = [v \in Nodes |-> 0]
  /\ pc = "run"

Before(a, b) ==
  \/ a[1] < b[1]
  \/ a[1] = b[1] /\ a[2] < b[2]
  \/ a[1] = b[1] /\ a[2] = b[2] /\ a[3] <= b[3]
First == CHOOSE e \in queue : \A f \in queue : Before(e, f)
Holds(v, i) == \E j \in 1..Len(recs[v]) : recs[v][j][2] = i
Full(v) == Len(recs[v]) >= 2

Step ==
  /\ pc = "run" /\ queue # {}
  /\ LET lab == First[1]  i == First[2]  v == First[3] IN
     IF Holds(v, i) \/ Full(v)
     THEN queue' = queue \ {First} /\ UNCHANGED <<recs, expansions>>
     ELSE /\ recs' = [recs EXCEPT ![v] = Append(@, <<lab, i>>)]
          /\ expansions' = [expansions EXCEPT ![v] = @ + 1]
          /\ queue' = (queue \ {First}) \cup
               {<<lab + RedCost(wt, d, v, z), i, z>> :
                  z \in {y \in Adj(wt, v) : ~Holds(y, i) /\ ~Full(y) /\ lab + RedCost(wt, d, v, y) < C}}
  /\ UNCHANGED <<wt, d, pc>>

Finish == pc = "run" /\ queue = {} /\ pc' = "done" /\ UNCHANGED <<wt, d, queue, recs, expansions>>
Done == pc = "done" /\ UNCHANGED vars
Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars

(* ------------------------------ properties ------------------------------ *)
AtMostTwoExpansions == \A v \in Nodes : expansions[v] <= 2

(* Specification: the loop-free neighbour other than E with the largest slack, ties to the smaller id. *)
Alts(E, D)  == {i \in NB \ {E} : LoopFree(d, i, D)}
IsBest(E, D, i) == i \in Alts(E, D) /\ \A j \in Alts(E, D) :
                     Slack(d, j, D) < Slack(d, i, D) \/ (Slack(d, j, D) = Slack(d, i, D) /\ i <= j)
(* Result of the search: the first recorded neighbour different from E. *)
Picks(E, D) == {j \in 1..Len(recs[D]) : recs[D][j][2] # E}
BestCorrect ==
  pc = "done" =>
    \A D \in Nodes \ {S} : \A E \in NH(wt, d, D) :
      IF Picks(E, D) = {}
      THEN Alts(E, D) = {}
      ELSE LET j == SetMin(Picks(E, D)) IN
             /\ IsBest(E, D, recs[D][j][2])
             /\ C - recs[D][j][1] = Slack(d, recs[D][j][2], D)
=============================================================================

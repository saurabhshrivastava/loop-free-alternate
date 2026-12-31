---------------------------- MODULE GroupedSweep ----------------------------
(***************************************************************************)
(* Algorithm 1 (grouped sweep, Theorem 10, pseudocode B.3): all slack rows *)
(* of the neighbours of S in one search.  The queue order (label, h(v), v) *)
(* is modelled exactly.  Checked against RFC 5286 Inequality 1.            *)
(***************************************************************************)
EXTENDS LFADefs
VARIABLES wt, d, pend, queue, settledM, out, groups, dup, pc
vars == <<wt, d, pend, queue, settledM, out, groups, dup, pc>>

NB == Nbrs(wt)
h(v) == d[S][v]

Init ==
  /\ wt \in Weights
  /\ Canon(wt)
  /\ d = Dist(wt)
  /\ Connected(d)
  /\ pend = {<<i, 0, i>> : i \in NB}                 \* <<vertex, label, neighbour>>
  /\ queue = {<<0, i>> : i \in NB}                   \* <<label, vertex>>
  /\ settledM = [v \in Nodes |-> {}]
  /\ out = {}                                        \* <<vertex, neighbour, slack>>
  /\ groups = {}
  /\ dup = FALSE
  /\ pc = "run"

Before(a, b) ==                                       \* lexicographic order on (label, h(v), v)
  \/ a[1] < b[1]
  \/ a[1] = b[1] /\ h(a[2]) < h(b[2])
  \/ a[1] = b[1] /\ h(a[2]) = h(b[2]) /\ a[2] <= b[2]
First == CHOOSE e \in queue : \A f \in queue : Before(e, f)

Step ==
  /\ pc = "run" /\ queue # {}
  /\ LET lab == First[1]
         v   == First[2]
         M   == {i \in NB : <<v, lab, i>> \in pend} \ settledM[v]
         rest == {t \in pend : ~(t[1] = v /\ t[2] = lab)}
         Pass(z) == {i \in M \ settledM[z] : Rad(d, i) > lab + RedCost(wt, d, v, z)}
     IN IF M = {}
        THEN /\ queue' = queue \ {First}
             /\ pend' = rest
             /\ UNCHANGED <<settledM, out, groups, dup>>
        ELSE /\ settledM' = [settledM EXCEPT ![v] = @ \cup M]
             /\ out' = out \cup {<<v, i, Rad(d, i) - lab>> : i \in M}
             /\ dup' = (dup \/ <<v, lab>> \in groups)
             /\ groups' = groups \cup {<<v, lab>>}
             /\ pend' = rest \cup UNION {{<<z, lab + RedCost(wt, d, v, z), i>> : i \in Pass(z)} : z \in Adj(wt, v)}
             /\ queue' = (queue \ {First}) \cup
                         {<<lab + RedCost(wt, d, v, z), z>> : z \in {y \in Adj(wt, v) : Pass(y) # {}}}
  /\ UNCHANGED <<wt, d, pc>>

Finish == pc = "run" /\ queue = {} /\ pc' = "done" /\ UNCHANGED <<wt, d, pend, queue, settledM, out, groups, dup>>
Done == pc = "done" /\ UNCHANGED vars
Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars

(* ------------------------------ properties ------------------------------ *)
(* Every slack written is the true slack and is positive, at every step. *)
SlackExact == \A t \in out : t[3] = Slack(d, t[2], t[1]) /\ t[3] > 0
(* A (vertex, label) group is produced at most once: the basis of the scan bound. *)
NoRepeatedGroup == ~dup
GroupBound == \A v \in Nodes :
  Cardinality({g \in groups : g[1] = v}) <= Min2(Cardinality(NB), 2 * MaxW)
(* At the end the groups hold exactly the loop-free neighbours of every vertex (RFC 5286, Ineq. 1). *)
RowsCorrect ==
  pc = "done" =>
    \A v \in Nodes : \A i \in NB :
      /\ (i \in settledM[v]) <=> LoopFree(d, i, v)
      /\ (i \in settledM[v]) => <<v, i, Slack(d, i, v)>> \in out
=============================================================================

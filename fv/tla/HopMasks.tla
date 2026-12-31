------------------------------ MODULE HopMasks ------------------------------
(***************************************************************************)
(* Hop-count networks (Theorem 8, pseudocode B.7): one BFS and two passes  *)
(* give the next hops, the loop-free neighbours and the node-protecting    *)
(* neighbours of every destination.  The passes are functions of the       *)
(* graph, so the check is an invariant of the initial states.  Use MaxW=1. *)
(***************************************************************************)
EXTENDS LFADefs
VARIABLES wt, d
vars == <<wt, d>>
ASSUME MaxW = 1

NB == Nbrs(wt)
h(v) == d[S][v]                                     \* BFS level
Up(v)   == {u \in Adj(wt, v) : h(u) = h(v) - 1}     \* BFS parents
Side(v) == {u \in Adj(wt, v) : h(u) = h(v)}         \* same-level neighbours

RECURSIVE M0(_), M1(_)
M0(v) == IF h(v) = 0 THEN {} ELSE IF h(v) = 1 THEN {v} ELSE (UNION {M0(u) : u \in Up(v)})        \* pass 1
M1(v) == IF h(v) = 0 THEN {}
         ELSE M0(v) \cup (UNION {M0(u) : u \in Side(v)}) \cup (UNION {M1(u) : u \in Up(v)})      \* pass 2

Init == wt \in Weights /\ Canon(wt) /\ d = Dist(wt) /\ Connected(d)
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

PassesCorrect ==
  \A D \in Nodes \ {S} :
    /\ M0(D) = NH(wt, d, D)                                                  \* primary next hops
    /\ M1(D) = {i \in NB : LoopFree(d, i, D)}                                \* RFC 5286 Inequality 1
    /\ \A E \in NH(wt, d, D) :
         D # E => (M0(D) \cup (M1(D) \ Adj(wt, E))) \ {E}
                    = {i \in NB \ {E} : NodeProt(d, i, E, D)}                \* RFC 5286 Inequality 3

(* Theorem 8 itself: loop-free <=> d(N,D) <= h(D);  downstream <=> N is a next hop. *)
LevelCharacterisation ==
  \A D \in Nodes \ {S} : \A i \in NB :
    /\ LoopFree(d, i, D) <=> d[i][D] <= h(D)
    /\ Downstream(d, i, D) <=> i \in NH(wt, d, D)
=============================================================================

(* Existence.v -- the hypotheses of LFA.v are satisfiable: every strongly connected network with    *)
(* positive integer costs has a shortest-walk distance function.  This file (and only this file)    *)
(* uses classical logic and a choice principle, to pick the least element of a set of naturals.     *)
From Coq Require Import ZArith Lia Classical ClassicalEpsilon Wf_nat.
From LFA Require Import LFA.
Local Open Scope Z_scope.

Section Existence.
  Variable V : Type.
  Variable edge : V -> V -> Z -> Prop.
  Hypothesis edge_pos : forall u v c, edge u v c -> 0 < c.
  Hypothesis connected : forall u v, exists x, walk V edge u v x.

  Lemma least_walk : forall u v,
      exists m, walk V edge u v m /\ forall x, walk V edge u v x -> m <= x.
  Proof.
    intros u v.
    set (P := fun n : nat => walk V edge u v (Z.of_nat n)).
    assert (Hex : exists n, P n).
    { destruct (connected u v) as [x Hx]. exists (Z.to_nat x). unfold P.
      rewrite Z2Nat.id; [exact Hx | exact (walk_nonneg V edge edge_pos _ _ _ Hx)]. }
    destruct (dec_inh_nat_subset_has_unique_least_element P (fun n => classic (P n)) Hex)
      as [n [[Hn Hmin] _]].
    exists (Z.of_nat n). split; [exact Hn|].
    intros x Hx. pose proof (walk_nonneg V edge edge_pos _ _ _ Hx) as Hnn.
    assert (HP : P (Z.to_nat x)) by (unfold P; rewrite Z2Nat.id; auto).
    pose proof (Hmin _ HP). lia.
  Qed.

  Theorem distance_exists : exists d : V -> V -> Z,
      (forall u v, walk V edge u v (d u v)) /\ (forall u v x, walk V edge u v x -> d u v <= x).
  Proof.
    exists (fun u v => proj1_sig (constructive_indefinite_description _ (least_walk u v))).
    split; intros u v;
      destruct (constructive_indefinite_description _ (least_walk u v)) as [m [Hm Hmin]];
      simpl; auto.
  Qed.
End Existence.

Print Assumptions distance_exists.

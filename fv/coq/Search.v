(* ========================================================================================== *)
(*  Search.v  --  truncated label-setting search (Dijkstra) over a totally ordered key set.    *)
(*                                                                                              *)
(*  Machine-checked with Coq 8.18 (no axioms).  The search is modelled as a transition system  *)
(*  with a queue of (key, vertex) entries and lazy deletion, exactly the discipline of a       *)
(*  binary-heap implementation:                                                                *)
(*     settle : remove a minimal entry (k, v) whose vertex is not settled, record k for v and  *)
(*              insert the live successors;                                                    *)
(*     drop   : discard entries whose vertex is already settled.                               *)
(*  Theorems:                                                                                   *)
(*     settled_optimal : in every reachable state, a settled vertex carries the minimum key    *)
(*                       over all seeded walks ending there (so stopping early is safe);       *)
(*     search_complete : when the queue is empty, every vertex that has a live key is settled. *)
(*  "live" is the truncation: keys that are not live are never inserted.                       *)
(* ========================================================================================== *)
From Coq Require Import ZArith Lia List.
Local Open Scope Z_scope.

Section Search.
  Variable V : Type.
  Hypothesis V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Key : Type.
  Variable kle : Key -> Key -> Prop.
  Hypothesis kle_trans : forall a b c, kle a b -> kle b c -> kle a c.
  Hypothesis kle_total : forall a b, kle a b \/ kle b a.

  Variable seed : V -> Key -> Prop.                 (* initial entries *)
  Variable step : V -> Key -> V -> Key -> Prop.     (* step u k v k' : key k at u extends to k' at v *)
  Variable live : V -> Key -> Prop.                 (* below the truncation radius *)

  Hypothesis step_infl : forall u k v k', step u k v k' -> kle k k'.
  Hypothesis step_mono : forall u k v k' j,
      step u k v k' -> kle j k -> exists j', step u j v j' /\ kle j' k'.
  Hypothesis live_down : forall v j k, kle j k -> live v k -> live v j.
  Hypothesis live_back : forall u k v k', step u k v k' -> live v k' -> live u k.

  (* keys of all seeded walks *)
  Inductive reach : V -> Key -> Prop :=
  | reach_seed : forall v k, seed v k -> reach v k
  | reach_step : forall u k v k', reach u k -> step u k v k' -> reach v k'.

  Definition optimal (v : V) (k : Key) : Prop :=
    reach v k /\ live v k /\ forall j, reach v j -> kle k j.

  Record state : Type := mkState { lab : V -> option Key; inq : Key -> V -> Prop }.

  Record Inv (s : state) : Prop := mkInv {
    inv_lab  : forall v k, lab s v = Some k -> optimal v k;
    inv_q    : forall k v, inq s k v -> reach v k /\ live v k;
    inv_out  : forall u k v k', lab s u = Some k -> step u k v k' -> live v k' ->
                 (exists j, lab s v = Some j) \/ (exists j, inq s j v /\ kle j k');
    inv_seed : forall v k, seed v k -> live v k ->
                 (exists j, lab s v = Some j) \/ (exists j, inq s j v /\ kle j k) }.
  Arguments inv_lab {s} _ _ _ _.
  Arguments inv_q {s} _ _ _ _.
  Arguments inv_out {s} _ _ _ _ _ _ _ _.
  Arguments inv_seed {s} _ _ _ _ _.

  (* Every live key of a seeded walk is bounded below by a settled key at the same vertex or by
     some queue entry. *)
  Lemma frontier : forall s, Inv s -> forall w k, reach w k -> live w k ->
      (exists j, lab s w = Some j /\ kle j k) \/ (exists j z, inq s j z /\ kle j k).
  Proof.
    intros s I w k Hr. induction Hr as [v k Hs | u k v k' Hr IH Hst]; intros Hl.
    - destruct (inv_seed I _ _ Hs Hl) as [[j Hj] | [j [Hq Hle]]].
      + left. exists j. split; [exact Hj|].
        destruct (inv_lab I _ _ Hj) as (_ & _ & Hmin). apply Hmin. apply reach_seed, Hs.
      + right. exists j, v. auto.
    - pose proof (live_back _ _ _ _ Hst Hl) as Hl0.
      destruct (IH Hl0) as [[j [Hj Hle]] | [j [z [Hq Hle]]]].
      + destruct (step_mono _ _ _ _ _ Hst Hle) as [j' [Hs' Hle']].
        pose proof (live_down _ _ _ Hle' Hl) as Hl'.
        destruct (inv_out I _ _ _ _ Hj Hs' Hl') as [[i Hi] | [i [Hq Hle2]]].
        * left. exists i. split; [exact Hi|].
          destruct (inv_lab I _ _ Hi) as (_ & _ & Hmin). apply Hmin. eapply reach_step; eauto.
        * right. exists i, v. split; [exact Hq|]. eapply kle_trans; eauto.
      + right. exists j, z. split; [exact Hq|]. eapply kle_trans; [exact Hle|]. eapply step_infl; eauto.
  Qed.

  (* transitions *)
  Definition settle (s s' : state) : Prop :=
    exists k v,
      inq s k v /\ (forall j z, inq s j z -> kle k j) /\ lab s v = None /\
      lab s' v = Some k /\ (forall z, z <> v -> lab s' z = lab s z) /\
      (forall j z, inq s' j z -> inq s j z \/ (step v k z j /\ live z j)) /\
      (forall j z, inq s j z -> z <> v -> inq s' j z) /\
      (forall z j, step v k z j -> live z j ->
          (exists i, lab s' z = Some i) \/ (exists i, inq s' i z /\ kle i j)).

  Definition drop (s s' : state) : Prop :=
    (forall z, lab s' z = lab s z) /\
    (forall j z, inq s' j z -> inq s j z) /\
    (forall j z, inq s j z -> lab s z = None -> inq s' j z).

  Definition init (s : state) : Prop :=
    (forall v, lab s v = None) /\
    (forall k v, inq s k v -> seed v k /\ live v k) /\
    (forall v k, seed v k -> live v k -> exists j, inq s j v /\ kle j k).

  Inductive run : state -> Prop :=
  | run_init   : forall s, init s -> run s
  | run_settle : forall s s', run s -> settle s s' -> run s'
  | run_drop   : forall s s', run s -> drop s s' -> run s'.

  Lemma init_inv : forall s, init s -> Inv s.
  Proof.
    intros s (Hl & Hq & Hs). constructor.
    - intros v k E. rewrite Hl in E. discriminate.
    - intros k v Hin. destruct (Hq _ _ Hin). split; [apply reach_seed|]; assumption.
    - intros u k v k' E. rewrite Hl in E. discriminate.
    - intros v k Hsd Hlv. right. apply Hs; assumption.
  Qed.

  Lemma settle_inv : forall s s', Inv s -> settle s s' -> Inv s'.
  Proof.
    intros s s' I (k & v & Hin & Hmin & Hnone & Hnew & Hsame & Hq' & Hkeep & Hpush).
    destruct (inv_q I _ _ Hin) as [Hrv Hlv].
    assert (Hopt : optimal v k).
    { split; [exact Hrv|]. split; [exact Hlv|]. intros j Hj.
      destruct (kle_total k j) as [|Hjk]; [assumption|].
      pose proof (live_down _ _ _ Hjk Hlv) as Hlj.
      destruct (frontier _ I _ _ Hj Hlj) as [[i [Hi _]] | [i [z [Hi Hle]]]].
      - rewrite Hnone in Hi. discriminate.
      - eapply kle_trans; [apply (Hmin _ _ Hi) | exact Hle]. }
    assert (Hmono : forall z, (exists i, lab s z = Some i) -> exists i, lab s' z = Some i).
    { intros z [i Hi]. destruct (V_eq_dec z v) as [->|Hne].
      - exists k. exact Hnew.
      - exists i. rewrite (Hsame _ Hne). exact Hi. }
    assert (Hcarry : forall z j, (exists i, lab s z = Some i) \/ (exists i, inq s i z /\ kle i j) ->
                                 (exists i, lab s' z = Some i) \/ (exists i, inq s' i z /\ kle i j)).
    { intros z j [Hz | [i [Hi Hle]]].
      - left. apply Hmono, Hz.
      - destruct (V_eq_dec z v) as [->|Hne].
        + left. exists k. exact Hnew.
        + right. exists i. split; [apply Hkeep; assumption | exact Hle]. }
    constructor.
    - intros z k0 E. destruct (V_eq_dec z v) as [->|Hne].
      + rewrite Hnew in E. injection E as <-. exact Hopt.
      + rewrite (Hsame _ Hne) in E. apply (inv_lab I _ _ E).
    - intros j z Hj. destruct (Hq' _ _ Hj) as [Hold | [Hst Hlz]].
      + apply (inv_q I _ _ Hold).
      + split; [eapply reach_step; eauto | exact Hlz].
    - intros u k0 z j E Hst Hlz. destruct (V_eq_dec u v) as [->|Hne].
      + rewrite Hnew in E. injection E as <-. apply Hpush; assumption.
      + rewrite (Hsame _ Hne) in E. apply Hcarry. eapply (inv_out I); eauto.
    - intros z j Hsd Hlz. apply Hcarry. apply (inv_seed I); assumption.
  Qed.

  Lemma drop_inv : forall s s', Inv s -> drop s s' -> Inv s'.
  Proof.
    intros s s' I (Hl & Hsub & Hkeep).
    assert (Hcarry : forall z j, (exists i, lab s z = Some i) \/ (exists i, inq s i z /\ kle i j) ->
                                 (exists i, lab s' z = Some i) \/ (exists i, inq s' i z /\ kle i j)).
    { intros z j [[i Hi] | [i [Hi Hle]]].
      - left. exists i. rewrite Hl. exact Hi.
      - destruct (lab s z) as [i0|] eqn:E.
        + left. exists i0. rewrite Hl. exact E.
        + right. exists i. split; [apply Hkeep; assumption | exact Hle]. }
    constructor.
    - intros z k E. rewrite Hl in E. apply (inv_lab I _ _ E).
    - intros j z Hj. apply (inv_q I), Hsub, Hj.
    - intros u k z j E Hst Hlz. rewrite Hl in E. apply Hcarry. eapply (inv_out I); eauto.
    - intros z j Hsd Hlz. apply Hcarry. apply (inv_seed I); assumption.
  Qed.

  Theorem run_inv : forall s, run s -> Inv s.
  Proof.
    intros s Hr. induction Hr.
    - apply init_inv; assumption.
    - eapply settle_inv; eauto.
    - eapply drop_inv; eauto.
  Qed.

  (* Settled keys are optimal at every moment of the run: stopping early is safe. *)
  Theorem settled_optimal : forall s v k, run s -> lab s v = Some k -> optimal v k.
  Proof. intros s v k Hr E. exact (inv_lab (run_inv _ Hr) _ _ E). Qed.

  (* When the queue is empty, every vertex that has a live key is settled. *)
  Theorem search_complete : forall s, run s -> (forall k v, ~ inq s k v) ->
      forall w k, reach w k -> live w k -> exists j, lab s w = Some j /\ kle j k.
  Proof.
    intros s Hr Hempty w k Hw Hl.
    destruct (frontier _ (run_inv _ Hr) _ _ Hw Hl) as [H | [j [z [Hq _]]]]; [exact H|].
    exfalso. exact (Hempty _ _ Hq).
  Qed.
End Search.

Arguments lab {V Key} _ _.
Arguments inq {V Key} _ _ _.

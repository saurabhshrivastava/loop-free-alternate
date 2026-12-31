(* ========================================================================================== *)
(*  LFA.v  --  the slack calculus and the two truncated searches, for networks of any size.    *)
(*                                                                                              *)
(*  Machine-checked with Coq 8.18, no axioms (see `Print Assumptions` at the end).             *)
(*  Setting: a set V of routers, links `edge u v c` with positive integer cost c, and a        *)
(*  function d that IS the shortest-walk distance (hypotheses d_walk, d_min; the network is    *)
(*  strongly connected).  Everything else is proved from these.                                *)
(*                                                                                              *)
(*  Part A  distances form a quasi-metric; slack, reduced distance, descent identity,          *)
(*          three balls, ball theorem (any list of protected routers).                         *)
(*  Part B  undirected networks: the RFC 5286 / 7490 / 8102 sets read from slack rows,         *)
(*          exactly the arithmetic of `slack_pipeline` in code/lfa_reference.py.               *)
(*  Part C  the slack rows are what a truncated search per neighbour settles (Search.v).       *)
(*  Part D  the union-of-balls search returns, for a destination of a failure class, the       *)
(*          node-protecting remote LFA of largest margin (smallest id on ties), or nothing     *)
(*          exactly when no candidate satisfies the RFC 8102 suffix condition.                 *)
(* ========================================================================================== *)
From Coq Require Import ZArith Lia List.
From LFA Require Import Search.
Import ListNotations.
Local Open Scope Z_scope.

Section Network.
  Variable V : Type.
  Hypothesis V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable edge : V -> V -> Z -> Prop.
  Hypothesis edge_pos : forall u v c, edge u v c -> 0 < c.

  Inductive walk (u : V) : V -> Z -> Prop :=
  | walk_nil : walk u u 0
  | walk_snoc : forall v w x c, walk u v x -> edge v w c -> walk u w (x + c).

  Lemma walk_nonneg : forall u v x, walk u v x -> 0 <= x.
  Proof.
    intros u v x H. induction H as [| m w x c Hm IH He]; [lia|].
    pose proof (edge_pos _ _ _ He). lia.
  Qed.

  Lemma walk_app : forall u v w x y, walk u v x -> walk v w y -> walk u w (x + y).
  Proof.
    intros u v w x y Huv Hvw. induction Hvw as [| m w' y' c Hm IH He].
    - replace (x + 0) with x by lia. exact Huv.
    - replace (x + (y' + c)) with (x + y' + c) by lia. eapply walk_snoc; eauto.
  Qed.

  Lemma walk_edge : forall u v c, edge u v c -> walk u v c.
  Proof.
    intros u v c H. replace c with (0 + c) by lia. eapply walk_snoc; [apply walk_nil | exact H].
  Qed.

  Lemma walk_first : forall u v x, walk u v x ->
      (u = v /\ x = 0) \/ exists n c y, edge u n c /\ walk n v y /\ x = c + y.
  Proof.
    intros u v x H. induction H as [| m w x c Hm IH He].
    - left. auto.
    - right. destruct IH as [[Hum Hx] | (n & c0 & y & He0 & Hw & Hx)].
      + subst m. exists w, c, 0. repeat split; [exact He | apply walk_nil | lia].
      + exists n, c0, (y + c). repeat split; [exact He0 | eapply walk_snoc; eauto | lia].
  Qed.

  Lemma walk_pos : forall u v x, walk u v x -> u = v \/ 0 < x.
  Proof.
    intros u v x H. induction H as [| m w x c Hm IH He]; [left; reflexivity|].
    right. pose proof (walk_nonneg _ _ _ Hm). pose proof (edge_pos _ _ _ He). lia.
  Qed.

  (* d is the shortest-walk distance *)
  Variable d : V -> V -> Z.
  Hypothesis d_walk : forall u v, walk u v (d u v).
  Hypothesis d_min : forall u v x, walk u v x -> d u v <= x.

  Lemma d_nonneg : forall u v, 0 <= d u v.
  Proof. intros. exact (walk_nonneg _ _ _ (d_walk u v)). Qed.

  Lemma d_refl : forall u, d u u = 0.
  Proof. intros u. pose proof (d_min _ _ _ (walk_nil u)). pose proof (d_nonneg u u). lia. Qed.

  Lemma d_tri : forall u v w, d u w <= d u v + d v w.
  Proof. intros. apply d_min. eapply walk_app; apply d_walk. Qed.

  Lemma d_edge : forall u v c, edge u v c -> d u v <= c.
  Proof. intros u v c H. apply d_min, walk_edge, H. Qed.

  Lemma d_pos : forall u v, u <> v -> 0 < d u v.
  Proof. intros u v H. destruct (walk_pos _ _ _ (d_walk u v)); [contradiction | assumption]. Qed.

  (* ------------------------------ Part A: the slack calculus ------------------------------ *)
  Variable S : V.
  Definition h (v : V) : Z := d S v.
  Definition g (v : V) : Z := d v S.
  Definition R (X : V) : Z := g X + h X.
  Definition sla (F a v : V) : Z := d a F + d F v - d a v.          (* sigma_F(a, v) *)
  Definition dr (X v : V) : Z := d X v + h X - h v.                 (* reduced distance d' *)
  Definition onsp (A D : V) : Prop := h A + d A D = h D.            (* A on a shortest S-D path *)

  Lemma sla_nonneg : forall F a v, 0 <= sla F a v.
  Proof. intros. unfold sla. pose proof (d_tri a F v). lia. Qed.

  (* slack is zero exactly when F lies on a shortest walk from a to v *)
  Lemma sla_zero_iff : forall F a v,
      sla F a v = 0 <-> exists x y, walk a F x /\ walk F v y /\ x + y = d a v.
  Proof.
    intros F a v. unfold sla. split.
    - intro H0. exists (d a F), (d F v). repeat split; try apply d_walk. lia.
    - intros (x & y & Hx & Hy & Hxy).
      pose proof (d_min _ _ _ Hx). pose proof (d_min _ _ _ Hy). pose proof (d_tri a F v). lia.
  Qed.

  Lemma slackball : forall X v, sla S X v = R X - dr X v.           (* equation (1) *)
  Proof. intros. unfold sla, R, dr, g, h. lia. Qed.

  Lemma dr_nonneg : forall X v, 0 <= dr X v.
  Proof. intros. unfold dr, h. pose proof (d_tri S X v). lia. Qed.

  Lemma dr_refl : forall X, dr X X = 0.
  Proof. intros. unfold dr. rewrite d_refl. lia. Qed.

  Lemma dr_tri : forall X v w, dr X w <= dr X v + dr v w.
  Proof. intros. unfold dr. pose proof (d_tri X v w). lia. Qed.

  Lemma wred_nonneg : forall u v c, edge u v c -> 0 <= c + h u - h v.     (* reduced link cost *)
  Proof. intros u v c H. unfold h. pose proof (d_tri S u v). pose proof (d_edge _ _ _ H). lia. Qed.

  Lemma descent : forall A D X, onsp A D ->                          (* Lemma 2 *)
      sla A X D = dr X A - dr X D /\ sla A X D = sla S X D - sla S X A.
  Proof. intros A D X H. unfold onsp, sla, dr, h in *. lia. Qed.

  (* Proposition 1: the three balls *)
  Lemma ball_downstream : forall N D, d N D < h D <-> dr N D < h N.
  Proof. intros. unfold dr. lia. Qed.
  Lemma ball_loopfree : forall N D, d N D < d N S + d S D <-> dr N D < R N.
  Proof. intros. unfold dr, R, g, h. lia. Qed.
  Lemma ball_nodeprot : forall N E D, onsp E D -> (d N D < d N E + d E D <-> dr N D < dr N E).
  Proof. intros N E D H. unfold onsp, dr, h in *. lia. Qed.
  Lemma ball_nested : forall N E, dr N E <= R N.
  Proof. intros. unfold dr, R, g, h. pose proof (d_tri N S E). lia. Qed.

  Definition min_over (f : V -> Z) (H : list V) (r : Z) : Prop :=
    (exists A, In A H /\ f A = r) /\ forall A, In A H -> r <= f A.
  Definition max_over (f : V -> Z) (H : list V) (r : Z) : Prop :=
    (exists A, In A H /\ f A = r) /\ forall A, In A H -> f A <= r.

  Lemma min_over_unique : forall f H a b, min_over f H a -> min_over f H b -> a = b.
  Proof.
    intros f H a b [[A [HA EA]] Ha] [[B [HB EB]] Hb].
    pose proof (Ha _ HB). pose proof (Hb _ HA). lia.
  Qed.

  (* Theorem 3 (ball theorem), for an arbitrary list H of routers on shortest S-D paths *)
  Theorem ball_theorem : forall (H : list V) (D X : V) (rho : Z),
      (forall A, In A H -> onsp A D) -> min_over (dr X) H rho ->
      ((forall A, In A H -> 0 < sla A X D) <-> dr X D < rho) /\
      min_over (fun A => sla A X D) H (rho - dr X D).
  Proof.
    intros H D X rho Hon [[A0 [HA0 E0]] Hmin]. split; [split | split].
    - intro Hall. pose proof (Hall _ HA0). destruct (descent A0 D X (Hon _ HA0)) as [e _]. lia.
    - intros Hlt A HA. destruct (descent A D X (Hon _ HA)) as [e _]. pose proof (Hmin _ HA). lia.
    - exists A0. split; [exact HA0|]. destruct (descent A0 D X (Hon _ HA0)) as [e _]. cbv beta. lia.
    - intros A HA. destruct (descent A D X (Hon _ HA)) as [e _]. pose proof (Hmin _ HA). cbv beta. lia.
  Qed.

  Lemma monotone : forall A D X, onsp A D -> sla S X A <= sla S X D.   (* Corollary 4(a) *)
  Proof. intros A D X H. destruct (descent A D X H) as [_ e]. pose proof (sla_nonneg A X D). lia. Qed.

  Lemma decomposition : forall N v, d N v = g N + h v - sla S N v.     (* Proposition 5 *)
  Proof. intros. unfold sla, g, h. lia. Qed.

  (* The RFC conditions *)
  Definition nbr (N : V) : Prop := exists c, edge S N c.
  Definition primary (E D : V) : Prop := exists c, edge S E c /\ c + d E D = d S D.   (* E in nh(D) *)
  Definition loopfree (N D : V) : Prop := d N D < d N S + d S D.          (* RFC 5286 Inequality 1 *)
  Definition nodeprot (N E D : V) : Prop := d N D < d N E + d E D.        (* RFC 5286 Inequality 3 *)
  Definition extP (E Y : V) : Prop := exists N, nbr N /\ N <> E /\ d N Y < d N S + d S Y.   (* RFC 7490 *)
  Definition Qspace (E Y : V) : Prop := d Y E < d Y S + d S E.            (* RFC 7490 *)
  Definition npextP (E Y : V) : Prop := exists N, nbr N /\ N <> E /\ d N Y < d N E + d E Y. (* RFC 8102 *)
  Definition suffix (Y E' D : V) : Prop := d Y D < d Y E' + d E' D.       (* RFC 8102 2.3.2 *)

  Lemma primary_onsp : forall E D, primary E D -> onsp E D.
  Proof.
    intros E D (c & He & Hc). unfold onsp, h.
    pose proof (d_edge _ _ _ He). pose proof (d_tri S E D). lia.
  Qed.

  Lemma lfa_from_row : forall N D, loopfree N D <-> 0 < sla S N D.
  Proof. intros. unfold loopfree, sla. lia. Qed.

  (* node-protection margin of a local alternate = difference of two row entries *)
  Lemma np_margin : forall N E D, onsp E D -> d N E + d E D - d N D = sla S N D - sla S N E.
  Proof. intros N E D H. destruct (descent E D N H) as [_ e]. unfold sla in *. lia. Qed.

  Lemma np_in_row : forall N E D, onsp E D -> nodeprot N E D -> 0 < sla S N D.
  Proof.
    intros N E D H Hn. pose proof (np_margin N E D H). pose proof (sla_nonneg S N E).
    unfold nodeprot in Hn. lia.
  Qed.

  (* Theorem 6(d): the RFC 8102 inequality in slack form (directed networks too) *)
  Lemma np_ineq_slack : forall N E Y,
      d N Y < d N E + d E Y <-> sla S N Y - sla S N E > sla S E Y - R E.
  Proof. intros. unfold sla, R, g, h. lia. Qed.

  (* ... and it is enough to try the neighbours that are loop-free for Y (those in the row of Y) *)
  Theorem npextP_from_rows : forall E Y, Y <> S ->
      (npextP E Y <-> exists N, nbr N /\ N <> E /\ 0 < sla S N Y /\
                               sla S N Y - sla S N E > sla S E Y - R E).
  Proof.
    intros E Y HY. split.
    - intros (N & HN & HNE & Hlt).
      destruct (Z_lt_dec 0 (sla S N Y)) as [Hpos | Hz].
      + exists N. repeat split; auto. apply np_ineq_slack. exact Hlt.
      + pose proof (sla_nonneg S N Y) as Hnn.
        destruct (walk_first _ _ _ (d_walk S Y)) as [[HSY _] | (n & c & y & Hen & Hwn & Hx)].
        { exfalso. apply HY. symmetry. exact HSY. }
        pose proof (d_min _ _ _ Hwn) as Hny. pose proof (d_edge _ _ _ Hen) as HSn.
        pose proof (d_tri S n Y) as T1. pose proof (d_tri N S E) as T2. pose proof (d_tri S n E) as T3.
        pose proof (d_tri n E Y) as T4. pose proof (d_tri S E Y) as T5.
        pose proof (d_nonneg n S) as T6. pose proof (edge_pos _ _ _ Hen) as T7.
        unfold sla in Hz, Hnn.
        exists n. split; [exists c; exact Hen|].
        assert (HnE : n <> E).
        { intro e. subst n. lia. }
        split; [exact HnE|]. split.
        * unfold sla. lia.
        * apply np_ineq_slack. pose proof (d_tri n E Y). lia.
    - intros (N & HN & HNE & _ & Hs). exists N. repeat split; auto. apply np_ineq_slack. exact Hs.
  Qed.

  Lemma suffix_slack : forall Y E' D, suffix Y E' D <-> 0 < sla E' Y D.
  Proof. intros. unfold suffix, sla. lia. Qed.

  (* ------------------------- Part B: undirected networks (symmetric links) ---------------- *)
  Section Undirected.
    Hypothesis edge_sym : forall u v c, edge u v c -> edge v u c.

    Lemma walk_sym : forall u v x, walk u v x -> walk v u x.
    Proof.
      intros u v x H. induction H as [| m w x c Hm IH He]; [apply walk_nil|].
      replace (x + c) with (c + x) by lia.
      eapply walk_app; [apply walk_edge, edge_sym, He | exact IH].
    Qed.

    Lemma d_sym : forall u v, d u v = d v u.
    Proof.
      intros u v. pose proof (d_min _ _ _ (walk_sym _ _ _ (d_walk u v))).
      pose proof (d_min _ _ _ (walk_sym _ _ _ (d_walk v u))). lia.
    Qed.

    Lemma slack_bound : forall N v c, edge S N c -> 0 <= sla S N v <= 2 * c.   (* Proposition 5 *)
    Proof.
      intros N v c H. pose proof (sla_nonneg S N v). unfold sla in *.
      pose proof (d_tri S N v). pose proof (d_sym N S). pose proof (d_edge _ _ _ H). lia.
    Qed.

    (* nh(D) as the code computes it: adj[S][E] == h[E] and sig(E, D) == 2 * h[E] *)
    Theorem primary_from_row : forall E D c, edge S E c ->
        (c + d E D = h D <-> c = h E /\ sla S E D = 2 * h E).
    Proof.
      intros E D c H. unfold sla, h. pose proof (d_sym E S). pose proof (d_edge _ _ _ H).
      pose proof (d_tri S E D). lia.
    Qed.

    Theorem Q_from_row : forall E Y, Qspace E Y <-> 0 < sla S E Y.        (* Theorem 6(a) *)
    Proof. intros. unfold Qspace, sla. pose proof (d_sym Y E). pose proof (d_sym Y S). pose proof (d_sym S E). lia. Qed.

    Theorem extP_from_rows : forall E Y,                                  (* Theorem 6(b) *)
        extP E Y <-> exists N, nbr N /\ N <> E /\ 0 < sla S N Y.
    Proof.
      intros. unfold extP. split; intros (N & HN & HNE & Hx); exists N; repeat split; auto;
        unfold sla in *; lia.
    Qed.

    (* rho_Y as the code computes it: 2 * h[Y] - max over the primary next hops X of sig(X, Y) *)
    Lemma dr_from_row : forall X Y, dr Y X = 2 * h Y - sla S X Y.
    Proof. intros. unfold dr, sla, h. pose proof (d_sym X S). pose proof (d_sym X Y). lia. Qed.

    Theorem rho_from_rows : forall Y H M,
        max_over (fun X => sla S X Y) H M -> min_over (dr Y) H (2 * h Y - M).
    Proof.
      intros Y H M [[A [HA EA]] Hmax]. split.
      - exists A. split; [exact HA|]. rewrite dr_from_row. cbv beta in EA. lia.
      - intros B HB. rewrite dr_from_row. pose proof (Hmax _ HB) as Hb. cbv beta in Hb. lia.
    Qed.
  End Undirected.

  (* --------------- Part C: slack rows = truncated search from each neighbour --------------- *)
  (* One search on the product (router, neighbour): seed (N, N) with label 0, steps along      *)
  (* links with reduced cost, labels at or above R_N discarded.  The grouped sweep of the      *)
  (* paper is this search with equal labels at a router handled together.                      *)
  Definition PV : Type := (V * V)%type.
  Lemma PV_eq_dec : forall a b : PV, {a = b} + {a <> b}.
  Proof. decide equality. Qed.

  Definition rseed (p : PV) (x : Z) : Prop := nbr (snd p) /\ fst p = snd p /\ x = 0.
  Definition rstep (p : PV) (x : Z) (q : PV) (x' : Z) : Prop :=
    snd q = snd p /\ exists c, edge (fst p) (fst q) c /\ x' = x + (c + h (fst p) - h (fst q)).
  Definition rlive (p : PV) (x : Z) : Prop := x < R (snd p).
  Definition rreach := reach PV Z rseed rstep.
  Definition rrun := run PV Z Z.le rseed rstep rlive.

  Lemma rstep_infl : forall u k v k', rstep u k v k' -> k <= k'.
  Proof. intros u k v k' (_ & c & He & Hx). pose proof (wred_nonneg _ _ _ He). lia. Qed.
  Lemma rstep_mono : forall u k v k' j, rstep u k v k' -> j <= k -> exists j', rstep u j v j' /\ j' <= k'.
  Proof.
    intros u k v k' j (Hs & c & He & Hx) Hle. exists (j + (c + h (fst u) - h (fst v))). split; [|lia].
    split; [exact Hs|]. exists c. auto.
  Qed.
  Lemma rlive_down : forall v j k, j <= k -> rlive v k -> rlive v j.
  Proof. unfold rlive. intros. lia. Qed.
  Lemma rlive_back : forall u k v k', rstep u k v k' -> rlive v k' -> rlive u k.
  Proof.
    unfold rlive. intros u k v k' Hst Hl. pose proof (rstep_infl _ _ _ _ Hst).
    destruct Hst as (Hs & _). rewrite Hs in Hl. lia.
  Qed.

  Lemma rreach_walk : forall N v y, nbr N -> walk N v y -> rreach (v, N) (y + h N - h v).
  Proof.
    intros N v y HN Hw. induction Hw as [| m w y c Hm IH He].
    - replace (0 + h N - h N) with 0 by lia. apply reach_seed. repeat split; auto.
    - eapply reach_step; [exact IH|]. split; [reflexivity|]. exists c. simpl. split; [exact He | lia].
  Qed.

  Lemma rreach_inv : forall p x, rreach p x ->
      nbr (snd p) /\ exists y, walk (snd p) (fst p) y /\ x = y + h (snd p) - h (fst p).
  Proof.
    intros p x Hr. induction Hr as [p x (HN & Hp & Hx) | p x q x' Hr IH (Hs & c & He & Hx)].
    - split; [exact HN|]. exists 0. rewrite Hp. split; [apply walk_nil | lia].
    - destruct IH as (HN & y & Hw & Hy). rewrite Hs. split; [exact HN|].
      exists (y + c). split; [eapply walk_snoc; eauto | lia].
  Qed.

  Theorem rows_found : forall s v N x, rrun s -> lab s (v, N) = Some x ->
      nbr N /\ x = dr N v /\ sla S N v = R N - x /\ 0 < sla S N v.
  Proof.
    intros s v N x Hrun Hlab.
    destruct (settled_optimal PV PV_eq_dec Z Z.le Z.le_trans Z.le_ge_cases rseed rstep rlive
                rstep_infl rstep_mono rlive_down rlive_back s (v, N) x Hrun Hlab) as (Hr & Hl & Hmin).
    destruct (rreach_inv _ _ Hr) as (HN & y & Hw & Hy). simpl in *.
    pose proof (d_min _ _ _ Hw) as Hd.
    pose proof (Hmin _ (rreach_walk N v (d N v) HN (d_walk N v))) as Hle.
    assert (Hx : x = dr N v) by (unfold dr; lia).
    unfold rlive in Hl. simpl in Hl. rewrite slackball. repeat split; auto; lia.
  Qed.

  Theorem rows_none : forall s v N, rrun s -> (forall k p, ~ inq s k p) ->
      lab s (v, N) = None -> nbr N -> sla S N v = 0.
  Proof.
    intros s v N Hrun Hempty Hnone HN.
    pose proof (sla_nonneg S N v) as Hnn. rewrite slackball in *.
    destruct (Z_lt_dec (dr N v) (R N)) as [Hlt | Hge]; [|lia].
    exfalso.
    destruct (search_complete PV PV_eq_dec Z Z.le Z.le_trans Z.le_ge_cases rseed rstep rlive
                rstep_infl rstep_mono rlive_down rlive_back s Hrun Hempty (v, N) (dr N v)
                (rreach_walk N v (d N v) HN (d_walk N v)) Hlt) as (j & Hj & _).
    rewrite Hnone in Hj. discriminate.
  Qed.

  (* ------------------- Part D: the union-of-balls search (Theorem 11) ---------------------- *)
  Section UnionOfBalls.
    Variable id : V -> Z.                 (* router identifiers, used to break ties *)
    Variable cand : V -> Prop.            (* the node-protecting PQ nodes of the failed next hop *)
    Variable rho : V -> Z.                (* radius of each candidate *)
    Variable K : Z.                       (* truncation radius *)
    Variable H : list V.                  (* the primary next hops of the failure class *)
    Hypothesis rho_min : forall Y, cand Y -> min_over (dr Y) H (rho Y).

    Definition UKey : Type := (Z * Z)%type.                       (* (label, id of the source) *)
    Definition ukle (a b : UKey) : Prop := fst a < fst b \/ (fst a = fst b /\ snd a <= snd b).
    Definition useed (v : V) (k : UKey) : Prop := cand v /\ k = (K - rho v, id v).
    Definition ustep (u : V) (k : UKey) (v : V) (k' : UKey) : Prop :=
      exists c, edge u v c /\ k' = (fst k + (c + h u - h v), snd k).
    Definition ulive (v : V) (k : UKey) : Prop := fst k < K.
    Definition ureach := reach V UKey useed ustep.
    Definition urun := run V UKey ukle useed ustep ulive.

    Lemma ukle_trans : forall a b c, ukle a b -> ukle b c -> ukle a c.
    Proof. unfold ukle. intros. lia. Qed.
    Lemma ukle_total : forall a b, ukle a b \/ ukle b a.
    Proof. unfold ukle. intros. lia. Qed.
    Lemma ustep_infl : forall u k v k', ustep u k v k' -> ukle k k'.
    Proof.
      intros u k v k' (c & He & Hk). subst k'. pose proof (wred_nonneg _ _ _ He).
      unfold ukle. simpl. lia.
    Qed.
    Lemma ustep_mono : forall u k v k' j, ustep u k v k' -> ukle j k ->
        exists j', ustep u j v j' /\ ukle j' k'.
    Proof.
      intros u k v k' j (c & He & Hk) Hle. subst k'.
      exists (fst j + (c + h u - h v), snd j). split; [exists c; auto|].
      unfold ukle in *. simpl. lia.
    Qed.
    Lemma ulive_down : forall v j k, ukle j k -> ulive v k -> ulive v j.
    Proof. unfold ukle, ulive. intros. lia. Qed.
    Lemma ulive_back : forall u k v k', ustep u k v k' -> ulive v k' -> ulive u k.
    Proof.
      intros u k v k' Hst Hl. pose proof (ustep_infl _ _ _ _ Hst) as Hle.
      destruct Hst as (c & He & Hk). subst k'. pose proof (wred_nonneg _ _ _ He).
      unfold ulive in *. simpl in *. lia.
    Qed.

    Definition lam (Y v : V) : Z := K - rho Y + dr Y v.

    Lemma ureach_walk : forall Y v y, cand Y -> walk Y v y ->
        ureach v (K - rho Y + (y + h Y - h v), id Y).
    Proof.
      intros Y v y HY Hw. induction Hw as [| m w y c Hm IH He].
      - replace (K - rho Y + (0 + h Y - h Y)) with (K - rho Y) by lia.
        apply reach_seed. split; [exact HY | reflexivity].
      - eapply reach_step; [exact IH|]. exists c. split; [exact He|]. simpl. f_equal. lia.
    Qed.

    Lemma ureach_lam : forall Y v, cand Y -> ureach v (lam Y v, id Y).
    Proof. intros Y v HY. exact (ureach_walk Y v (d Y v) HY (d_walk Y v)). Qed.

    Lemma ureach_inv : forall v k, ureach v k ->
        exists Y, cand Y /\ snd k = id Y /\ lam Y v <= fst k.
    Proof.
      intros v k Hr.
      assert (G : exists Y y, cand Y /\ walk Y v y /\ k = (K - rho Y + (y + h Y - h v), id Y)).
      { induction Hr as [v k (HY & Hk) | u k v k' Hr IH (c & He & Hk)].
        - exists v, 0. repeat split; [exact HY | apply walk_nil |]. rewrite Hk. f_equal. lia.
        - destruct IH as (Y & y & HY & Hw & Hk0). exists Y, (y + c).
          repeat split; [exact HY | eapply walk_snoc; eauto |]. subst k k'. simpl. f_equal. lia. }
      destruct G as (Y & y & HY & Hw & Hk). exists Y. subst k. simpl.
      pose proof (d_min _ _ _ Hw). unfold lam, dr. repeat split; auto. lia.
    Qed.

    Lemma margin_of : forall Y D m, cand Y -> (forall A, In A H -> onsp A D) ->
        min_over (fun A => sla A Y D) H m -> m = K - lam Y D.
    Proof.
      intros Y D m HY Hon Hm.
      destruct (ball_theorem H D Y (rho Y) Hon (rho_min Y HY)) as [_ Hmar].
      pose proof (min_over_unique _ _ _ _ Hm Hmar). unfold lam. lia.
    Qed.

    (* A settled destination carries a valid endpoint of largest margin, smallest id on ties. *)
    Theorem union_of_balls_found : forall s D x sid,
        urun s -> lab s D = Some (x, sid) -> (forall A, In A H -> onsp A D) ->
        exists Y, cand Y /\ id Y = sid /\
          (forall A, In A H -> suffix Y A D) /\
          min_over (fun A => sla A Y D) H (K - x) /\ 0 < K - x /\
          (forall Y' m, cand Y' -> min_over (fun A => sla A Y' D) H m ->
                        m < K - x \/ (m = K - x /\ sid <= id Y')).
    Proof.
      intros s D x sid Hrun Hlab Hon.
      destruct (settled_optimal V V_eq_dec UKey ukle ukle_trans ukle_total useed ustep ulive
                  ustep_infl ustep_mono ulive_down ulive_back s D (x, sid) Hrun Hlab)
        as (Hr & Hl & Hmin).
      destruct (ureach_inv _ _ Hr) as (Y & HY & Hsid & Hge). simpl in Hsid, Hge.
      pose proof (Hmin _ (ureach_lam Y D HY)) as Hle. unfold ukle in Hle. simpl in Hle.
      assert (Hx : x = lam Y D) by lia.
      unfold ulive in Hl. simpl in Hl.
      destruct (ball_theorem H D Y (rho Y) Hon (rho_min Y HY)) as [Hiff Hmar].
      exists Y. split; [exact HY|]. split; [symmetry; exact Hsid|]. split.
      - intros A HA. apply suffix_slack. apply (proj2 Hiff); [|exact HA]. unfold lam in Hx. lia.
      - split.
        + replace (K - x) with (rho Y - dr Y D) by (unfold lam in Hx; lia). exact Hmar.
        + split; [lia|]. intros Y' m HY' Hm.
          pose proof (margin_of Y' D m HY' Hon Hm) as Em.
          pose proof (Hmin _ (ureach_lam Y' D HY')) as Hle'. unfold ukle in Hle'. simpl in Hle'. lia.
    Qed.

    (* When the search has run to the end, an unsettled destination has no valid endpoint. *)
    Theorem union_of_balls_none : forall s D,
        urun s -> (forall k v, ~ inq s k v) -> lab s D = None -> (forall A, In A H -> onsp A D) ->
        forall Y, cand Y -> ~ (forall A, In A H -> suffix Y A D).
    Proof.
      intros s D Hrun Hempty Hnone Hon Y HY Hall.
      destruct (ball_theorem H D Y (rho Y) Hon (rho_min Y HY)) as [Hiff _].
      assert (Hlt : dr Y D < rho Y).
      { apply (proj1 Hiff). intros A HA. apply suffix_slack. apply Hall. exact HA. }
      assert (Hl : ulive D (lam Y D, id Y)) by (unfold ulive, lam; simpl; lia).
      destruct (search_complete V V_eq_dec UKey ukle ukle_trans ukle_total useed ustep ulive
                  ustep_infl ustep_mono ulive_down ulive_back s Hrun Hempty D (lam Y D, id Y)
                  (ureach_lam Y D HY) Hl) as (j & Hj & _).
      rewrite Hnone in Hj. discriminate.
    Qed.
  End UnionOfBalls.
End Network.

Print Assumptions ball_theorem.
Print Assumptions npextP_from_rows.
Print Assumptions rows_found.
Print Assumptions rows_none.
Print Assumptions union_of_balls_found.
Print Assumptions union_of_balls_none.

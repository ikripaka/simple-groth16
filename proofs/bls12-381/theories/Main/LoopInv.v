(** * [main]'s loop keeps its invariant, step by step (A8)

    Copied from groth16-bn254/theories/Main/LoopInv.v (commit a0290b7).  Changed: 68 steps of kinds D and A;
    the state (D, se, x, y), so; the Horner sums in r2; the run's rest (c_p, X_B, Y_B, more) with c_p alone
    (no c_m); a leaf is λ, or (λ, (f1, f2)) if the step commits, absorbed by [sha128] or [sha_leaf]; the bodies
    and step lemmas of [Main/Bodies.v], [Main/StepOk.v].

    [pstep] is [Relations.step] with the program's Horner sums: se gains the step's slope relation and so its
    committed value's, as [STEP_D_], [STEP_D] and [STEP_A] add them.  [linv acc ht S]: the loop state S is
    (((core, so), h), ((run_any, run_commit), rest)) with its words matching acc under [sval], and c_p, X_B,
    Y_B of rest under [restv]; rest's last part is mo, which no step changes; h is ht, the transcript so far:
    [tstep] absorbs step n's leaf.

    [loop_inv]: if every step keeps [linv] ([step_ok]), a run of the loop that succeeds ends in a state matching
    [Relations]' fold over [STEPS], with h the transcript of all 68 leaves.  [shared_step_ok]: the 62 steps with
    a shared body keep it, given their leaf and line constants ([leaf_ok]: what the witness and the constants
    give, proven later). *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Pairing.Relations Pairing.Bridge.
From BLS12381 Require Import Generated.Functions Functions.Tighten Functions.StepD Functions.StepA.
From BLS12381 Require Import Main.Steps Generated.MainLoop Generated.MainSteps Main.Loop Main.Bodies Main.StepOk.
Import ListNotations.
Open Scope Z_scope.

(** The loop's steps, numbered, as [Relations.relations] folds them. *)
Definition ksteps : list (nat * kind) := combine (seq 0 (length STEPS)) STEPS.

Definition obind (w : env) (o : option value) (s : lstep) : option value :=
  match o with Some st => step_eval w s st | None => None end.

Lemma obind_none w l : fold_left (obind w) l None = None.
Proof. induction l; cbn; auto. Qed.

Lemma firstn_snoc {A} (l : list A) n d : (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  revert n; induction l as [|x l IH]; intros [|n] H; cbn in *; try lia; [destruct l; reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma skipn_len_app {A} (l m : list A) : skipn (length l) (l ++ m) = m.
Proof. induction l; cbn; auto. Qed.

Lemma Forall2_nth' {A B} (R : A -> B -> Prop) l l' da db :
  Forall2 R l l' -> forall n, (n < length l)%nat -> R (nth n l da) (nth n l' db).
Proof. induction 1 as [|x y l l' Hxy _ IH]; intros [|n] Hn; cbn in *; try lia; auto. apply IH. lia. Qed.

Lemma length_STEPS : length STEPS = 68%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma length_COMMIT : length COMMIT = 68%nat.
Proof. reflexivity. Qed.

Lemma length_main_loop : length main_loop = 68%nat.
Proof. reflexivity. Qed.

Lemma nth_ksteps n : (n < 68)%nat -> nth n ksteps (0%nat, KD) = (n, nth n STEPS KD).
Proof.
  intros Hn. unfold ksteps. rewrite combine_nth by (rewrite length_seq; reflexivity).
  rewrite seq_nth by (rewrite length_STEPS; exact Hn). reflexivity.
Qed.

(** Step n's leaf: its witness node's value. *)
Definition lwit (s : lstep) : term := match s with LShared wn _ _ => wn | LOwn wn _ => wn end.
Definition leafv (w : env) (n : nat) : option value := eval w (lwit (nth n main_loop (LOwn Unit Unit))) VUnit.

(** The transcript absorbs step n's leaf l: λ, and f's two parts if step n commits. *)
Definition tabs (n : nat) (h l : value) : option value :=
  if nth n COMMIT false then match l with VPair lam (VPair f1 f2) => sha_leaf h lam f1 f2 | _ => None end
  else sha128 h l.

Definition tstep (w : env) (ht : option value) (ik : nat * kind) : option value :=
  match ht, leafv w (fst ik) with Some h, Some l => tabs (fst ik) h l | _, _ => None end.

(** Step n's committed elements below 2^384, if it commits: its leaf matches [stepdc_leaf UB] (λ's and f's
    second words below 2^128; under any valuation, only the bounds count), as the steps' checks give. *)
Definition leaf_low (w : env) (n : nat) : Prop :=
  nth n COMMIT false = true -> exists l rho, leafv w n = Some l /\ matches rho l (stepdc_leaf UB).

Section Loop.
  Variables (w : env) (z r2 : Z) (v : values) (lines : list (fp2 * fp2)) (cp : Z) (mo : value).

  Definition lacc : Type := (lstate (num_ring z) * list Z) * (Z * Z).

  Definition pstep (acc : lacc) (ik : nat * kind) : lacc :=
    let '(sr, (se, so)) := acc in
    let st' := step (num_ring z) v lines COMMIT cp sr ik in
    let nw := skipn (length (snd sr)) (snd st') in
    (st', (se * r2 + nth 0 nw 0, if nth (fst ik) COMMIT false then so * r2 + nth 1 nw 0 else so)).

  Definition linv (acc : lacc) (ht : option value) (S : value) : Prop :=
    let s := fst (fst acc) in let se := fst (snd acc) in let so := snd (snd acc) in
    exists st h ra rc cpw xbw ybw,
      S = VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw mo)) /\ ht = Some h /\
      matches (sval z r2 se so s v) st step_state /\
      matches (sval z r2 se so s v) (VPair ra rc) step_run /\
      matches (restv z cp v) cpw (els [GB] 0) /\ matches (restv z cp v) xbw (els [KB] 1) /\
      matches (restv z cp v) ybw (els [KB] 2).

  Definition step_ok (n : nat) : Prop :=
    forall acc ht S S', linv acc ht S -> step_eval w (nth n main_loop (LOwn Unit Unit)) S = Some S' ->
      linv (pstep acc (n, nth n STEPS KD)) (tstep w ht (n, nth n STEPS KD)) S' /\ leaf_low w n.

  (** The first n steps keep [linv] if each of them does (D-A-19: [Main/WinLoop.v] uses it at n = 67, step 67
      leaving another shape). *)
  Theorem loop_upto n : (n <= 68)%nat -> (forall m, (m < n)%nat -> step_ok m) ->
    forall S0 acc0 ht0 S, linv acc0 ht0 S0 ->
    fold_left (obind w) (firstn n main_loop) (Some S0) = Some S ->
    linv (fold_left pstep (firstn n ksteps) acc0) (fold_left (tstep w) (firstn n ksteps) ht0) S /\
    (forall m, (m < n)%nat -> leaf_low w m).
  Proof.
    intros Hn Hok S0 acc0 ht0. revert Hn Hok.
    induction n as [|n IH]; intros Hn Hok S Hinv0 HS.
    - cbn in HS |- *. injection HS as <-. split; [exact Hinv0 | intros; lia].
    - rewrite (firstn_snoc _ _ (LOwn Unit Unit)) in HS by (rewrite length_main_loop; lia).
      rewrite (firstn_snoc _ _ (0%nat, KD)) by (unfold ksteps; rewrite length_combine, length_seq, length_STEPS; lia).
      rewrite fold_left_app in HS. rewrite !fold_left_app. cbn [fold_left] in HS |- *.
      destruct (fold_left (obind w) (firstn n main_loop) (Some S0)) as [S1|] eqn:E1; [|discriminate HS].
      rewrite nth_ksteps by lia.
      destruct (IH ltac:(lia) (fun m Hm => Hok m ltac:(lia)) S1 Hinv0 eq_refl) as [HI1 HI2].
      destruct (Hok n ltac:(lia) _ _ _ _ HI1 HS) as [Hl Hlow]. split; [exact Hl|].
      intros m Hm. destruct (Nat.eq_dec m n) as [->|]; [exact Hlow | apply HI2; lia].
  Qed.

  Lemma length_ksteps : length ksteps = 68%nat.
  Proof. unfold ksteps. rewrite length_combine, length_seq, length_STEPS. reflexivity. Qed.

  Lemma main_loop_fold a S0 :
    eval w (Take (Take Iden)) a = Some S0 ->
    eval w main_loop_last a = fold_left (obind w) main_loop (Some S0).
  Proof. intros H0. rewrite <- main_loop_term, (loop_eval _ _ _ main_loop_closed), H0. reflexivity. Qed.

  Theorem loop_inv a S0 acc0 ht0 S :
    (forall n, (n < 68)%nat -> step_ok n) ->
    eval w (Take (Take Iden)) a = Some S0 -> linv acc0 ht0 S0 ->
    eval w main_loop_last a = Some S ->
    linv (fold_left pstep ksteps acc0) (fold_left (tstep w) ksteps ht0) S /\ (forall n, (n < 68)%nat -> leaf_low w n).
  Proof.
    intros Hok H0 Hinv0 H. rewrite (main_loop_fold _ _ H0) in H.
    pose proof (loop_upto 68 (le_n _) Hok S0 acc0 ht0 S Hinv0) as Hn.
    rewrite firstn_all2 in Hn by (rewrite length_main_loop; lia).
    rewrite firstn_all2 in Hn by (rewrite length_ksteps; lia).
    exact (Hn H).
  Qed.

  (** f's 12 coefficients, if step n commits. *)
  Definition f12 (n : nat) : Prop :=
    exists f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11,
      nth n (vf v) [] = [f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; f10; f11].

  (** What step n's leaf l and line constants c give, if it has a shared body: no windows, and l and c matching
      under its function's valuation (with f's 12 values if it commits). *)
  Definition leaf_ok (n : nat) : Prop :=
    forall wn d b l c, nth n main_loop (LOwn Unit Unit) = LShared wn d b ->
      eval w wn VUnit = Some l -> eval w d VUnit = Some c ->
      nth n (vwin v) [] = [] /\
      if nth n COMMIT false then
        exists lam f1 f2, l = VPair lam (VPair f1 f2) /\ f12 n /\
          forall se so s,
            match nth n STEPS KD with
            | KD => matches (stepdc_val z r2 se so s v lines n) l (stepdc_leaf (WORD_MAX, WORD_MAX)) /\
                    matches (stepdc_val z r2 se so s v lines n) c (els [UB; UB; UB; UB] 37)
            | KA => matches (stepa_val z r2 se so cp s v lines n) l (stepdc_leaf (WORD_MAX, WORD_MAX)) /\
                    matches (stepa_val z r2 se so cp s v lines n) c (els [UB; UB; UB; UB] 40)
            end
      else forall se s, matches (stepd_val z r2 se s v lines n) l (els [(WORD_MAX, WORD_MAX); (WORD_MAX, WORD_MAX)] 11) /\
                        matches (stepd_val z r2 se s v lines n) c (els [UB; UB; UB; UB] 13).

  Lemma pstep_one s rels se so n kd rel :
    snd (step (num_ring z) v lines COMMIT cp (s, rels) (n, kd)) = rels ++ [rel] ->
    nth n COMMIT false = false ->
    pstep ((s, rels), (se, so)) (n, kd) = (step (num_ring z) v lines COMMIT cp (s, rels) (n, kd), (se * r2 + rel, so)).
  Proof. intros H Hc. unfold pstep. cbn [fst snd]. rewrite H, skipn_len_app, Hc. reflexivity. Qed.

  Lemma pstep_two s rels se so n kd rel crel :
    snd (step (num_ring z) v lines COMMIT cp (s, rels) (n, kd)) = rels ++ [rel; crel] ->
    nth n COMMIT false = true ->
    pstep ((s, rels), (se, so)) (n, kd)
      = (step (num_ring z) v lines COMMIT cp (s, rels) (n, kd), (se * r2 + rel, so * r2 + crel)).
  Proof. intros H Hc. unfold pstep. cbn [fst snd]. rewrite H, skipn_len_app, Hc. reflexivity. Qed.

  Theorem shared_step_ok n wn d b :
    (n < 68)%nat -> nth n main_loop (LOwn Unit Unit) = LShared wn d b -> leaf_ok n -> step_ok n.
  Proof.
    intros Hn En Hleaf [[s rels] [se so]] ht S S' Hinv Hev.
    pose proof (Forall2_nth' _ _ _ (LOwn Unit Unit) (KD, false) main_loop_kinds n
                  ltac:(rewrite length_main_loop; exact Hn)) as Hk.
    rewrite combine_nth in Hk by (rewrite length_STEPS, length_COMMIT; reflexivity).
    rewrite En in Hk, Hev. cbn [step_eval] in Hev.
    destruct (eval w wn VUnit) as [l|] eqn:El; [|discriminate Hev].
    destruct (eval w d VUnit) as [c|] eqn:Ec; [|discriminate Hev].
    destruct (Hleaf wn d b l c En El Ec) as [Hw Hlc].
    assert (Hlv : leafv w n = Some l) by (unfold leafv; rewrite En; exact El).
    unfold linv in Hinv. cbn [fst snd] in Hinv.
    destruct Hinv as (st & h & ra & rc & cpw & xbw & ybw & -> & -> & Hst & Hrun & Hcp & Hxb & Hyb).
    destruct (matches_pair_inv _ _ _ _ Hst) as (core & so_v & -> & _ & _).
    destruct (nth n STEPS KD) eqn:Ek, (nth n COMMIT false) eqn:Ec'; cbn [step_kind_ok] in Hk;
      try contradiction; subst b.
    - (* KD, committed: n11830 *)
      destruct Hlc as (lam & f1 & f2 & -> & (f0 & f1' & f2' & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & Hf) & Hlc).
      destruct (Hlc se so s) as [Hl Hd].
      destruct (step_dc_ok w z r2 v lines COMMIT cp n s rels se so core so_v h ra rc (rest cpw xbw ybw mo)
                  lam f1 f2 c S' f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Ec' Hw Hf Hst Hrun Hl Hd Hev)
        as (rel & crel & r1 & h' & Hrels & Hh & -> & Hlo & Hst2).
      rewrite (pstep_two _ _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
      unfold linv. cbn [fst snd]. exists r1, h', ra, rc, cpw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | split; [exact Hcp | split; [exact Hxb | exact Hyb]]].
    - (* KD, not committed: n7159 *)
      destruct (Hlc se s) as [Hl Hd].
      destruct (step_d_ok w z r2 v lines COMMIT cp n s rels se so core so_v h ra rc (rest cpw xbw ybw mo)
                  l c S' Ec' Hw Hst Hrun Hl Hd Hev) as (rel & r1 & h' & Hrels & Hh & -> & Hst2).
      rewrite (pstep_one _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros Hc; rewrite Ec' in Hc; discriminate Hc].
      unfold linv. cbn [fst snd]. exists (VPair r1 so_v), h', ra, rc, cpw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | split; [exact Hcp | split; [exact Hxb | exact Hyb]]].
    - (* KA: n11822 *)
      destruct Hlc as (lam & f1 & f2 & -> & (f0 & f1' & f2' & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & Hf) & Hlc).
      destruct (Hlc se so s) as [Hl Hd].
      destruct (step_a_ok w z r2 v lines COMMIT cp n s rels se so core so_v h ra rc cpw xbw ybw mo
                  lam f1 f2 c S' f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Ec' Hw Hf Hst Hrun Hcp Hxb Hyb Hl Hd Hev)
        as (rel & crel & r1 & h' & Hrels & Hh & -> & Hlo & Hst2).
      rewrite (pstep_two _ _ _ _ _ _ _ _ Hrels Ec').
      split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
      unfold linv. cbn [fst snd]. exists r1, h', ra, rc, cpw, xbw, ybw. split; [reflexivity|].
      split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec'; exact Hh|]. split; [exact Hst2|].
      split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | split; [exact Hcp | split; [exact Hxb | exact Hyb]]].
  Qed.
End Loop.

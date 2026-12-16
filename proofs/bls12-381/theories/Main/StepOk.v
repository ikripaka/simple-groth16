(** * One step of [main]'s loop keeps the loop's invariant (A8)

    Copied from groth16-bn254/theories/Main/StepOk.v (commit a0290b7).  Changed: BLS12-381's state (D, se, x,
    y) and so, the run values of [Bridge.run_any] and [run_commit], the bodies of [Main/Bodies.v], the specs'
    raw inputs ([stepX_raw]: the leaf's words any 256-bit words, their checks are the specs').

    Before a step, the state's words match [step_state] and the run's words [step_run] under [sval z r2 se so s
    v]: D, x, y of [Relations.step]'s state s at z, the Horner sums se and so of its relations, and the run
    values at z.  Step k's leaf and line constants match under its function's valuation ([Bridge.stepd_val]
    ...).  Each lemma takes a run of a shared body ([Main/Bodies.v]) that succeeds, moves to its function's
    valuation ([matches_weaken]), applies the function's spec ([Functions/]) and [Bridge]'s step, and gives the
    state after the step under [sval] of s, se, so advanced by [Relations.step]. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Pairing.Relations Pairing.Bridge.
From BLS12381 Require Import Generated.Functions Functions.Tighten Functions.StepD Functions.StepA Functions.StepDG.
From BLS12381 Require Import Generated.MainLoop Main.Bodies.
Import ListNotations.
Open Scope Z_scope.

Lemma Forall2_eqp_nth l l' : Forall2 eqp l l' -> forall i, eqp (nth i l 0) (nth i l' 0).
Proof. induction 1 as [|x y l l' Hxy _ IH]; intros [|i]; cbn; [reflexivity | reflexivity | exact Hxy | apply IH]. Qed.

(** [weaken_ok] between two valuations that read the same numbers (or [eqp] ones). *)
Ltac wk :=
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat];
  repeat match goal with |- _ /\ _ => split end;
  match goal with
  | |- _ <= _ => lia
  | |- _ mod _ = _ mod _ => cbn [pden]
  | |- True => exact I
  end.

(** The loop state's valuation: D, se, x, y, so, then the run values. *)
Definition sval (z r2 se so : Z) (s : lstate (num_ring z)) (v : values) : nat -> Z :=
  fun j => nth j ([lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r2 (vP v) (vC v) ++ run_commit z) 0.

(** The run's words: [RUN_ANY] (variables 5 to 11) and [RUN_COMMIT] (12 to 22). *)
Definition step_run : aval := APair (els [KB; KB; KB; KB; KB; KB; R2B] 5) (els (repeat KB 11) 12).

(** The run's values an addition reads besides [RUN_ANY]: c_p (cp = a_c(z) + z) and B at ζ. *)
Definition restv (z cp : Z) (v : values) : nat -> Z :=
  fun j => nth j [cp; at_z z (fst (vB v)); at_z z (snd (vB v))] 0.

Section Steps.
  Variables (w : env) (z r2 : Z) (v : values) (lines : list (fp2 * fp2)) (commit : list bool) (cp : Z).

  (** The run's words do not depend on the state. *)
  Lemma run_keep se so s se' so' s' run :
    matches (sval z r2 se so s v) run step_run -> matches (sval z r2 se' so' s' v) run step_run.
  Proof.
    intros H. unfold step_run in *. apply matches_pair_inv in H as (ra & rc & -> & Ha & Hc).
    apply matches_pair_intro; (eapply matches_weaken; [eassumption|]); wk; reflexivity.
  Qed.

  (** [n7159]: a doubling that commits nothing. *)
  Lemma step_d_ok k s rels se so core so_v h ra rc rr lam d out :
    nth k commit false = false -> nth k (vwin v) [] = [] ->
    matches (sval z r2 se so s v) (VPair core so_v) step_state ->
    matches (sval z r2 se so s v) (VPair ra rc) step_run ->
    matches (stepd_val z r2 se s v lines k) lam (els [(WORD_MAX, WORD_MAX); (WORD_MAX, WORD_MAX)] 11) ->
    matches (stepd_val z r2 se s v lines k) d (els [UB; UB; UB; UB] 13) ->
    eval w n7159 (VPair (VPair (state core so_v h ra rc rr) lam) d) = Some out ->
    let st' := step (num_ring z) v lines commit cp (s, rels) (k, KD) in
    exists rel r1 h', snd st' = rels ++ [rel] /\ sha128 h lam = Some h' /\
      out = state r1 so_v h' ra rc rr /\
      matches (sval z r2 (se * r2 + rel) so (fst st') v) (VPair r1 so_v) step_state.
  Proof.
    intros Hc Hw Hst Hrun Hlam Hd Hb st'.
    unfold step_state in Hst. apply matches_pair in Hst as [Hcore Hso].
    unfold step_run in Hrun. apply matches_pair in Hrun as [Hra _].
    destruct (body_d_ _ _ _ _ _ _ _ _ _ _ Hb) as [r1 [h' [E [Hh ->]]]].
    set (rho := stepd_val z r2 se s v lines k).
    assert (Hin : matches rho (VPair (VPair (VPair core ra) lam) d) stepd_raw).
    { unfold stepd_raw. apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
      - eapply matches_weaken; [exact Hcore|]. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hra|]. wk. all: reflexivity.
      - exact Hlam.
      - exact Hd. }
    pose proof (STEP_D__spec w rho _ _ Hin E) as HR.
    destruct (stepd_step z r2 v lines commit cp k s rels se Hc Hw) as [rel [Hrels HF]].
    exists rel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|].
    unfold step_state. apply matches_pair_intro.
    - eapply matches_weaken; [exact HR|]. unfold stepd_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
    - eapply matches_weaken; [exact Hso|]. wk. all: reflexivity.
  Qed.

  (** [n11830]: a doubling that commits f, without windows. *)
  Lemma step_dc_ok k s rels se so core so_v h ra rc rr lam f1 f2 d out
      f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth k commit false = true -> nth k (vwin v) [] = [] ->
    nth k (vf v) [] = [f0; f1'; f2'; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    matches (sval z r2 se so s v) (VPair core so_v) step_state ->
    matches (sval z r2 se so s v) (VPair ra rc) step_run ->
    matches (stepdc_val z r2 se so s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) ->
    matches (stepdc_val z r2 se so s v lines k) d (els [UB; UB; UB; UB] 37) ->
    eval w n11830 (VPair (VPair (state core so_v h ra rc rr) (VPair lam (VPair f1 f2))) d) = Some out ->
    let st' := step (num_ring z) v lines commit cp (s, rels) (k, KD) in
    exists rel crel r1 h', snd st' = rels ++ [rel; crel] /\ sha_leaf h lam f1 f2 = Some h' /\
      out = VPair (VPair r1 h') (VPair (VPair ra rc) rr) /\
      matches (stepdc_val z r2 se so s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf UB) /\
      matches (sval z r2 (se * r2 + rel) (so * r2 + crel) (fst st') v) r1 step_state.
  Proof.
    intros Hc Hw Hf Hst Hrun Hleaf Hd Hb st'.
    destruct (body_dc _ _ _ _ _ _ _ _ _ _ _ _ Hb) as [r1 [h' [E [Hh ->]]]].
    assert (Hin : matches (stepdc_val z r2 se so s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2))) d) stepdc_raw).
    { unfold stepdc_raw, stepdc_gen.
      apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - exact Hleaf.
      - exact Hd. }
    pose proof (stepdc_tighten w _ _ _ Hin E) as Ht.
    pose proof (STEP_D_spec w _ _ _ Hin E) as HR.
    destruct (stepdc_step z r2 v lines commit cp k s rels se so f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Hc Hw Hf)
      as [rel [crel [Hrels HF]]].
    exists rel, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|]. split.
    - unfold stepdc_in, stepdc_gen in Ht. apply matches_pair in Ht as [Ht _]. apply matches_pair in Ht as [_ Ht].
      exact Ht.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.

  (** [n11822]: an addition without windows; g_D is c_p. *)
  Lemma step_a_ok k s rels se so core so_v h ra rc cpw xbw ybw more lam f1 f2 d out
      f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth k commit false = true -> nth k (vwin v) [] = [] ->
    nth k (vf v) [] = [f0; f1'; f2'; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    matches (sval z r2 se so s v) (VPair core so_v) step_state ->
    matches (sval z r2 se so s v) (VPair ra rc) step_run ->
    matches (restv z cp v) cpw (els [GB] 0) -> matches (restv z cp v) xbw (els [KB] 1) ->
    matches (restv z cp v) ybw (els [KB] 2) ->
    matches (stepa_val z r2 se so cp s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) ->
    matches (stepa_val z r2 se so cp s v lines k) d (els [UB; UB; UB; UB] 40) ->
    eval w n11822 (VPair (VPair (state core so_v h ra rc (rest cpw xbw ybw more)) (VPair lam (VPair f1 f2))) d)
      = Some out ->
    let st' := step (num_ring z) v lines commit cp (s, rels) (k, KA) in
    exists rel crel r1 h', snd st' = rels ++ [rel; crel] /\ sha_leaf h lam f1 f2 = Some h' /\
      out = VPair (VPair r1 h') (VPair (VPair ra rc) (rest cpw xbw ybw more)) /\
      matches (stepa_val z r2 se so cp s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf UB) /\
      matches (sval z r2 (se * r2 + rel) (so * r2 + crel) (fst st') v) r1 step_state.
  Proof.
    intros Hc Hw Hf Hst Hrun Hcp Hxb Hyb Hleaf Hd Hb st'.
    destruct (body_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb) as [r1 [h' [E [Hh ->]]]].
    assert (Hin : matches (stepa_val z r2 se so cp s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2)))
                           (VPair (VPair (VPair xbw ybw) cpw) d)) stepa_raw).
    { unfold stepa_raw, stepa_gen.
      apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - exact Hleaf.
      - apply matches_pair_intro; [| exact Hd].
        change (els [KB; KB; GB] 37) with (APair (APair (els [KB] 37) (els [KB] 38)) (els [GB] 39)).
        apply matches_pair_intro; [apply matches_pair_intro |].
        all: (eapply matches_weaken; [eassumption|]); wk; unfold restv, stepa_val; rewrite Hf; reflexivity. }
    pose proof (stepa_tighten w _ _ _ Hin E) as Ht.
    pose proof (STEP_A_spec w _ _ _ Hin E) as HR.
    assert (Hg : eqp (wfold z (nth k (vwin v) []) (rmul (num_ring z) (lD _ s) cp)) (lD _ s * cp)).
    { unfold wfold. rewrite Hw. cbn [fold_left num_ring rmul]. apply mod_eqp. }
    destruct (stepa_step z r2 v lines commit cp k s rels se so cp f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Hc Hf Hg)
      as [rel [crel [Hrels HF]]].
    exists rel, crel, r1, h'. split; [exact Hrels|]. split; [exact Hh|]. split; [reflexivity|]. split.
    - unfold stepa_in, stepa_gen in Ht. apply matches_pair in Ht as [Ht _]. apply matches_pair in Ht as [_ Ht].
      exact Ht.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.

  (** [STEP_A] at a step with windows: g_D is WIN's result g, of value gdv, and [Relations.step]'s product
      over the windows from D c_p is D gdv ([Main/WinVal.v]: [wfold_gd]). *)
  Lemma step_aw_ok k s rels se so core so_v ra rc xbw ybw lam f1 f2 g d r gdv
      f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth k commit false = true ->
    nth k (vf v) [] = [f0; f1'; f2'; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    eqp (wfold z (nth k (vwin v) []) (rmul (num_ring z) (lD _ s) cp)) (lD _ s * gdv) ->
    matches (sval z r2 se so s v) (VPair core so_v) step_state ->
    matches (sval z r2 se so s v) (VPair ra rc) step_run ->
    matches (restv z cp v) xbw (els [KB] 1) -> matches (restv z cp v) ybw (els [KB] 2) ->
    matches (fun _ => gdv) g (els [GB] 0) ->
    matches (stepa_val z r2 se so gdv s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) ->
    matches (stepa_val z r2 se so gdv s v lines k) d (els [UB; UB; UB; UB] 40) ->
    eval w STEP_A (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2)))
                         (VPair (VPair (VPair xbw ybw) g) d)) = Some r ->
    let st' := step (num_ring z) v lines commit cp (s, rels) (k, KA) in
    exists rel crel, snd st' = rels ++ [rel; crel] /\
      matches (stepa_val z r2 se so gdv s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf UB) /\
      matches (sval z r2 (se * r2 + rel) (so * r2 + crel) (fst st') v) r step_state.
  Proof.
    intros Hc Hf Hg Hst Hrun Hxb Hyb Hgd Hleaf Hd E st'.
    assert (Hin : matches (stepa_val z r2 se so gdv s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2)))
                           (VPair (VPair (VPair xbw ybw) g) d)) stepa_raw).
    { unfold stepa_raw, stepa_gen.
      apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - exact Hleaf.
      - apply matches_pair_intro; [| exact Hd].
        change (els [KB; KB; GB] 37) with (APair (APair (els [KB] 37) (els [KB] 38)) (els [GB] 39)).
        apply matches_pair_intro; [apply matches_pair_intro |].
        1, 2: (eapply matches_weaken; [eassumption|]); wk; unfold restv, stepa_val; rewrite Hf; reflexivity.
        eapply matches_weaken; [exact Hgd|]. wk. unfold stepa_val; rewrite Hf; reflexivity. }
    pose proof (stepa_tighten w _ _ _ Hin E) as Ht.
    pose proof (STEP_A_spec w _ _ _ Hin E) as HR.
    destruct (stepa_step z r2 v lines commit cp k s rels se so gdv f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Hc Hf Hg)
      as [rel [crel [Hrels HF]]].
    exists rel, crel. split; [exact Hrels|]. split.
    - unfold stepa_in, stepa_gen in Ht. apply matches_pair in Ht as [Ht _]. apply matches_pair in Ht as [_ Ht].
      exact Ht.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.

  (** [STEP_DG] at a committing doubling with windows: g_D is WIN's result g, of value gdv, and
      [Relations.step]'s product over the windows from D^2 is D^2 gdv. *)
  Lemma step_dgw_ok k s rels se so core so_v ra rc lam f1 f2 g d r gdv
      f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth k commit false = true ->
    nth k (vf v) [] = [f0; f1'; f2'; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    eqp (wfold z (nth k (vwin v) []) (rmul (num_ring z) (lD _ s) (lD _ s))) (lD _ s * lD _ s * gdv) ->
    matches (sval z r2 se so s v) (VPair core so_v) step_state ->
    matches (sval z r2 se so s v) (VPair ra rc) step_run ->
    matches (fun _ => gdv) g (els [GB] 0) ->
    matches (stepdg_val z r2 se so gdv s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) ->
    matches (stepdg_val z r2 se so gdv s v lines k) d (els [UB; UB; UB; UB] 38) ->
    eval w STEP_DG (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d))
      = Some r ->
    let st' := step (num_ring z) v lines commit cp (s, rels) (k, KD) in
    exists rel crel, snd st' = rels ++ [rel; crel] /\
      matches (stepdg_val z r2 se so gdv s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf UB) /\
      matches (sval z r2 (se * r2 + rel) (so * r2 + crel) (fst st') v) r step_state.
  Proof.
    intros Hc Hf Hg Hst Hrun Hgd Hleaf Hd E st'.
    assert (Hin : matches (stepdg_val z r2 se so gdv s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d))
                    stepdg_raw).
    { unfold stepdg_raw, stepdg_gen.
      apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - exact Hleaf.
      - apply matches_pair_intro; [| exact Hd].
        eapply matches_weaken; [exact Hgd|]. wk. unfold stepdg_val; rewrite Hf; reflexivity. }
    pose proof (stepdg_tighten w _ _ _ Hin E) as Ht.
    pose proof (STEP_DG_spec w _ _ _ Hin E) as HR.
    destruct (stepdg_step z r2 v lines commit cp k s rels se so gdv f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Hc Hf Hg)
      as [rel [crel [Hrels HF]]].
    exists rel, crel. split; [exact Hrels|]. split.
    - unfold stepdg_in, stepdg_gen in Ht. apply matches_pair in Ht as [Ht _]. apply matches_pair in Ht as [_ Ht].
      exact Ht.
    - eapply matches_weaken; [exact HR|]. unfold step_state. wk.
      all: etransitivity; [apply (Forall2_eqp_nth _ _ HF) | reflexivity].
  Qed.

  (** [STEP_DGE], the last step: the state after it is (fe, fo, se, x, y) and so ([step_state_last]), with
      fe + fo the new D (f at z) and fe − fo f at −z ([rconj_full] of the last committed value). *)
  Lemma step_dgew_ok k s rels se so core so_v ra rc lam f1 f2 g d r gdv
      f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth k commit false = true ->
    nth k (vf v) [] = [f0; f1'; f2'; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    eqp (wfold z (nth k (vwin v) []) (rmul (num_ring z) (lD _ s) (lD _ s))) (lD _ s * lD _ s * gdv) ->
    matches (sval z r2 se so s v) (VPair core so_v) step_state ->
    matches (sval z r2 se so s v) (VPair ra rc) step_run ->
    matches (fun _ => gdv) g (els [GB] 0) ->
    matches (stepdg_val z r2 se so gdv s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) ->
    matches (stepdg_val z r2 se so gdv s v lines k) d (els [UB; UB; UB; UB] 38) ->
    eval w STEP_DGE (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d))
      = Some r ->
    let st' := step (num_ring z) v lines commit cp (s, rels) (k, KD) in
    exists rel crel fe fo, snd st' = rels ++ [rel; crel] /\
      matches (stepdg_val z r2 se so gdv s v lines k) (VPair lam (VPair f1 f2)) (stepdc_leaf UB) /\
      eqp (fe + fo) (lD _ (fst st')) /\ eqp (fe - fo) (rconj_full (num_ring z) (lfl _ (fst st'))) /\
      matches (fun j => nth j [fe; fo; se * r2 + rel; lx _ (fst st'); ly _ (fst st'); so * r2 + crel] 0) r
        step_state_last.
  Proof.
    intros Hc Hf Hg Hst Hrun Hgd Hleaf Hd E st'.
    assert (Hin : matches (stepdg_val z r2 se so gdv s v lines k)
                    (VPair (VPair (VPair (VPair core so_v) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d))
                    stepdg_raw).
    { unfold stepdg_raw, stepdg_gen.
      apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
      - eapply matches_weaken; [exact Hst|]. unfold step_state. wk. all: reflexivity.
      - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk. all: reflexivity.
      - exact Hleaf.
      - apply matches_pair_intro; [| exact Hd].
        eapply matches_weaken; [exact Hgd|]. wk. unfold stepdg_val; rewrite Hf; reflexivity. }
    pose proof (stepdge_tighten w _ _ _ Hin E) as Ht.
    pose proof (STEP_DGE_spec w _ _ _ Hin E) as HR.
    destruct (stepdge_step z r2 v lines commit cp k s rels se so gdv f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Hc Hf Hg)
      as [rel [crel [Hrels HF]]].
    set (o := stepdge_spec (stepdg_val z r2 se so gdv s v lines k)) in *.
    exists rel, crel, (nth 0 o 0), (nth 1 o 0). split; [exact Hrels|]. split.
    - unfold stepdg_in, stepdg_gen in Ht. apply matches_pair in Ht as [Ht _]. apply matches_pair in Ht as [_ Ht].
      exact Ht.
    - split; [exact (Forall2_eqp_nth _ _ HF 0) |]. split; [exact (Forall2_eqp_nth _ _ HF 1) |].
      pose proof (Forall2_eqp_nth _ _ HF 2) as H2. pose proof (Forall2_eqp_nth _ _ HF 3) as H3.
      pose proof (Forall2_eqp_nth _ _ HF 4) as H4. pose proof (Forall2_eqp_nth _ _ HF 5) as H5.
      cbn [nth] in H2, H3, H4, H5.
      eapply matches_weaken; [exact HR|]. unfold step_state_last. wk.
      all: first [ reflexivity | etransitivity; [eassumption | reflexivity] ].
  Qed.
End Steps.

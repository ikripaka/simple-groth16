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
From BLS12381 Require Import Generated.Functions Functions.Tighten Functions.StepD.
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
End Steps.

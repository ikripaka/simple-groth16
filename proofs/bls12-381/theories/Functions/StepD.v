(** * [STEP_D_]: a doubling step that commits nothing (A8)

    Copied from groth16-bn254/theories/Functions/StepD.v (commit a0290b7).  Changed: BLS12-381's step
    ([bls12_381/pairing.py: step_body('D', False, False, False)]): the state is (D, se, x, y) (no N), elements of
    two words; the IR is [tools/ir2rocq.py]'s ([Generated/IRFuncs.v]), not [decompile]'s.

    The input is (((core, run), λ), d): the loop's core (D, se, x, y) within [B_STATE]'s bounds, the 7 run values
    ([RUN_ANY]: ζ = z^6 − 1, −xP z^2, xC z^2, xC z^2 ζ, yP z^3, yC z^3, r2), the slope λ (two elements, any first
    word, a second word below 2^128) and δ's line constants (c3, c4 in F_p2, four elements).  [STEP_D__spec]: on
    every such input, if [STEP_D_] succeeds it returns the next core, within the loop's bounds, whose values in
    F_q are [stepd_spec] of the input's: D times itself times the two lines at z, the slope's relation added to se
    by Horner's rule in r2, and the doubled point. *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.IRFuncs Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Lemma STEP_D__ir : compile ir_STEP_D_ = STEP_D_.
Proof. vm_compute. reflexivity. Qed.

(** The variables: D, se, x, y are 0 to 3; the run values ζ, −xP z^2, xC z^2, xC z^2 ζ, yP z^3, yC z^3, r2 are 4 to
    10; λ's two coefficients 11, 12; δ's line constants c3 = d0 + d1 u, c4 = d2 + d3 u are 13 to 16. *)
Definition stepd_in : aval :=
  APair (APair (APair (els [bD; bse; bx; by_] 0) (els [KB; KB; KB; KB; KB; KB; R2B] 4)) (els [UB; UB] 11))
        (els [UB; UB; UB; UB] 13).

Definition stepd_out : aval :=
  Eval vm_compute in match acheck ir_STEP_D_ stepd_in with Some R => R | None => AUnit end.

Lemma stepd_check : acheck ir_STEP_D_ stepd_in = Some stepd_out.
Proof. vm_compute. reflexivity. Qed.

(** ** The spec, in F_q

    λ = l0 + l1 ζ at z; B's line at P is e_B + yP z^3 with e_B = λ (x − xP z^2) − y; δ's line at C is e_C + yC z^3
    with e_C = c4 + c3 xC z^2 at z. *)
Definition stepd_spec (v : nat -> Z) : list Z :=
  let D := v 0%nat in let se := v 1%nat in let x := v 2%nat in let y := v 3%nat in
  let zeta := v 4%nat in let nxpz2 := v 5%nat in let xcz2 := v 6%nat in let xcz2zeta := v 7%nat in
  let ypz3 := v 8%nat in let ycz3 := v 9%nat in let r2 := v 10%nat in
  let lam := v 11%nat + v 12%nat * zeta in
  let eb := lam * (nxpz2 + x) - y in
  let ec := xcz2 * v 13%nat + xcz2zeta * v 14%nat + zeta * v 16%nat + v 15%nat in
  let x2 := lam * lam - 2 * x in
  [D * D * ((eb + ypz3) * (ec + ycz3));      (* D' = D^2 l_B l_C *)
   se * r2 + lam * (2 * y) - 3 * (x * x);    (* se' = se r2 + (2 λ y − 3 x^2) *)
   x2;                                       (* x' = λ^2 − 2x *)
   lam * (x - x2) - y].                      (* y' = λ (x − x') − y *)

(** The loop's core: four elements within the loop's bounds, the variables 0 to 3. *)
Definition stepd_state : aval := els [bD; bse; bx; by_] 0.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  (** The checker's result is the next core: within the bounds, and the spec in F_q. *)
  Lemma stepd_next rho : weaken_ok rho (fun i => nth i (stepd_spec rho) 0) stepd_out stepd_state.
  Proof.
    unfold stepd_out, stepd_state, els.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- ?a mod q = ?b mod q => change (eqp a b); cbn [pden nth stepd_spec]; ring
         end.
  Qed.
End Spec.

(** ** The 2^384 checks: the input as the caller knows it

    The caller knows only that λ's words are words; [STEP_D_] begins with the 2^384 checks of λ's two elements
    ([n1401], [n1405]), so a run that succeeds had λ's second words below 2^128, as [stepd_in] assumes. *)
Definition stepd_raw : aval :=
  APair (APair (APair (els [bD; bse; bx; by_] 0) (els [KB; KB; KB; KB; KB; KB; R2B] 4))
               (els [(WORD_MAX, WORD_MAX); (WORD_MAX, WORD_MAX)] 11))
        (els [UB; UB; UB; UB] 13).

Lemma stepd_tighten w rho v r : matches rho v stepd_raw -> eval w STEP_D_ v = Some r -> matches rho v stepd_in.
Proof.
  intros Hm He. rewrite <- STEP_D__ir in He.
  destruct (eval_first w _ _ _ v r He) as [u Hu]. cbn [compile] in Hu.
  apply eval_comp_some in Hu as (c & Hc & _).
  apply eval_pair_some in Hc as ([u1 E1] & [u2 E2]).
  unfold stepd_raw, stepd_in in *.
  destruct v as [| ? | ? | v1 dv]; cbn [matches] in Hm; try contradiction. destruct Hm as [Hm Hd].
  destruct v1 as [| ? | ? | v2 lm]; cbn [matches] in Hm; try contradiction. destruct Hm as [Hm Hl].
  destruct v2 as [| ? | ? | cr rn]; cbn [matches] in Hm; try contradiction. destruct Hm as [Hc Hr].
  cbn [matches]. split; [split; [split; assumption |] | assumption].
  unfold els in Hl |- *.
  cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add] in Hl |- *.
  destruct lm as [| ? | ? | l0 l1]; cbn [matches] in Hl |- *; try contradiction.
  destruct Hl as [(X0 & X1 & -> & HX0 & HX1 & WX0 & WX1 & FX) (Y0 & Y1 & -> & HY0 & HY1 & WY0 & WY1 & FY)].
  assert (TX : X1 < 2 ^ 128).
  { refine (topz_ok w (fun t => Take (Drop (Take (Drop t)))) _ X1 u1 _ _ E1); [lia | intros t; reflexivity]. }
  assert (TY : Y1 < 2 ^ 128).
  { refine (topz_ok w (fun t => Take (Drop (Drop (Drop t)))) _ Y1 u2 _ _ E2); [lia | intros t; reflexivity]. }
  unfold UB, TOP. split; [exists X0, X1 | exists Y0, Y1]; repeat split; assumption || lia.
Qed.

Theorem STEP_D__spec w rho v r :
  matches rho v stepd_raw -> eval w STEP_D_ v = Some r ->
  matches (fun i => nth i (stepd_spec rho) 0) r stepd_state.
Proof.
  intros Hm He. apply (stepd_tighten w rho v r Hm) in He as Hm'. clear Hm.
  eapply (matches_weaken rho _ stepd_out); [| apply stepd_next].
  exact (cert_sound rho w ir_STEP_D_ STEP_D_ stepd_in stepd_out v r STEP_D__ir stepd_check Hm' He).
Qed.

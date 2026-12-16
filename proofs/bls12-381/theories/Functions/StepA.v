(** * [STEP_A]: an addition step (A8)

    Copied from groth16-bn254/theories/Functions/StepA.v (commit a0290b7).  Changed: BLS12-381's addition
    ([bls12_381/pairing.py: step_body('A', True, True, False)]): it always commits, takes (xB, yB, g_D) (B at ζ
    and c'^-1's factor at z) and has no Frobenius variant; elements of two words; the IR is [tools/ir2rocq.py]'s.

    The input is (((state, run), leaf), (g, d)): the state (D, se, x, y) and so, the run values ([RUN_ANY] and z,
    .., z^11), the leaf (λ and the committed f), g = (xB, yB, g_D), δ's line constants d.  [STEP_A_spec]: if
    [STEP_A] succeeds, the new state is (f(z), se', x', y') and so' = so r2 + (D g_D l_B l_C − f(z)), with the
    slope's relation λ (xB − x) − (yB − y) added to se by Horner's rule in r2. *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Functions.Tighten Functions.StepD.
From BLS12381 Require Import Generated.IRFuncs Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Lemma STEP_A_ir : compile ir_STEP_A = STEP_A.
Proof. vm_compute. reflexivity. Qed.

(** The variables: as [STEP_D]'s up to 36 (D, se, x, y 0 to 3, so 4, the run values 5 to 22, λ 23, 24, f 25 to
    36); xB, yB, g_D 37 to 39; δ's line constants 40 to 43. *)
Definition stepa_gen (lb : Z * Z) : aval :=
  APair (APair (APair (APair (els [bD; bse; bx; by_] 0) (els [bso] 4))
                      (APair (els [KB; KB; KB; KB; KB; KB; R2B] 5) (els (repeat KB 11) 12)))
               (stepdc_leaf lb))
        (APair (els [KB; KB; GB] 37) (els [UB; UB; UB; UB] 40)).

Definition stepa_in : aval := stepa_gen UB.
Definition stepa_raw : aval := stepa_gen (WORD_MAX, WORD_MAX).

Definition stepa_out : aval :=
  Eval vm_compute in match acheck ir_STEP_A stepa_in with Some R => R | None => AUnit end.

Lemma stepa_check : acheck ir_STEP_A stepa_in = Some stepa_out.
Proof. vm_compute. reflexivity. Qed.

Definition stepa_spec (v : nat -> Z) : list Z :=
  let D := v 0%nat in let se := v 1%nat in let x := v 2%nat in let y := v 3%nat in let so := v 4%nat in
  let zeta := v 5%nat in let nxpz2 := v 6%nat in let xcz2 := v 7%nat in let xcz2zeta := v 8%nat in
  let ypz3 := v 9%nat in let ycz3 := v 10%nat in let r2 := v 11%nat in
  let xb := v 37%nat in let yb := v 38%nat in let gd := v 39%nat in
  let lam := v 23%nat + v 24%nat * zeta in
  let eb := lam * (nxpz2 + x) - y in
  let ec := xcz2 * v 40%nat + xcz2zeta * v 41%nat + zeta * v 43%nat + v 42%nat in
  let x2 := lam * lam - x - xb in
  let fz := fz_at v in
  [fz;                                                  (* D' = f(z) *)
   se * r2 + (lam * (xb - x) - (yb - y));               (* se' = se r2 + (λ (xB − x) − (yB − y)) *)
   x2;                                                  (* x' = λ^2 − x − xB *)
   lam * (x - x2) - y;                                  (* y' = λ (x − x') − y *)
   so * r2 + (D * gd * ((eb + ypz3) * (ec + ycz3)) - fz)].  (* so' = so r2 + (D g_D l_B l_C − f(z)) *)

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma stepa_next rho : weaken_ok rho (fun i => nth i (stepa_spec rho) 0) stepa_out step_state.
  Proof.
    unfold stepa_out, step_state, els.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- ?a mod q = ?b mod q =>
             change (eqp a b); cbn [pden nth stepa_spec]; unfold fz_at; cbn [seq map fold_right Nat.add]; ring
         end.
  Qed.
End Spec.

Lemma stepa_tighten w rho v r : matches rho v stepa_raw -> eval w STEP_A v = Some r -> matches rho v stepa_in.
Proof.
  intros Hm He. rewrite <- STEP_A_ir in He. unfold stepa_raw, stepa_in, stepa_gen, stepdc_leaf in *.
  checks_of He; els_cbv_in Hm; destr_matches; topz_facts; clear He; els_cbv; rebuild.
Qed.

Theorem STEP_A_spec w rho v r :
  matches rho v stepa_raw -> eval w STEP_A v = Some r ->
  matches (fun i => nth i (stepa_spec rho) 0) r step_state.
Proof.
  intros Hm He. apply (stepa_tighten w rho v r Hm) in He as Hm'. clear Hm.
  eapply (matches_weaken rho _ stepa_out); [| apply stepa_next].
  exact (cert_sound rho w ir_STEP_A STEP_A stepa_in stepa_out v r STEP_A_ir stepa_check Hm' He).
Qed.

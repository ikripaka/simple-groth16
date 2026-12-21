(** * [STEP_DG], [STEP_DGE]: committing doublings with a window factor (A8)

    [bls12_381/pairing.py: step_body('D', True, True, last)]: as [STEP_D] ([Functions/StepD.v]), and D is also
    multiplied by g_D, the window factors' value at z (one element, an argument): D2 = D^2 g_D.  [STEP_DGE] is the
    last step: it commits f's even and odd parts at z apart, fe = f_0 + f_2 z^2 + .. + f_10 z^10 and fo = f_1 z +
    .. + f_11 z^11 (the state [CORE_LAST] = (fe, fo, se, x, y)). *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Functions.Tighten Functions.StepD.
From BLS12381 Require Import Generated.IRFuncs Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** The variables: as [STEP_D]'s up to 36; g_D 37; δ's line constants 38 to 41. *)
Definition stepdg_gen (lb : Z * Z) : aval :=
  APair (APair (APair (APair (els [bD; bse; bx; by_] 0) (els [bso] 4))
                      (APair (els [KB; KB; KB; KB; KB; KB; R2B] 5) (els (repeat KB 11) 12)))
               (stepdc_leaf lb))
        (APair (els [GB] 37) (els [UB; UB; UB; UB] 38)).

Definition stepdg_in : aval := stepdg_gen UB.
Definition stepdg_raw : aval := stepdg_gen (WORD_MAX, WORD_MAX).

(** f's even and odd parts at z. *)
Definition fe_at (v : nat -> Z) : Z :=
  v 25%nat + fold_right Z.add 0 (map (fun k => v (25 + k)%nat * v (11 + k)%nat) [2; 4; 6; 8; 10]%nat).
Definition fo_at (v : nat -> Z) : Z :=
  fold_right Z.add 0 (map (fun k => v (25 + k)%nat * v (11 + k)%nat) [1; 3; 5; 7; 9; 11]%nat).

(** The step's values but the committed one: (se', x', y', D^2 g_D l_B l_C). *)
Definition stepdg_core (v : nat -> Z) : list Z :=
  let D := v 0%nat in let se := v 1%nat in let x := v 2%nat in let y := v 3%nat in
  let zeta := v 5%nat in let nxpz2 := v 6%nat in let xcz2 := v 7%nat in let xcz2zeta := v 8%nat in
  let ypz3 := v 9%nat in let ycz3 := v 10%nat in let r2 := v 11%nat in let gd := v 37%nat in
  let lam := v 23%nat + v 24%nat * zeta in
  let eb := lam * (nxpz2 + x) - y in
  let ec := xcz2 * v 38%nat + xcz2zeta * v 39%nat + zeta * v 41%nat + v 40%nat in
  let x2 := lam * lam - 2 * x in
  [se * r2 + lam * (2 * y) - 3 * (x * x); x2; lam * (x - x2) - y; D * D * gd * ((eb + ypz3) * (ec + ycz3))].

Definition stepdg_spec (v : nat -> Z) : list Z :=
  let c := stepdg_core v in
  [fz_at v; nth 0 c 0; nth 1 c 0; nth 2 c 0; v 4%nat * v 11%nat + (nth 3 c 0 - fz_at v)].

Definition stepdge_spec (v : nat -> Z) : list Z :=
  let c := stepdg_core v in
  [fe_at v; fo_at v; nth 0 c 0; nth 1 c 0; nth 2 c 0; v 4%nat * v 11%nat + (nth 3 c 0 - (fe_at v + fo_at v))].

(** After the last step: (fe, fo, se, x, y) and so. *)
Definition step_state_last : aval := APair (els [bfe; bfo; bse; bx; by_] 0) (els [bso] 5).

(** ** [STEP_DG] *)

Lemma STEP_DG_ir : compile ir_STEP_DG = STEP_DG.
Proof. vm_compute. reflexivity. Qed.

Definition stepdg_out : aval :=
  Eval vm_compute in match acheck ir_STEP_DG stepdg_in with Some R => R | None => AUnit end.

Lemma stepdg_check : acheck ir_STEP_DG stepdg_in = Some stepdg_out.
Proof. vm_compute. reflexivity. Qed.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma stepdg_next rho : weaken_ok rho (fun i => nth i (stepdg_spec rho) 0) stepdg_out step_state.
  Proof.
    unfold stepdg_out, step_state, els.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- ?a mod q = ?b mod q =>
             change (eqp a b); cbn [pden nth stepdg_spec stepdg_core]; unfold fz_at;
             cbn [seq map fold_right Nat.add]; ring
         end.
  Qed.
End Spec.

Lemma stepdg_tighten w rho v r : matches rho v stepdg_raw -> eval w STEP_DG v = Some r -> matches rho v stepdg_in.
Proof.
  intros Hm He. rewrite <- STEP_DG_ir in He. unfold stepdg_raw, stepdg_in, stepdg_gen, stepdc_leaf in *.
  checks_of He; els_cbv_in Hm; destr_matches; topz_facts; clear He; els_cbv; rebuild.
Qed.

Theorem STEP_DG_spec w rho v r :
  matches rho v stepdg_raw -> eval w STEP_DG v = Some r ->
  matches (fun i => nth i (stepdg_spec rho) 0) r step_state.
Proof.
  intros Hm He. apply (stepdg_tighten w rho v r Hm) in He as Hm'. clear Hm.
  eapply (matches_weaken rho _ stepdg_out); [| apply stepdg_next].
  exact (cert_sound rho w ir_STEP_DG STEP_DG stepdg_in stepdg_out v r STEP_DG_ir stepdg_check Hm' He).
Qed.

(** ** [STEP_DGE], the last step *)

Lemma STEP_DGE_ir : compile ir_STEP_DGE = STEP_DGE.
Proof. vm_compute. reflexivity. Qed.

Definition stepdge_out : aval :=
  Eval vm_compute in match acheck ir_STEP_DGE stepdg_in with Some R => R | None => AUnit end.

Lemma stepdge_check : acheck ir_STEP_DGE stepdg_in = Some stepdge_out.
Proof. vm_compute. reflexivity. Qed.

Section SpecE.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma stepdge_next rho : weaken_ok rho (fun i => nth i (stepdge_spec rho) 0) stepdge_out step_state_last.
  Proof.
    unfold stepdge_out, step_state_last, els.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- ?a mod q = ?b mod q =>
             change (eqp a b); cbn [pden nth stepdge_spec stepdg_core]; unfold fe_at, fo_at;
             cbn [map fold_right Nat.add]; ring
         end.
  Qed.
End SpecE.

Lemma stepdge_tighten w rho v r : matches rho v stepdg_raw -> eval w STEP_DGE v = Some r -> matches rho v stepdg_in.
Proof.
  intros Hm He. rewrite <- STEP_DGE_ir in He. unfold stepdg_raw, stepdg_in, stepdg_gen, stepdc_leaf in *.
  checks_of He; els_cbv_in Hm; destr_matches; topz_facts; clear He; els_cbv; rebuild.
Qed.

Theorem STEP_DGE_spec w rho v r :
  matches rho v stepdg_raw -> eval w STEP_DGE v = Some r ->
  matches (fun i => nth i (stepdge_spec rho) 0) r step_state_last.
Proof.
  intros Hm He. apply (stepdge_tighten w rho v r Hm) in He as Hm'. clear Hm.
  eapply (matches_weaken rho _ stepdge_out); [| apply stepdge_next].
  exact (cert_sound rho w ir_STEP_DGE STEP_DGE stepdg_in stepdge_out v r STEP_DGE_ir stepdge_check Hm' He).
Qed.

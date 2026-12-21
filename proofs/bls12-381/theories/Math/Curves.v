(** * The curves E, E' and the untwist, M-type (B4)

    Copied from groth16-bn254/theories/Math/Curves.v (commit a0290b7).  What changed: E: y^2 = x^3 + 4 (was + 3);
    E': y^2 = x^3 + b', b' = [psi2 TWIST_B] = 4 xi ([b2_xi]; BN254's D-type twist had b' = 3 / xi); the untwist of an
    M-type twist is (x, y) |-> (x / w^2, y / w^3), that is [scale] by w^-1 (BN254: by w).  [on_g1], [on_g2] and
    [eqp] come from [Base/OnCurve.v] and [Base/Zp.v] (BN254: [Main/SetupChecks.v], [Cert/Zp.v]).

    The setup's on-curve checks ([on_g1], [on_g2], equations mod p on Z) mean "on E" and "on E'" in MathComp's
    fields ([on_g1_E], [on_g2_E']).  The affine chord and tangent formulas ([aff_add], [aff_dbl]) over any field
    commute with [scale] for w <> 0 ([scale_add], [scale_dbl]) and with field morphisms ([fmap2_add], [fmap2_dbl]):
    those live in [common/theories/Math/Affine.v], which this file exports.  The untwist, F_p2 in F_p12 by [emb],
    maps E' into E ([untwist_on], as w^6 = xi: [w6_xi]) and keeps the formulas ([untwist_add], [untwist_dbl]). *)

From HB Require Import structures.
From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat.
From Common Require Export Math.Affine.
From BLS12381 Require Base.Zp Base.OnCurve.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C6 := (qpolyC h6).
Local Notation C12 := (qpolyC h12).

(** ** E over F_p and E' over F_p2: the on-curve checks *)
Definition b2 : F2 := psi2 TWIST_B.

Lemma phi_eqp a b : phi a = phi b <-> Base.Zp.eqp a b.
Proof.
  rewrite /Base.Zp.eqp. have Hp : (0 < p)%Z by unfold p; lia.
  split=> [H | H]; last by rewrite -phi_mod H phi_mod.
  apply: phi_inj; try (apply Z.mod_pos_bound; exact Hp). by rewrite !phi_mod.
Qed.

Lemma psi2_eqp a b : psi2 a = psi2 b <-> Base.Zp.eqp a.1 b.1 /\ Base.Zp.eqp a.2 b.2.
Proof.
  have Hp : (0 < p)%Z by unfold p; lia.
  have E : forall c, psi2 c = psi2 (c.1 mod p, c.2 mod p)%Z by move=> [c1 c2]; rewrite /psi2 /= !phi_mod.
  rewrite /Base.Zp.eqp. split=> [H | [H1 H2]]; last by rewrite (E a) (E b) H1 H2.
  have Hr : forall c, reduced2 (c.1 mod p, c.2 mod p)%Z.
  { move=> c. split; apply Z.mod_pos_bound; exact Hp. }
  rewrite (E a) (E b) in H. move: (psi2_inj (Hr a) (Hr b) H) => [-> ->]. by split.
Qed.

Lemma psi2_addp a b : psi2 (a.1 + b.1, a.2 + b.2)%Z = psi2 a + psi2 b.
Proof.
  rewrite /psi2 -in_qpolyD. congr (in_qpoly h2 _).
  rewrite /= !phiD !polyCD mulrDl. exact: addrACA.
Qed.

Lemma psi2_cube x : psi2 (f2mul (f2mul x x) x) = psi2 x ^+ 3.
Proof. by rewrite !psi2_mul -expr2 -exprSr. Qed.

Theorem on_g1_E x y : Base.OnCurve.on_g1 x y <-> on_curve (4%:R : F) (phi x, phi y).
Proof.
  rewrite /on_curve /=.
  have -> : (phi y ^+ 2 = phi x ^+ 3 + 4%:R) = (phi (y * y)%Z = phi (x * x * x + 4)%Z).
  { by rewrite phiD !phiM (@phi_nat 4%Z ltac:(lia)) !exprS expr0 !mulr1 mulrA. }
  exact: iff_sym (phi_eqp _ _).
Qed.

Theorem on_g2_E' x y : Base.OnCurve.on_g2 x y <-> on_curve b2 (psi2 x, psi2 y).
Proof.
  rewrite /on_curve /=.
  have -> : (psi2 y ^+ 2 = psi2 x ^+ 3 + b2) =
    (psi2 (f2mul y y) = psi2 ((f2mul (f2mul x x) x).1 + TWIST_B.1,
                              (f2mul (f2mul x x) x).2 + TWIST_B.2)%Z).
  { by rewrite psi2_addp psi2_cube psi2_mul expr2. }
  apply: iff_sym. exact: psi2_eqp.
Qed.

(** b' = 4 xi ([ref.TWIST_B]). *)
Lemma psi2_4 : psi2 (4, 0)%Z = 4%:R.
Proof.
  rewrite /psi2 /= (@phi_nat 4%Z ltac:(lia)) phi0 polyC0 mul0r addr0 in_qpolyC. exact: rmorph_nat.
Qed.

Lemma b2_xi : b2 = 4%:R * xi2.
Proof. by rewrite /b2 /xi2 -twist_b_xi psi2_mul psi2_4. Qed.

Lemma xi2_neq0 : xi2 != 0.
Proof. apply/eqP => H. have := xi2_not_cube 0. by rewrite H expr0n /= ?mulr0n eqxx. Qed.

(** ** The untwist (x, y) |-> (x / w^2, y / w^3): E'(F_p2) into E(F_p12), keeping the formulas *)
Definition emb (a : F2) : F12 := C12 (C6 a).

Fact emb_zmod : zmod_morphism emb.
Proof. move=> a b. by rewrite /emb !rmorphB. Qed.
Fact emb_monoid : monoid_morphism emb.
Proof. split; [by rewrite /emb !rmorph1 | move=> a b; by rewrite /emb !rmorphM]. Qed.
HB.instance Definition _ := GRing.isZmodMorphism.Build F2 F12 emb emb_zmod.
HB.instance Definition _ := GRing.isMonoidMorphism.Build F2 F12 emb emb_monoid.

Lemma w6_xi : w12 ^+ 6 = emb xi2.
Proof. by rewrite w12_6 xi2_E /emb rmorphD rmorph1 rmorphD rmorph1. Qed.

Lemma w12_neq0 : w12 != 0.
Proof.
  apply/eqP => H. have H6 : emb xi2 = 0 by rewrite -w6_xi H expr0n /= ?mulr0n.
  have H6' : (emb : {rmorphism F2 -> F12}) xi2 = 0 := H6.
  move: xi2_neq0. by rewrite -(fmorph_eq0 emb) H6' eqxx.
Qed.

Lemma emb_xi_neq0 : emb xi2 != 0.
Proof. have H : (emb : {rmorphism F2 -> F12}) xi2 != 0 by rewrite fmorph_eq0 xi2_neq0. exact: H. Qed.

Lemma w12_inv_neq0 : w12^-1 != 0.
Proof. by rewrite invr_eq0 w12_neq0. Qed.

Definition untwist (P : F2 * F2) : F12 * F12 := scale w12^-1 (fmap2 emb P).

Theorem untwist_on P : on_curve b2 P -> on_curve (4%:R : F12) (untwist P).
Proof.
  rewrite /on_curve /untwist /scale /fmap2; cbn [fst snd]; move=> H.
  have H6 : w12^-1 ^+ 6 * emb xi2 = 1 by rewrite exprVn w6_xi mulVf // emb_xi_neq0.
  have H2 : (w12^-1 ^+ 3) ^+ 2 = w12^-1 ^+ 6 by rewrite -exprM.
  have H3 : (w12^-1 ^+ 2) ^+ 3 = w12^-1 ^+ 6 by rewrite -exprM.
  rewrite [(emb _ * _) ^+ 2]exprMn [(emb _ * _) ^+ 3]exprMn H2 H3.
  have E : emb P.2 ^+ 2 = emb P.1 ^+ 3 + 4%:R * emb xi2.
  { have E' : emb (P.2 ^+ 2) = emb (P.1 ^+ 3 + b2) by rewrite H.
    by rewrite b2_xi rmorphD rmorphM rmorph_nat !rmorphXn in E'. }
  rewrite E mulrDl -mulrA [emb xi2 * _]mulrC H6 mulr1. done.
Qed.

Theorem untwist_add P Q : untwist (aff_add P Q) = aff_add (untwist P) (untwist Q).
Proof. by rewrite /untwist fmap2_add scale_add // w12_inv_neq0. Qed.

Theorem untwist_dbl P : untwist (aff_dbl P) = aff_dbl (untwist P).
Proof. by rewrite /untwist fmap2_dbl scale_dbl // w12_inv_neq0. Qed.

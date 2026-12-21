(** * The spec on MathComp's fields (B9)

    New.  [mc_ops K] are a MathComp field's operations as a [Spec.BLS12381.fops] record; [tower_mc] is F_p, F_p2,
    F_p12 of [Math/Fields.v] with [phi], [psi2], [E], [emb] and w^-1 ([Math/Flat.v], [Math/Curves.v]).  On it the
    spec's text is the library's: [gadd] is [GroupLaw.add] ([gadd_mc]), [gbmul] is [PointGroup.bmul]
    ([gbmul_mc]), [gline_at] is [Affine.line_at], [gpow a k] is a^k ([gpow_mc]), the spec's untwist is
    [Curves.untwist] ([untwist_mc]), and the curve tests are [Affine.on_curve] ([on_E_mc], [on_E'_mc]).  The final
    exponent is h as a nat through the sealed [Residue.NZI.nz] ([final_mc]), so no tactic unfolds it. *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From mathcomp Require Import ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Spec.BLS12381.
From BLS12381 Require Math.BLS12381 Algebra.Residue.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

Definition mc_ops (K : fieldType) : fops K :=
  @FOps K 0 1 (fun a b => a + b) (fun a b => a - b) (fun a b => a * b) (fun a => - a) (fun a => a^-1)
       (fun a b => a == b).

Definition tower_mc : tower := @Tower F F2 F12 (mc_ops F) (mc_ops F2) (mc_ops F12) phi psi2 E emb w12^-1.

(** ** Over any field *)
Section Any.
Variable K : fieldType.
Local Notation o := (mc_ops K).

Lemma sq_mc (a : K) : sq o a = a ^+ 2. Proof. by rewrite /sq /= expr2. Qed.
Lemma cube_mc (a : K) : cube o a = a ^+ 3. Proof. by rewrite /cube sq_mc /= -exprSr. Qed.
Lemma two_mc : two o = 2%:R :> K. Proof. by rewrite /two /=. Qed.
Lemma three_mc : three o = 3%:R :> K. Proof. by rewrite /three two_mc /= -(natrD K 2 1). Qed.

Lemma gaff_add_mc (P Q : K * K) : gaff_add o P Q = aff_add P Q.
Proof. by rewrite /gaff_add /gadd_x /gadd_l sq_mc. Qed.

Lemma gaff_dbl_mc (P : K * K) : gaff_dbl o P = aff_dbl P.
Proof. by rewrite /gaff_dbl /gdbl_x /gdbl_l !sq_mc two_mc three_mc. Qed.

Lemma gadd_mc (P Q : option (K * K)) : gadd o P Q = add P Q.
Proof.
  case: P => [p|]; case: Q => [q|] //=. by rewrite gaff_dbl_mc gaff_add_mc.
Qed.

Lemma gneg_mc (P : option (K * K)) : gneg o P = neg P.
Proof. by case: P. Qed.

Lemma gbmul_mc k (P : option (K * K)) : gbmul o k P = bmul k P.
Proof. elim: k => [k IH|k IH|] //=; by rewrite !gadd_mc IH. Qed.

Lemma gzmul_mc k (P : option (K * K)) : (0 < k)%Z -> gzmul o k P = bmul (Z.to_pos k) P.
Proof. case: k => [|k|k] //= _. exact: gbmul_mc. Qed.

Lemma gon_mc (b : K) (P : option (K * K)) : gon o b P = true <-> oc b P.
Proof.
  case: P => [q|] //. rewrite /gon sq_mc cube_mc /= /on_curve.
  split; [by move/eqP | by move=> ->; rewrite eqxx].
Qed.

Lemma gline_at_mc (T : K * K) l (P : K * K) : gline_at o T l P = line_at T l P.
Proof. by []. Qed.

Lemma gline_mc (t s : K * K) (P : K * K) :
  gline o (Some t) (Some s) P =
  if t.1 == s.1 then (if t.2 == - s.2 then P.1 - t.1 else line_at t (dbl_l t) P) else line_at t (add_l t s) P.
Proof. by rewrite /gline /gdbl_l sq_mc two_mc three_mc. Qed.

Lemma gpow_mc (a : K) k : gpow o a k = a ^+ Pos.to_nat k.
Proof.
  elim: k => [k IH|k IH|] /=.
  - rewrite /sq /= IH Pos2Nat.inj_xI exprSr -exprD. congr (_ * _). congr (_ ^+ _).
    rewrite /addn /addn_rec. lia.
  - rewrite /sq /= IH Pos2Nat.inj_xO -exprD. congr (_ ^+ _). rewrite /addn /addn_rec. lia.
  - by rewrite Pos2Nat.inj_1 expr1.
Qed.
End Any.

(** ** On BLS12-381's fields *)

Lemma untwist_mc (q : F2 * F2) : Spec.BLS12381.untwist tower_mc (Some q) = Some (Curves.untwist q).
Proof. by rewrite /Spec.BLS12381.untwist /Curves.untwist /scale /fmap2 (sq_mc (K := F12)) (cube_mc (K := F12)). Qed.

Lemma lift1_mc (P : F * F) : lift1 tower_mc (Some P) = Some (E P.1, E P.2).
Proof. by []. Qed.

Lemma on_E_mc x y : on_E tower_mc (g1_of tower_mc (x, y)) = true <-> on_curve (4%:R : F) (phi x, phi y).
Proof.
  rewrite /on_E /g1_of /=. have -> : phi 4 = 4%:R by rewrite phi_nat.
  exact: (gon_mc (4%:R : F) (Some (phi x, phi y))).
Qed.

Lemma on_E'_mc x y : on_E' tower_mc (g2_of tower_mc (x, y)) = true <-> on_curve b2 (psi2 x, psi2 y).
Proof. exact: (gon_mc b2 (Some (psi2 x, psi2 y))). Qed.

Lemma H_pos : (0 < Math.BLS12381.H)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma H_POS_nz : Pos.to_nat H_POS = Residue.NZI.nz Math.BLS12381.H.
Proof.
  have Hp := H_pos.
  apply: Nat2Z.inj. rewrite positive_nat_Z Residue.NZI.nz_id; first exact: Z.lt_le_incl _ _ Hp.
  by rewrite /H_POS Z2Pos.id.
Qed.

(** The final exponentiation is f |-> (f^-1)^h. *)
Lemma final_mc (f : F12) : final (mc_ops F12) f = f^-1 ^+ Residue.NZI.nz Math.BLS12381.H.
Proof. by rewrite /final gpow_mc H_POS_nz. Qed.

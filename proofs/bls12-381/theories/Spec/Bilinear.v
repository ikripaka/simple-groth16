(** * Bilinearity of the pairing on G1 x G2: the statement, and multiples (B9)

    New.  [bilinear_l] is the textbook fact, for all points of G1 and G2: e(P1 + P2, Q) = e(P1, Q) e(P2, Q).  It is
    labelled axiom 3 of the roadmap, kept as a hypothesis: nothing here declares an axiom, and a theorem that
    uses it says so in its statement.  It names no key, table or input.  G1 and G2 are the spec's own tests: on the
    curve, and [r] P = O.  (For P outside G1 it is not claimed.)

    From it, by double-and-add: e([x] P, Q) = e(P, Q)^x ([bilinear_mul]).  That needs G1 closed under addition
    ([G1_add]: n (P + Q) = n P + n Q, from the group law's [addA] and [addC]). *)

From Stdlib Require Import ZArith Lia PArith.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset ssralg poly.
From mathcomp Require Import qpoly qfpoly zmodp finalg fingroup.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Spec.BLS12381 Spec.Instance Algebra.Core.
From BLS12381 Require Algebra.Residue Math.GroupCerts.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation t := tower_mc.
Local Notation nz := Residue.NZI.nz.

Local Notation H2F := Math.GroupCerts.two_F.
Local Notation H3F := Math.GroupCerts.three_F.
Local Notation H4F := Math.GroupCerts.four_F.

(** ** The statement *)

(** [r] P = O in E(F_p); as [in_G2] for G2. *)
Definition r_tors1 (u : tower) (P : gpt (Kp u)) : bool := if gzmul (op u) r P is None then true else false.
Arguments r_tors1 : clear implicits.

Definition G1 (P : gpt (Kp t)) : Prop := on_E t P = true /\ r_tors1 t P = true.
Definition G2 (Q : gpt (K2 t)) : Prop := on_E' t Q = true /\ in_G2 t Q = true.

Definition bilinear_l : Prop := forall P1 P2 Q, G1 P1 -> G1 P2 -> G2 Q ->
  e t (gadd (op t) P1 P2) Q = e t P1 Q * e t P2 Q.

(** ** G1 is closed under addition *)
Lemma on_E_oc P : on_E t P = true <-> oc (4%:R : F) P.
Proof.
  case: P => [[x y]|] //. rewrite /on_E /=. have -> : phi 4 = 4%:R by rewrite phi_nat.
  exact: (gon_mc (4%:R : F) (Some (x, y))).
Qed.

Lemma r_tors1_mulp P : oc (4%:R : F) P -> r_tors1 t P = true <-> mulp (Pos.to_nat (Z.to_pos r)) P = None.
Proof.
  move=> HP. rewrite /r_tors1. have -> : gzmul (op t) r P = bmul (Z.to_pos r) P by exact: gzmul_mc.
  rewrite (bmul_mulp H2F H3F H4F _ HP). by case: (mulp _ P).
Qed.

Lemma oc_mulp1 n P : oc (4%:R : F) P -> oc (4%:R : F) (mulp n P).
Proof.
  move=> HP. elim: n => [|n IH]; first by [].
  have E : mulp n.+1 P = add P (mulp n P) by []. rewrite E. exact: (@oc_add _ (4%:R : F) H2F _ _ HP IH).
Qed.

Lemma mulp_add n P Q : oc (4%:R : F) P -> oc (4%:R : F) Q -> mulp n (add P Q) = add (mulp n P) (mulp n Q).
Proof.
  move=> HP HQ. elim: n => [|n IH]; first by [].
  have S U : mulp n.+1 U = add U (mulp n U) by [].
  rewrite !S IH. have HnP := oc_mulp1 n HP. have HnQ := oc_mulp1 n HQ.
  move: (mulp n P) (mulp n Q) HnP HnQ => A B HA HB.
  have A4 := addA H2F H3F H4F. have OA U V := @oc_add _ (4%:R : F) H2F U V.
  rewrite -(A4 _ _ _ HP HQ (OA _ _ HA HB)) (A4 _ _ _ HQ HA HB) (addC HQ HA) -(A4 _ _ _ HA HQ HB).
  exact: (A4 _ _ _ HP HA (OA _ _ HQ HB)).
Qed.

Lemma G1_add P Q : G1 P -> G1 Q -> G1 (gadd (op t) P Q).
Proof.
  move=> [/on_E_oc HP RP] [/on_E_oc HQ RQ].
  have -> : gadd (op t) P Q = add P Q by exact: gadd_mc.
  have HS := @oc_add _ (4%:R : F) H2F _ _ HP HQ.
  split; first exact/on_E_oc. apply/(r_tors1_mulp HS).
  by rewrite (mulp_add _ HP HQ) (iffLR (r_tors1_mulp HP) RP) (iffLR (r_tors1_mulp HQ) RQ).
Qed.

(** ** Multiples *)
Section Mul.
Hypothesis B : bilinear_l.

Lemma bmul_bilin k P Q : G1 P -> G2 Q ->
  G1 (gbmul (op t) k P) /\ e t (gbmul (op t) k P) Q = e t P Q ^+ Pos.to_nat k.
Proof.
  move=> HP HQ. elim: k => [k [G IH]|k [G IH]|].
  - have E : gbmul (op t) k~1 P = gadd (op t) (gadd (op t) (gbmul (op t) k P) (gbmul (op t) k P)) P by [].
    have G' := G1_add G G. split; first by rewrite E; exact: G1_add.
    rewrite E (B G' HP HQ) (B G G HQ) IH -exprD -exprSr. congr (_ ^+ _).
    rewrite Pos2Nat.inj_xI /addn /addn_rec. lia.
  - have E : gbmul (op t) k~0 P = gadd (op t) (gbmul (op t) k P) (gbmul (op t) k P) by [].
    split; first by rewrite E; exact: G1_add.
    rewrite E (B G G HQ) IH -exprD. congr (_ ^+ _). rewrite Pos2Nat.inj_xO /addn /addn_rec. lia.
  - split; [exact: HP | by rewrite expr1].
Qed.

Lemma nz_pos k : nz (Z.pos k) = Pos.to_nat k.
Proof. apply: Nat2Z.inj. rewrite (Residue.NZI.nz_id (Pos2Z.is_nonneg k)). by rewrite positive_nat_Z. Qed.
Lemma nz_0 : nz 0 = 0%N. Proof. apply: Nat2Z.inj. exact: (Residue.NZI.nz_id (Z.le_refl 0)). Qed.

(** e(P0 + [x] P, Q) = e(P0, Q) e(P, Q)^x. *)
Theorem bilinear_mul P0 P Q x : G1 P0 -> G1 P -> G2 Q -> (0 <= x)%Z ->
  e t (gadd (op t) P0 (gzmul (op t) x P)) Q = e t P0 Q * e t P Q ^+ nz x.
Proof.
  move=> H0 HP HQ. case: x => [|k|k] Hx; last by case: (Zlt_not_le _ _ (Pos2Z.neg_is_neg k) Hx).
  - rewrite nz_0 expr0 mulr1. have -> : gzmul (op t) 0 P = None by []. by case: P0 {H0}.
  - have [G E] := bmul_bilin k HP HQ. rewrite nz_pos -E. exact: B.
Qed.
End Mul.

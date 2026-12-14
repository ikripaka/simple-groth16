(** * e(-P, Q) = e(P, Q)^-1 for the spec's pairing (B9)

    New.  The spec's verify is a product with e(-A, B) ([Spec/Groth16.v], as [ref.groth16_verify]); the theorem
    states e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta).  The step between them is [e_neg], for every P and Q
    (no group order, no bilinearity):

    - conj = pi^6 ([Algebra/Torus.v]) fixes F_p6, so it fixes E(F_p)'s lifted coordinates, and conj(w) = -w.  An
      untwisted point (x / w^2, y / w^3) has conj(x') = x' and conj(y') = -y' ([twisted]); so have the points the
      group law makes from such points ([gadd_tw]), since the slopes change sign under conj.
    - A chord or tangent line at -P = (x, -y) is minus conj of the line at P; the vertical line is conj of itself
      ([gline_neg]).  So the Miller value at -P is +-conj of the one at P ([miller_neg]).
    - (+-1)^h = 1 (h is a multiple of p^6 - 1: [Residue.final_easy]), and conj e = e^-1 for e = (f^-1)^h, which is
      in the torus T2 ([final_conj_inv]).  So e(-P, Q) = conj(e(P, Q)) = e(P, Q)^-1. *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly qpoly qfpoly.
From mathcomp Require Import zmodp finalg ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Spec.BLS12381 Spec.Instance.
From BLS12381 Require Import Algebra.Torus.
From BLS12381 Require Math.BLS12381 Algebra.Residue.
From Common Require Import Math.Affine Math.GroupLaw.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation o12 := (mc_ops F12).
Local Notation C12 := (qpolyC h12).

(** ** conj on constants *)
Lemma conj0 : conj 0 = 0.
Proof. by rewrite conj_exp expr0n expn_eq0 /= (gtn_eqF (ltn_trans _ pn_gt2)). Qed.

Lemma conj_nat n : conj n%:R = n%:R.
Proof. elim: n => [|n IH]; first exact: conj0. by rewrite mulrS conjD conj1 IH. Qed.

Lemma conj_E a : conj (E a) = E a. Proof. exact: conj_C12. Qed.
Lemma conj_emb a : conj (emb a) = emb a. Proof. exact: conj_C12. Qed.

Lemma conj_winv : conj w12^-1 = - w12^-1. Proof. by rewrite conjV conj_w invrN. Qed.

(** ** Twisted points: conj fixes x and negates y *)
Definition twisted (U : F12 * F12) : Prop := conj U.1 = U.1 /\ conj U.2 = - U.2.
Definition twp (T : option (F12 * F12)) : Prop := if T is Some U then twisted U else True.

Lemma cubeN (R : comNzRingType) (a : R) : (- a) ^+ 3 = - a ^+ 3.
Proof. by rewrite exprS sqrrN mulNr -exprS. Qed.

Lemma untwist_tw q : twisted (Curves.untwist q).
Proof.
  rewrite /Curves.untwist /scale /fmap2 /twisted. cbn [fst snd].
  (* give conjM its arguments: [!conjM] also unfolds the powers into products *)
  split.
  - by rewrite (conjM (emb q.1)) conjX conj_emb conj_winv sqrrN.
  - by rewrite (conjM (emb q.2)) conjX conj_emb conj_winv cubeN mulrN.
Qed.

(** The identities, in any commutative ring (ring does not run on F_p12 itself). *)
Lemma neg_lineR (R : comNzRingType) (a b c d l : R) : - b - c - l * (a - d) = - (b - - c - - l * (a - d)).
Proof. ring. Qed.

Lemma dbl_xR (R : comNzRingType) (l x : R) : (- l) ^+ 2 - 2%:R * x = l ^+ 2 - 2%:R * x.
Proof. by rewrite sqrrN. Qed.

Lemma add_xR (R : comNzRingType) (l x z : R) : (- l) ^+ 2 - x - z = l ^+ 2 - x - z.
Proof. by rewrite sqrrN. Qed.

Lemma y3R (R : comNzRingType) (l x x3 y : R) : - l * (x - x3) - - y = - (l * (x - x3) - y).
Proof. ring. Qed.

Lemma dbl_l_neg U : twisted U -> conj (dbl_l U) = - dbl_l U.
Proof.
  case: U => [x y] [Hx Hy]. rewrite /dbl_l. cbn [fst snd] in Hx. cbn [fst snd] in Hy. cbn [fst snd].
  by rewrite conj_div conjM conjX conjM !conj_nat Hx Hy mulrN invrN mulrN.
Qed.

Lemma add_l_neg U V : twisted U -> twisted V -> conj (add_l U V) = - add_l U V.
Proof.
  case: U => [x y] [Hx Hy]; case: V => [x' y'] [Hx' Hy']. rewrite /add_l. 
  cbn [fst snd] in Hx. cbn [fst snd] in Hy. cbn [fst snd] in Hx'. cbn [fst snd] in Hy'. cbn [fst snd].
  by rewrite conj_div !conjB Hx Hy Hx' Hy' opprK -mulNr opprB [- y' + y]addrC.
Qed.

Lemma aff_tw U l : conj U.1 = U.1 -> conj U.2 = - U.2 -> conj l = - l ->
  forall z, conj z = z -> twisted (l ^+ 2 - U.1 - z, l * (U.1 - (l ^+ 2 - U.1 - z)) - U.2).
Proof.
  move=> Hx Hy Hl z Hz. rewrite /twisted. cbn [fst snd].
  have Hx3 : conj (l ^+ 2 - U.1 - z) = l ^+ 2 - U.1 - z by rewrite !conjB conjX Hl Hx Hz add_xR.
  split; first exact: Hx3.
  by rewrite conjB conjM conjB Hx3 Hl Hx Hy y3R.
Qed.

Lemma aff_dbl_tw U : twisted U -> twisted (aff_dbl U).
Proof.
  move=> HU. have Hl := dbl_l_neg HU. case: HU => Hx Hy.
  have E : aff_dbl U = (dbl_l U ^+ 2 - U.1 - U.1, dbl_l U * (U.1 - (dbl_l U ^+ 2 - U.1 - U.1)) - U.2).
  { rewrite /aff_dbl /dbl_x. have -> : dbl_l U ^+ 2 - 2%:R * U.1 = dbl_l U ^+ 2 - U.1 - U.1.
    { by rewrite mulr2n mulrDl mul1r opprD addrA. }
    by []. }
  rewrite E. exact: aff_tw.
Qed.

Lemma aff_add_tw U V : twisted U -> twisted V -> twisted (aff_add U V).
Proof.
  move=> HU HV. have Hl := add_l_neg HU HV. case: HU => Hx Hy. case: HV => Hx' _.
  rewrite /aff_add /add_x. exact: aff_tw.
Qed.

Lemma gadd_tw T R : twp T -> twp R -> twp (gadd o12 T R).
Proof.
  rewrite gadd_mc. case: T => [U|] //; case: R => [V|] // HU HV. rewrite /add.
  case: (U.1 == V.1); last exact: aff_add_tw.
  case: (U.2 == - V.2) => //. exact: aff_dbl_tw.
Qed.

(** ** The lines at -P *)
Definition sg (s : bool) : F12 := if s then -1 else 1.

Lemma sg_mul s t : sg s * sg t = sg (s (+) t).
Proof. by case: s; case: t; rewrite /sg /= ?mulN1r ?opprK ?mul1r. Qed.

Lemma sg_sq s : sg s ^+ 2 = 1.
Proof. by case: s; rewrite /sg ?sqrrN expr1n. Qed.

Lemma conj_sg s : conj (sg s) = sg s.
Proof. by case: s; rewrite /sg ?conjN conj1. Qed.

Lemma line_at_neg U l x y : conj U.1 = U.1 -> conj U.2 = - U.2 -> conj l = - l ->
  line_at U l (E x, - E y) = - conj (line_at U l (E x, E y)).
Proof.
  move=> Hx Hy Hl. rewrite /line_at. cbn [fst snd].
  by rewrite !conjB conjM conjB conj_E conj_E Hx Hy Hl neg_lineR.
Qed.

Theorem gline_neg T R x y : twp T -> twp R ->
  exists s, gline o12 T R (E x, - E y) = sg s * conj (gline o12 T R (E x, E y)).
Proof.
  case: T => [U|]; last by exists false; rewrite /gline /sg mul1r conj1.
  case: R => [V|]; last by exists false; rewrite /gline /sg mul1r conj1.
  move=> HU HV. rewrite !gline_mc. case: (U.1 == V.1); last first.
  { exists true. have Hl := add_l_neg HU HV. case: HU => Hx Hy.
    by rewrite (line_at_neg _ _ Hx Hy Hl) /sg mulN1r. }
  case: (U.2 == - V.2).
  { exists false. cbn [fst]. case: HU => Hx _. by rewrite /sg mul1r conjB conj_E Hx. }
  exists true. have Hl := dbl_l_neg HU. case: HU => Hx Hy.
  by rewrite (line_at_neg _ _ Hx Hy Hl) /sg mulN1r.
Qed.

(** ** The Miller value at -P *)
Lemma fold_neg x y Q : twisted Q -> forall ks f g s T, twp T -> g = sg s * conj f ->
  exists t,
    (fold_left (mstep o12 (E x, - E y) Q) ks (g, T)).1 =
      sg t * conj (fold_left (mstep o12 (E x, E y) Q) ks (f, T)).1.
Proof.
  move=> HQ. elim=> [|k ks IH] f g s T HT Eg; first by exists s.
  cbn [fold_left]. case: k.
  - (* doubling *)
    have [t Ht] := gline_neg x y HT HT. rewrite /mstep.
    apply: (IH _ _ t); first exact: gadd_tw.
    rewrite Ht Eg !sq_mc conjM conjX exprMn sg_sq mul1r. by rewrite mulrCA.
  - (* addition *)
    have HQ' : twp (Some Q) := HQ.
    have [t Ht] := gline_neg x y HT HQ'. rewrite /mstep.
    apply: (IH _ _ (s (+) t)); first exact: gadd_tw.
    by rewrite Ht Eg conjM -sg_mul mulrACA.
Qed.

Theorem miller_neg x y q :
  exists s, miller o12 (Some (E x, - E y)) (Some (Curves.untwist q)) =
            sg s * conj (miller o12 (Some (E x, E y)) (Some (Curves.untwist q))).
Proof.
  rewrite /miller /mloop.
  apply: (@fold_neg x y _ (untwist_tw q) STEPS 1 1 false (Some (Curves.untwist q))); first exact: untwist_tw.
  by rewrite /sg mul1r conj1.
Qed.

(** ** The final exponentiation *)
Lemma H_gt0 : (0 < Residue.NZI.nz Math.BLS12381.H)%N.
Proof. by rewrite -H_POS_nz; apply/ltP; exact: Pos2Nat.is_pos. Qed.

Lemma sg_final s : sg s ^+ Residue.NZI.nz Math.BLS12381.H = 1.
Proof.
  have Hs : sg s != 0 by case: s; rewrite /sg ?oppr_eq0 oner_eq0.
  rewrite (Residue.final_easy Hs) /easy conj_sg mulfV // expr1n. by [].
Qed.

Lemma final_conj_inv f : conj (final o12 f) = (final o12 f)^-1.
Proof.
  rewrite final_mc. have [->|Hf] := eqVneq f 0.
  { by rewrite invr0 expr0n (gtn_eqF H_gt0) /= invr0 conj0. }
  have Hg : f^-1 != 0 by rewrite invr_eq0.
  rewrite (Residue.final_easy Hg). have HT := T2X (Residue.NZI.nz Residue.N2) (easy_T2 Hg).
  by rewrite (T2_inv HT).
Qed.

Lemma final_sg s f : final o12 (sg s * conj f) = conj (final o12 f).
Proof.
  rewrite !final_mc invfM exprMn conjX conjV.
  have -> : (sg s)^-1 = sg s by case: s; rewrite /sg ?invrN invr1.
  by rewrite sg_final mul1r.
Qed.

(** ** e(-P, Q) = e(P, Q)^-1 *)
Theorem e_neg P Q : e tower_mc (gneg (op tower_mc) P) Q = (e tower_mc P Q)^-1.
Proof.
  rewrite /e /pairing.
  case: P => [[x y]|]; last by rewrite /= /miller final_mc invr1 expr1n invr1.
  case: Q => [q|]; last by rewrite /= /miller final_mc invr1 expr1n invr1.
  rewrite untwist_mc. have -> : lift1 tower_mc (gneg (op tower_mc) (Some (x, y))) = Some (E x, - E y).
  { by rewrite /lift1 /gneg /= rmorphN. }
  have [s ->] := miller_neg x y q. by rewrite final_sg final_conj_inv.
Qed.

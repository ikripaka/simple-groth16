(** * The lines of the Miller loop, M-type (B4)

    Copied from groth16-bn254/theories/Math/Lines.v (commit a0290b7).  What changed: the untwist scales by w^-1
    ([Math/Curves.v]), so the untwisted slope is l / w and the line at P is yP - l xP / w + (l xT - yT) / w^3
    ([line_untwist]; BN254: yP + c3 xP w + c4 w^3); times w^3 it is the program's line yP w^3 + c3 xP w^2 + c4,
    c3 = -l, c4 = l xT - yT ([line_untwist_w3], [pairing.scaled_line]).  The w^3 factor is in F_p12 but not a
    constant of F_p: two lines per step make xi, an element of F_p2, which the final exponentiation kills.

    [line_at T l P] = P.2 - T.2 - l (P.1 - T.1), over any field, and its lemmas are in
    [common/theories/Math/Affine.v]; this file keeps the lines through the untwisted T, with the untwisted chord or
    tangent slope ([line_chord], [line_tangent], and their w^3 forms). *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From BLS12381 Require Import Math.Fields Math.Flat Math.Curves.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** Lines at P in E(F_p) through the untwisted T *)
Lemma untwist_add_l T Q : add_l (untwist T) (untwist Q) = emb (add_l T Q) * w12^-1.
Proof. by rewrite /untwist scale_add_l ?w12_inv_neq0 // fmap2_add_l. Qed.

Lemma untwist_dbl_l T : dbl_l (untwist T) = emb (dbl_l T) * w12^-1.
Proof. by rewrite /untwist scale_dbl_l ?w12_inv_neq0 // fmap2_dbl_l. Qed.

Theorem line_untwist T l (xP yP : F) :
  line_at (untwist T) (emb l * w12^-1) (E xP, E yP) =
  E yP + emb (- l) * E xP * w12^-1 + emb (l * T.1 - T.2) * w12^-1 ^+ 3.
Proof. rewrite /untwist line_scale /fmap2; cbn [fst snd]. by rewrite rmorphN rmorphB rmorphM. Qed.

Lemma winv_w3 : w12^-1 * w12 ^+ 3 = w12 ^+ 2.
Proof. by rewrite exprS mulKf // w12_neq0. Qed.

Lemma winv3_w3 : w12^-1 ^+ 3 * w12 ^+ 3 = 1.
Proof. by rewrite exprVn mulVf // expf_neq0 // w12_neq0. Qed.

(** Times w^3: [pairing.scaled_line], yP w^3 + c3 xP w^2 + c4 with c3 = -l, c4 = l xT - yT. *)
Theorem line_untwist_w3 T l (xP yP : F) :
  line_at (untwist T) (emb l * w12^-1) (E xP, E yP) * w12 ^+ 3 =
  E yP * w12 ^+ 3 + emb (- l) * E xP * w12 ^+ 2 + emb (l * T.1 - T.2).
Proof.
  rewrite line_untwist !mulrDl. congr (_ + _ + _).
  - by rewrite -!mulrA winv_w3.
  - by rewrite -mulrA winv3_w3 mulr1.
Qed.

Theorem line_chord T Q (xP yP : F) :
  line_at (untwist T) (add_l (untwist T) (untwist Q)) (E xP, E yP) * w12 ^+ 3 =
  E yP * w12 ^+ 3 + emb (- add_l T Q) * E xP * w12 ^+ 2 + emb (add_l T Q * T.1 - T.2).
Proof. by rewrite untwist_add_l line_untwist_w3. Qed.

Theorem line_tangent T (xP yP : F) :
  line_at (untwist T) (dbl_l (untwist T)) (E xP, E yP) * w12 ^+ 3 =
  E yP * w12 ^+ 3 + emb (- dbl_l T) * E xP * w12 ^+ 2 + emb (dbl_l T * T.1 - T.2).
Proof. by rewrite untwist_dbl_l line_untwist_w3. Qed.

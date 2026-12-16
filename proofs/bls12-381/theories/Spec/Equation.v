(** * The spec's verify is the Groth16 equation (B9)

    New.  On MathComp's fields, [verify] ([Spec/Groth16.v], the product form with e(-A, B) and one final
    exponentiation) is true iff A and C are on E, B is on E' with [r] B = O, the inputs are in range, and

        e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta)   and   e(A, B) <> 0

    ([verify_equation]).  The final exponentiation of a product is the product of the pairings ([final_mul]), and
    e(-A, B) = e(A, B)^-1 ([Algebra/PairNeg.v]).  e(A, B) <> 0 is part of the statement: with a Miller value 0 on
    both sides the equation would hold with no meaning, and the product form excludes it. *)

From Stdlib Require Import ZArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype ssralg poly qpoly qfpoly zmodp finalg.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.Instance Algebra.PairNeg.
From BLS12381 Require Math.G2.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation o12 := (mc_ops F12).
Local Notation t := tower_mc.

Lemma final_mul f g : final o12 (f * g) = final o12 f * final o12 g.
Proof. by rewrite !final_mc invfM exprMn. Qed.

(** For any multiplicative map: rewriting next to [final] or the Miller terms searches them for minutes, so the
    steps below are stated on variables and applied with [exact:]. *)
Lemma mul_four (K : fieldType) (g : K -> K) : (forall a b, g (a * b) = g a * g b) ->
  forall a b c d, g (1 * a * b * c * d) = g a * g b * g c * g d.
Proof. move=> Hg a b c d. by rewrite mul1r !Hg. Qed.

Definition final_four := mul_four final_mul.

(** A product of four pairings is 1 iff the one-exponentiation test passes. *)
Lemma e_prod_four P1 Q1 P2 Q2 P3 Q3 P4 Q4 :
  e_prod_one t [:: (P1, Q1); (P2, Q2); (P3, Q3); (P4, Q4)] = (e t P1 Q1 * e t P2 Q2 * e t P3 Q3 * e t P4 Q4 == 1).
Proof.
  exact: (f_equal (fun z : F12 => z == 1)
    (final_four (miller o12 (lift1 t P1) (untwist t Q1)) (miller o12 (lift1 t P2) (untwist t Q2))
                (miller o12 (lift1 t P3) (untwist t Q3)) (miller o12 (lift1 t P4) (untwist t Q4)))).
Qed.

(** a^-1 b c d = 1 iff a = b c d and a <> 0, in any field. *)
Lemma inv_prod_eq (K : fieldType) (a b c d : K) : (a^-1 * b * c * d == 1) = (a != 0) && (a == b * c * d).
Proof.
  have [->|Ha] := eqVneq a 0; first by rewrite invr0 !mul0r eq_sym oner_eq0.
  rewrite /= -!mulrA. apply/eqP/eqP => [H|H].
  - by rewrite -[LHS]mulr1 -H mulrA mulfV // mul1r.
  - by rewrite -H mulVf.
Qed.

Lemma e_prod_neg A B P2 Q2 P3 Q3 P4 Q4 :
  e_prod_one t [:: (gneg (op t) A, B); (P2, Q2); (P3, Q3); (P4, Q4)] =
  (e t A B != 0) && (e t A B == e t P2 Q2 * e t P3 Q3 * e t P4 Q4).
Proof.
  apply: (etrans (e_prod_four _ _ _ _ _ _ _ _)).
  apply: (etrans (f_equal (fun z : F12 => z * e t P2 Q2 * e t P3 Q3 * e t P4 Q4 == 1) (e_neg A B))).
  exact: inv_prod_eq.
Qed.

(** [r] B = O, as [Math/G2.v] and [Algebra/Steps.v] state it. *)
Lemma r_pos : (0 < r)%Z. Proof. by vm_compute. Qed.

Lemma in_G2_mc Q : in_G2 t Q = true <-> bmul Math.G2.RP' Q = None.
Proof.
  rewrite /in_G2 (gzmul_mc Q r_pos).
  have -> : Z.to_pos r = Math.G2.RP' by vm_compute.
  by case: (bmul _ _).
Qed.

Theorem verify_equation vk pf xs :
  let A := g1_of t (pr_a pf) in let B := g2_of t (pr_b pf) in let C := g1_of t (pr_c pf) in
  verify t vk pf xs = true <->
  [/\ on_E t A /\ on_E t C, on_E' t B /\ bmul Math.G2.RP' B = None, inputs_ok vk xs, e t A B != 0 &
      e t A B = e t (g1_of t (vk_alpha vk)) (g2_of t (vk_beta vk)) *
                e t (lin_comb t (vk_ic vk) xs) (g2_of t (vk_gamma vk)) * e t C (g2_of t (vk_delta vk))].
Proof.
  move=> A B C.
  have EV : verify t vk pf xs = on_E t A && on_E t C && on_E' t B && in_G2 t B && inputs_ok vk xs && _ :=
    f_equal (andb _) (e_prod_neg A B (g1_of t (vk_alpha vk)) (g2_of t (vk_beta vk))
                        (lin_comb t (vk_ic vk) xs) (g2_of t (vk_gamma vk)) C (g2_of t (vk_delta vk))).
  have HG := in_G2_mc B. rewrite EV {EV}.
  (* the pairings as variables *)
  move: (e t A B) (e t _ _ * e t _ _ * e t _ _) => x y.
  split.
  - move=> /andP [/andP [/andP [/andP [/andP [HA HC] HB] HG'] HI] /andP [H0 /eqP HE]].
    split=> //. split=> //. exact: (iffLR HG HG').
  - move=> [[HA HC] [HB HG'] HI H0 HE]. by rewrite HA HC HB (iffRL HG HG') HI H0 HE eqxx.
Qed.

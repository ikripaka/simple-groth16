(** * Groth16 Verify on BLS12-381, as a specification (B9)

    New (BN254's M7a is open).  [ref.groth16_verify]: the proof (A, B, C) and the public inputs a_1 .. a_n pass
    if A and C are on E, B is on E' and in G2, n is the key's, each a_i is below r, and

        e(-A, B) e(alpha, beta) e(L, gamma) e(C, delta) = 1,   L = IC_0 + sum_i [a_i] IC_i,

    with one final exponentiation for the product ([Spec.BLS12381.e_prod_one]).  A and C need not be in G1.
    Over a [tower], so that it runs on Z ([Spec/ZInst.v]) and is MathComp's on F_p12 ([Spec/Instance.v]). *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Base.Params Spec.BLS12381.
Import ListNotations.
Open Scope bool_scope.

Record vkey := VKey { vk_alpha : g1Z; vk_beta : g2Z; vk_gamma : g2Z; vk_delta : g2Z; vk_ic : list g1Z }.
Record proof := Proof { pr_a : g1Z; pr_b : g2Z; pr_c : g1Z }.

Section Verify.
Variable t : tower.

(** L = IC_0 + sum_i [a_i] IC_i, in E(F_p).  The empty key has L = O. *)
Definition lin_comb (ic : list g1Z) (xs : list Z) : gpt (Kp t) :=
  match ic with
  | [] => None
  | ic0 :: ics =>
      fold_left (fun L ax => gadd (op t) L (gzmul (op t) (fst ax) (g1_of t (snd ax)))) (combine xs ics) (g1_of t ic0)
  end.

Definition inputs_ok (vk : vkey) (xs : list Z) : bool :=
  Nat.eqb (length xs) (pred (length (vk_ic vk))) && forallb (fun a => (0 <=? a)%Z && (a <? r)%Z) xs.

Definition verify (vk : vkey) (pf : proof) (xs : list Z) : bool :=
  let A := g1_of t (pr_a pf) in
  let B := g2_of t (pr_b pf) in
  let C := g1_of t (pr_c pf) in
  on_E t A && on_E t C && on_E' t B && in_G2 t B && inputs_ok vk xs &&
  e_prod_one t [(gneg (op t) A, B); (g1_of t (vk_alpha vk), g2_of t (vk_beta vk));
                (lin_comb (vk_ic vk) xs, g2_of t (vk_gamma vk)); (C, g2_of t (vk_delta vk))].
End Verify.

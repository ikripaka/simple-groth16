(** * Instances of [bilinear_l], computed (B9; a test of the hypothesis, used by nothing)

    [Spec/Bilinear.v]'s [bilinear_l] is assumed, so its form is tested with the spec's own pairing on the Z tower:
    (f_{P1 + P2, Q} / (f_{P1, Q} f_{P2, Q}))^h = 1 for P1 = IC_0, P2 = IC_1 (an addition) and P1 = P2 = IC_1 (a
    doubling), Q = gamma.  `just bls::test-bilinear`, out of prove: two exponentiations by h. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.ZInst Keys.Constants Generated.KeysFixture.

Definition fP (P : gpt Z) : fp12 := miller o12Z (lift1 tower_Z P) (untwist tower_Z (g2_of tower_Z (vk_gamma VK))).
Definition icZ (n : nat) : gpt Z := g1_of tower_Z (nth n (vk_ic VK) (0, 0)%Z).
Definition inst (P1 P2 : gpt Z) : bool := hone (fP (gadd opZ P1 P2)) (f12mul (fP P1) (fP P2)).

Lemma test_add : inst (icZ 0) (icZ 1) = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma test_dbl : inst (icZ 1) (icZ 1) = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

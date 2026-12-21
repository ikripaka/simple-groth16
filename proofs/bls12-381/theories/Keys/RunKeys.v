(** * The checker of the key's constants, run on the fixture's key (B9)

    [Keys/Constants.v]'s [keys_ok] on the constants that tools/keys2rocq.py writes from pairing.Prover
    ([Generated/KeysConst.v]).  By [keys_sound] they satisfy the constants' equation of [Core.core_sound] for every
    public input x < 2^255 ([fixture_constants]), given bilinearity at x ([bilin_at]).  Not in _CoqProject: it takes
    long (8064 entries, three Miller loops, two exponentiations by h), so `just bls::check-keys` builds it alone. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Spec.Groth16 Keys.Constants Generated.KeysFixture Generated.KeysConst.

Lemma run_quick : chk_quick VK KC = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.

Lemma run_b1 : chk_b1 VK KC = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.

Lemma run_top : chk_top VK KC = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.

Theorem fixture_keys_ok : keys_ok VK KC = true.
Proof. unfold keys_ok. rewrite run_quick, run_b1, run_top. reflexivity. Qed.

Definition fixture_constants := fun x => keys_sound (x := x) (eq_refl (vk_ic VK)) fixture_keys_ok.
Definition fixture_delta := fun C => delta_sound C fixture_keys_ok.

Check fixture_constants.
Print Assumptions fixture_constants.
Print Assumptions fixture_delta.

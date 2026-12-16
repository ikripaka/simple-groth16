(** * The fixture's key, from bilinearity on G1 x G2 (B9)

    [Keys/RunKeys.v]'s run plus the point tests of [Keys/Bilinear.v]: for the fixture's key the constants' equation
    of [Core.core_sound] holds for every public input x < 2^255, with [bilinear_l] as the only hypothesis
    ([fixture_constants_all]).  Not in _CoqProject: `just bls::check-keys` builds it after RunKeys.v. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Spec.Groth16 Spec.Bilinear Keys.Constants Keys.Bilinear Keys.RunKeys.
From BLS12381 Require Import Generated.KeysFixture Generated.KeysConst.

Lemma run_points : chk_points VK = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.

Definition fixture_constants_all := fun (B : bilinear_l) x =>
  keys_sound_bilinear B (x := x) (eq_refl (vk_ic VK)) fixture_keys_ok run_points.

Check fixture_constants_all.
Print Assumptions fixture_constants_all.

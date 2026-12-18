(** * [main_sound] for the fixture's key (J2)

    New.  [Join/Sound.v]'s [main_sound] for the key of examples/multiplier_bls12381 ([Generated/KeysFixture.v]'s
    [VK]) and the constants tools/keys2rocq.py writes from it ([Generated/KeysConst.v]'s [KC]): track B's runs give
    [keys_ok VK KC] ([Keys/RunKeys.v]) and [chk_points VK] ([Keys/FixtureKeys.v]); here main's constants are
    checked to be KC's, entry by entry ([prog_consts KC]: δ's 68 lines, 8,064 window entries, 128 of τ's).  So the
    only hypothesis left is bilinearity ([bilinear_l]).  Not in _CoqProject: it needs RunKeys.v (about 37 min);
    `just bls::check-join` builds it after `just bls::check-keys`. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Spec.Groth16 Spec.Bilinear Keys.Constants Keys.RunKeys Keys.FixtureKeys.
From BLS12381 Require Import Generated.KeysFixture Generated.KeysConst Join.Consts Join.Sound.

Lemma fixture_lines : Main.Values.LINES = k_lines KC.
Proof. Time vm_compute. Time reflexivity. Qed.

Lemma fixture_plan : plan_chk KC = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.

Lemma fixture_top : top_chk KC = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.

Definition fixture_prog : prog_consts KC := ProgConsts fixture_lines fixture_plan fixture_top.

Definition main_sound_fixture (Bl : bilinear_l) :=
  main_sound Bl (eq_refl (vk_ic VK)) fixture_keys_ok run_points fixture_prog.

Check main_sound_fixture.
Print Assumptions main_sound_fixture.

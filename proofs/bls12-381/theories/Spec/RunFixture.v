(** * The spec, run on the fixture (B9)

    [Spec.Groth16.verify] computed on [Spec/ZInst.v]'s Z tower, on the fixture's key and proofs
    ([Generated/KeysFixture.v], written by tools/keys2rocq.py, which also runs ref.groth16_verify for [EXPECT]).
    By [ZMorph.verify_Z] the results hold for the spec on MathComp's F_p12: the proof with its public input passes
    ([fixture_passes]), so it satisfies the Groth16 equation ([fixture_equation]), and the same proof with the other
    transaction's input fails ([fixture_fails]).  Not in _CoqProject: each [verify] takes 20 minutes on Z (four
    Miller loops and an exponent of 4314 bits), so `just bls::run-spec` builds this file alone. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.ZInst Generated.KeysFixture.
From BLS12381 Require Spec.Instance Spec.Equation Spec.ZMorph.
Import ListNotations.

Lemma expect_cases : EXPECT = [true; true; false; false].
Proof. reflexivity. Qed.

(** [vm_cast_no_check]: the kernel computes once, at [Qed] (with [vm_compute. reflexivity.] it would be twice). *)
Lemma run_pass : verify tower_Z VK PF XS = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

Lemma run_fail : verify tower_Z VK PF XS2 = false.
Proof. vm_cast_no_check (eq_refl false). Time Qed.

(** ** The same on MathComp's fields *)
Theorem fixture_passes : verify Instance.tower_mc VK PF XS = true.
Proof. exact (eq_trans (eq_sym (ZMorph.verify_Z VK PF XS)) run_pass). Qed.

Theorem fixture_fails : verify Instance.tower_mc VK PF XS2 = false.
Proof. exact (eq_trans (eq_sym (ZMorph.verify_Z VK PF XS2)) run_fail). Qed.

Definition fixture_equation := proj1 (Equation.verify_equation VK PF XS) fixture_passes.

Print Assumptions fixture_equation.
Print Assumptions fixture_fails.

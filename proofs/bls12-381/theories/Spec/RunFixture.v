(** * The spec, run on the fixture (B9)

    [Spec.Groth16.verify] on [Spec/ZInst.v]'s Z tower, on the fixture's key and proofs ([Generated/KeysFixture.v],
    written by tools/keys2rocq.py, which also runs ref.groth16_verify for [EXPECT]).  The proof for the first public
    input passes, and the same proof with the other transaction's input fails, as in Python.  Not in _CoqProject:
    each [verify] takes minutes on Z (four Miller loops and an exponent of 4314 bits), so `just bls::run-spec`
    builds this file alone. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.ZInst Generated.KeysFixture.
Import ListNotations.

Lemma expect_cases : EXPECT = [true; true; false; false].
Proof. reflexivity. Qed.

(** [vm_cast_no_check]: the kernel computes once, at [Qed] (with [vm_compute. reflexivity.] it would be twice). *)
Lemma run_pass : verify tower_Z VK PF XS = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.

Lemma run_fail : verify tower_Z VK PF XS2 = false.
Proof. vm_cast_no_check (eq_refl false). Time Qed.

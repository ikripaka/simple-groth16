(** * [ring] modulo p (G0, frozen)

    Copied from groth16-bn254/theories/Cert/Zp.v (commit a0290b7).  Changed: p is BLS12-381's, from
    [Base.Params] (BN254: [Arith.Constants]); [p_nz] from [p_pos].  Since G5 (roadmap.md, D-G-23) the
    definitions and the ring's lemmas are [Common.Cert.ZpRing]'s, for any p, made this file's by
    [Include ZpRing.Make Modp] with BLS12-381's p; [half3] and the test stay here.

    Equality in F_p as a relation on Z, [eqp x y := x mod p = y mod p], with [ring] for it.  The
    coefficients are integers compared modulo p, so a Montgomery constant's field element (a large
    integer) and the spec's small one (-2, or -3/2 as an integer) are equal when they agree mod p.
    It compares the checker's field expressions ([Cert/IR.v]) with the specs.

    [ring] picks a ring by its carrier, so a ring on Z modulo p would hide the usual one.  It is
    therefore declared inside a section, where it is needed, and is gone after the section:

      Section S.
        Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
        ...
      End S. *)

From Stdlib Require Import ZArith Setoid Morphisms Ring Ring_theory ZArithRing Lia.
From Common Require Cert.ZpRing.
From BLS12381 Require Import Base.Params.
Open Scope Z_scope.

Lemma p_nz : p <> 0.
Proof. pose proof p_pos. lia. Qed.

Module Modp <: ZpRing.Modulus.
  Definition p := p.
  Definition p_nz := p_nz.
End Modp.

(** [eqp], [eqp_equiv], [eqp_add], [eqp_mul], [eqp_sub], [eqp_opp], [Zp_ring], [Zp_ext], [Zp_morph]. *)
Include ZpRing.Make Modp.

(** -3/2 and 3/2 in F_p, as integers. *)
Definition half3 : Z := Eval vm_compute in (3 * ((p + 1) / 2)) mod p.

Lemma half3_spec : eqp (2 * half3) 3.
Proof. vm_compute. reflexivity. Qed.

Section Test.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Example eqp_test (x : Z) : eqp ((p - 2) * x + 3 * x) x.
  Proof. unfold p. ring. Qed.
End Test.

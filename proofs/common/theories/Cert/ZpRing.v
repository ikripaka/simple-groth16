(** * [ring] modulo p, for any p (G5)

    Moved here from groth16-bn254/theories/Cert/Zp.v and bls12-381/theories/Base/Zp.v, which were the same file
    but for p (bls12-381/roadmap.md, D-G-23).  The proofs are BN254's, unchanged.

    Equality in F_p as a relation on Z, [eqp x y := x mod p = y mod p], with [ring] for it.  [Make] is a functor
    over the modulus; each part instantiates it in its own [Zp.v] with [Include], so the names stay the part's
    ([BN254.Cert.Zp.eqp], [BLS12381.Base.Zp.eqp]).  [p] is an [Inline] parameter: in the instance, [eqp]'s body
    reads the part's own constant p, not a copy of it, so a proof that unfolds [eqp] sees the same term as before.

    [ring] picks a ring by its carrier, so a ring on Z modulo p would hide the usual one.  It is therefore declared
    inside a section, where it is needed, and is gone after the section:

      Section S.
        Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
        ...
      End S. *)

From Stdlib Require Import ZArith Setoid Morphisms Ring Ring_theory ZArithRing Lia.
Open Scope Z_scope.

Module Type Modulus.
  Parameter Inline p : Z.
  Axiom p_nz : p <> 0.
End Modulus.

Module Make (Import M : Modulus).

Definition eqp (x y : Z) : Prop := x mod p = y mod p.

#[global] Instance eqp_equiv : Equivalence eqp.
Proof. unfold eqp. split; [intros x | intros x y | intros x y z]; congruence. Qed.

#[global] Instance eqp_add : Proper (eqp ==> eqp ==> eqp) Z.add.
Proof.
  intros a b H c d H'. unfold eqp in *. pose proof p_nz.
  rewrite Z.add_mod, H, H', <- Z.add_mod by lia. reflexivity.
Qed.

#[global] Instance eqp_mul : Proper (eqp ==> eqp ==> eqp) Z.mul.
Proof.
  intros a b H c d H'. unfold eqp in *. pose proof p_nz.
  rewrite Z.mul_mod, H, H', <- Z.mul_mod by lia. reflexivity.
Qed.

#[global] Instance eqp_sub : Proper (eqp ==> eqp ==> eqp) Z.sub.
Proof.
  intros a b H c d H'. unfold eqp in *. pose proof p_nz.
  rewrite Zminus_mod, H, H', <- Zminus_mod. reflexivity.
Qed.

#[global] Instance eqp_opp : Proper (eqp ==> eqp) Z.opp.
Proof.
  intros a b H. rewrite <- (Z.sub_0_l a), <- (Z.sub_0_l b). apply eqp_sub; [reflexivity | exact H].
Qed.

Lemma Zp_ring : ring_theory 0 1 Z.add Z.mul Z.sub Z.opp eqp.
Proof. constructor; intros; unfold eqp; f_equal; ring. Qed.

Lemma Zp_ext : ring_eq_ext Z.add Z.mul Z.opp eqp.
Proof. constructor; [exact eqp_add | exact eqp_mul | exact eqp_opp]. Qed.

Lemma Zp_morph :
  ring_morph 0 1 Z.add Z.mul Z.sub Z.opp eqp 0 1 Z.add Z.mul Z.sub Z.opp
             (fun x y => Z.eqb (x mod p) (y mod p)) (fun x => x).
Proof. constructor; intros; try reflexivity. apply Z.eqb_eq. assumption. Qed.

End Make.

(** * [AZ]: a(z) − z, a window factor's value at z (A8)

    Copied in spirit from groth16-bn254/theories/Functions/Eval.v (commit a0290b7).  Changed: BLS12-381's
    [pairing.py: az_body]: (a as 4 + 2 elements, (z, z^2, z^4, .., z^10)) -> a(z) − z, the value at z of a − w for
    a in F_p6 given by its 6 coefficients (a polynomial in w^2).  It has no checks: a's elements are table
    constants or witness elements already checked by the caller. *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.IRFuncs Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Lemma AZ_ir : compile ir_AZ = AZ.
Proof. vm_compute. reflexivity. Qed.

(** The variables: a_0 .. a_5 are 0 to 5; z, z^2, z^4, z^6, z^8, z^10 are 6 to 11. *)
Definition az_in : aval :=
  APair (APair (els [UB; UB; UB; UB] 0) (els [UB; UB] 4)) (els [KB; KB; KB; KB; KB; KB] 6).

Definition az_out : aval :=
  Eval vm_compute in match acheck ir_AZ az_in with Some R => R | None => AUnit end.

Lemma az_check : acheck ir_AZ az_in = Some az_out.
Proof. vm_compute. reflexivity. Qed.

Definition az_spec (v : nat -> Z) : list Z :=
  [v 0%nat + v 1%nat * v 7%nat + v 2%nat * v 8%nat + v 3%nat * v 9%nat + v 4%nat * v 10%nat
   + v 5%nat * v 11%nat - v 6%nat].

(** The bound of a(z) − z: [AZ]'s own ([pairing.py: az_b]); it is below [GB], which the products of the
    window factors read it with. *)
Definition azb : Z * Z := Eval vm_compute in match az_out with AElem b0 b1 _ => (b0, b1) | _ => (0, 0) end.

Lemma azb_GB : fst azb <= fst GB /\ snd azb <= snd GB.
Proof. split; vm_compute; congruence. Qed.

Definition az_state : aval := els [azb] 0.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma az_next rho : weaken_ok rho (fun i => nth i (az_spec rho) 0) az_out az_state.
  Proof.
    unfold az_out, az_state, els.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- ?a mod q = ?b mod q => change (eqp a b); cbn [pden nth az_spec]; ring
         end.
  Qed.
End Spec.

Theorem AZ_spec w rho v r :
  matches rho v az_in -> eval w AZ v = Some r -> matches (fun i => nth i (az_spec rho) 0) r az_state.
Proof.
  intros Hm He. eapply (matches_weaken rho _ az_out); [| apply az_next].
  exact (cert_sound rho w ir_AZ AZ az_in az_out v r AZ_ir az_check Hm He).
Qed.

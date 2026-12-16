(** * [QCHUNK]: Horner's rule on Q, 8 coefficients at a time (A8)

    Copied in spirit from groth16-bn254/theories/Functions/QChunk.v (commit a0290b7).  Changed: BLS12-381's
    [pairing.py: qchunk_body]: ((qz, z^8), (z .. z^7)), 8 elements of Q -> qz z^8 + q_0 + q_1 z + .. + q_7 z^7.
    It checks the 8 elements below 2^384 first ([tighten]). *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Functions.Tighten.
From BLS12381 Require Import Generated.IRFuncs Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

Lemma QCHUNK_ir : compile ir_QCHUNK = QCHUNK.
Proof. vm_compute. reflexivity. Qed.

(** The variables: qz 0, z^8 1, z .. z^7 2 to 8, q_0 .. q_7 9 to 16. *)
Definition qchunk_gen (lb : Z * Z) : aval :=
  APair (APair (els [bqz; KB] 0) (els (repeat KB 7) 2)) (els (repeat lb 8) 9).

Definition qchunk_in : aval := qchunk_gen UB.
Definition qchunk_raw : aval := qchunk_gen (WORD_MAX, WORD_MAX).

Definition qchunk_out : aval :=
  Eval vm_compute in match acheck ir_QCHUNK qchunk_in with Some R => R | None => AUnit end.

Lemma qchunk_check : acheck ir_QCHUNK qchunk_in = Some qchunk_out.
Proof. vm_compute. reflexivity. Qed.

Definition qchunk_spec (v : nat -> Z) : list Z :=
  [v 0%nat * v 1%nat + v 9%nat
   + fold_right Z.add 0 (map (fun k => v (9 + k)%nat * v (1 + k)%nat) (seq 1 7))].

Definition qchunk_state : aval := els [bqz] 0.

Section Spec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma qchunk_next rho : weaken_ok rho (fun i => nth i (qchunk_spec rho) 0) qchunk_out qchunk_state.
  Proof.
    unfold qchunk_out, qchunk_state, els.
    cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
    repeat match goal with |- _ /\ _ => split end.
    all: match goal with
         | |- _ <= _ => vm_compute; congruence
         | |- ?a mod q = ?b mod q => change (eqp a b); cbn [pden nth qchunk_spec seq map fold_right Nat.add]; ring
         end.
  Qed.
End Spec.

Lemma qchunk_tighten w rho v r :
  matches rho v qchunk_raw -> eval w QCHUNK v = Some r -> matches rho v qchunk_in.
Proof.
  intros Hm He. rewrite <- QCHUNK_ir in He. unfold qchunk_raw, qchunk_in, qchunk_gen in *.
  checks_of He; els_cbv_in Hm; destr_matches; topz_facts; clear He; els_cbv; rebuild.
Qed.

Theorem QCHUNK_spec w rho v r :
  matches rho v qchunk_raw -> eval w QCHUNK v = Some r ->
  matches (fun i => nth i (qchunk_spec rho) 0) r qchunk_state.
Proof.
  intros Hm He. apply (qchunk_tighten w rho v r Hm) in He as Hm'. clear Hm.
  eapply (matches_weaken rho _ qchunk_out); [| apply qchunk_next].
  exact (cert_sound rho w ir_QCHUNK QCHUNK qchunk_in qchunk_out v r QCHUNK_ir qchunk_check Hm' He).
Qed.

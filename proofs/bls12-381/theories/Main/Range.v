(** * [main]'s range check, and the witness's elements below 2^384 (A10, box 3)

    Copied from groth16-bn254/theories/Main/Range.v (commit a0290b7).  Changed: BLS12-381's r ([Base.Params.r],
    255 bits) and main's [n25909] ([Generated/MainRange.v]); [lt_const_t] and [lt_const_spec] copied here from
    BN254's [Arith/Blocks.v] (BLS12-381's [Arith/Blocks.v] was written anew after [fp.py] and lacks them), and
    since G5 (roadmap.md, D-G-23) both parts' copy is [Common.Cert.LtConst]; and [main_elems_low]: the setup's
    2^384 checks on the points and a_c ([Setup.setup_tighten]).

    [n25909] is [curve.py: lt_const_check] of main's public input word (at [false] of main's input) against r:
    [n25909_eq], by computation.  [main_range]: a run of it that succeeds has X < r ([lt_const_spec]).
    [main_elems_low]: a run of the setup that succeeds has the second word of each of the 14 elements (−A, B, C,
    a_c) at most 2^128 − 1, so each element is below 2^384.  The other elements of the witness: Q's by
    [FinalMain.main_final_ok], the committed leaves' by [LoopInv.leaf_low]. *)

From Stdlib Require Import List ZArith Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.MainSetup Generated.MainRange Main.Setup Main.Start Main.FinalMain.
From Common Require Import Cert.LtConst.
Import ListNotations. Open Scope Z_scope.

(** ** main's range check: the public input below r *)

Lemma n25909_eq : n25909 = lt_const_t [false] r.
Proof. vm_compute. reflexivity. Qed.

Theorem main_range E X RW ZW w u :
  0 <= X < 2 ^ 256 -> eval w n25909 (input_of E X RW ZW) = Some u -> X < r.
Proof.
  intros HX H. apply (lt_const_spec w (input_of E X RW ZW) [false] X r).
  - reflexivity.
  - exact HX.
  - unfold r. lia.
  - rewrite <- n25909_eq. unfold succeeds. rewrite H. discriminate.
Qed.

(** ** The setup's 2^384 checks: −A, B, C and a_c *)

Lemma elems_low_gen rho (A B : nat -> Z) :
  (forall i, (3 <= i < 17)%nat -> 0 <= A i < 2 ^ 256 /\ 0 <= B i < 2 ^ 256) ->
  matches rho (VPair (balanced VPair VUnit (map (fun i => elem (A i) (B i)) (seq 3 8)))
                     (VPair (balanced VPair VUnit (map (fun i => elem (A i) (B i)) (seq 11 4)))
                            (balanced VPair VUnit (map (fun i => elem (A i) (B i)) (seq 15 2))))) setup_tight ->
  forall i, (3 <= i < 17)%nat -> B i <= TOP.
Proof.
  intros Hw Hm. unfold setup_tight in Hm.
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat] in Hm.
  cbn [matches] in Hm.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  intros i Hi. do 17 (try (destruct i as [|i])).
  all: try lia.
  all: eapply melem_hi'; [eassumption | apply Hw; lia | apply Hw; lia].
Qed.

(** A run of the setup on main's input that succeeds has each element's second word at most 2^128 − 1. *)
Theorem main_elems_low E X RW ZW w s0 :
  elems_ok E -> eval w main_setup (input_of E X RW ZW) = Some s0 ->
  forall i, (3 <= i < 17)%nat -> snd (E i) <= TOP.
Proof.
  intros HE Hs. destruct (setup_split w _ s0 Hs) as (t & _ & _ & _ & Ht & _).
  pose proof (setup_tighten (rho_of E RW ZW) w (encode 8 X) (xpa_of E) (VPair (encode 8 RW) (encode 8 ZW)) t
                (input_matches E RW ZW HE) Ht) as Hm.
  exact (elems_low_gen _ (fun i => fst (E i)) (fun i => snd (E i)) HE Hm).
Qed.

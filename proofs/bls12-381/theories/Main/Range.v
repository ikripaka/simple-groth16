(** * [main]'s range check, and the witness's elements below 2^384 (A10, box 3)

    Copied from groth16-bn254/theories/Main/Range.v (commit a0290b7).  Changed: BLS12-381's r ([Base.Params.r],
    255 bits) and main's [n25909] ([Generated/MainRange.v]); [lt_const_t] and [lt_const_spec] copied here from
    BN254's [Arith/Blocks.v] (BLS12-381's [Arith/Blocks.v] was written anew after [fp.py] and lacks them); and
    [main_elems_low]: the setup's 2^384 checks on the points and a_c ([Setup.setup_tighten]).

    [n25909] is [curve.py: lt_const_check] of main's public input word (at [false] of main's input) against r:
    [n25909_eq], by computation.  [main_range]: a run of it that succeeds has X < r ([lt_const_spec]).
    [main_elems_low]: a run of the setup that succeeds has the second word of each of the 14 elements (−A, B, C,
    a_c) at most 2^128 − 1, so each element is below 2^384.  The other elements of the witness: Q's by
    [FinalMain.main_final_ok], the committed leaves' by [LoopInv.leaf_low]. *)

From Stdlib Require Import List ZArith Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.MainSetup Generated.MainRange Main.Setup Main.Start Main.FinalMain.
Import ListNotations. Open Scope Z_scope.

(** ** [curve.py: lt_const_check word bound]

    word < bound, for a projected word (at path [q]) and a constant, by its four 64-bit limbs from the most
    significant one: lt0 or (eq0 and (lt1 or ...)).  As BN254's [Arith/Blocks.v]; [and1_t], [or1_t] are
    [Cert/IR.v]'s.  Candidate for [common/] (it does not depend on the curve). *)

Definition kw64 (c : Z) : term := Comp Unit (Const 6 c).
Definition limb_t (q lp : list bool) : term := at_path (q ++ lp) Iden.
Definition lt64_t (a b : term) : term := Comp (Pair a b) (Jet Lt64).
Definition eq64_t (a b : term) : term := Comp (Pair a b) (Jet Eq64).
(** Limb k of a word, counted from the least significant one. *)
Definition limb (x : Z) (k : Z) : Z := (x / 2 ^ (64 * k)) mod 2 ^ 64.

Definition lt_step (q lp : list bool) (c : Z) (acc : term) : term :=
  or1_t (lt64_t (limb_t q lp) (kw64 c)) (and1_t (eq64_t (limb_t q lp) (kw64 c)) acc).

Definition lt_const_t (q : list bool) (bound : Z) : term :=
  Comp (lt_step q [false; false] (limb bound 3)
         (lt_step q [false; true] (limb bound 2)
           (lt_step q [true; false] (limb bound 1)
             (lt64_t (limb_t q [true; true]) (kw64 (limb bound 0)))))) (Jet Verify).

Lemma lt_64_any x y :
  jet_sem Lt64 (VPair (encode 6 x) (encode 6 y)) = Some (bit (x mod 2 ^ 64 <? y mod 2 ^ 64)).
Proof. cbn [jet_sem]. unfold word_op2. rewrite !decode_encode. reflexivity. Qed.

Lemma eq_64_any x y :
  jet_sem Eq64 (VPair (encode 6 x) (encode 6 y)) = Some (bit (x mod 2 ^ 64 =? y mod 2 ^ 64)).
Proof. cbn [jet_sem]. unfold word_op2. rewrite !decode_encode. reflexivity. Qed.

Section Limbs.
  Variable w : env.
  Variable v : value.
  Variable q : list bool.
  Variable X : Z.
  Hypothesis Hq : get_path q v = Some (encode 8 X).

  Lemma limb_eval lp k :
    length lp = 2%nat -> modulus 6 ^ low lp = 2 ^ (64 * k) ->
    eval w (limb_t q lp) v = Some (encode 6 (X / 2 ^ (64 * k))).
  Proof.
    intros Hl Hk. unfold limb_t. rewrite eval_at_path, get_path_app, Hq.
    pose proof (get_path_word lp 6 X) as G. rewrite Hl in G. cbn [Nat.add] in G.
    rewrite G, Hk. reflexivity.
  Qed.

  Lemma lt_step_eval lp k c acc b :
    length lp = 2%nat -> modulus 6 ^ low lp = 2 ^ (64 * k) -> eval w acc v = Some (bit b) ->
    eval w (lt_step q lp c acc) v =
    Some (bit ((limb X k <? c mod 2 ^ 64) || ((limb X k =? c mod 2 ^ 64) && b))).
  Proof.
    intros Hl Hk Ha. unfold lt_step, or1_t, and1_t, lt64_t, eq64_t, kw64. cbn [eval].
    rewrite (limb_eval lp k Hl Hk), Ha. cbn [eval].
    rewrite lt_64_any, eq_64_any. cbn [eval]. rewrite and_1_bits. cbn [eval].
    rewrite or_1_bits. reflexivity.
  Qed.
End Limbs.

Lemma lex2 a c r s M :
  0 < M -> 0 <= r < M -> 0 <= s < M ->
  ((a <? c) || ((a =? c) && (r <? s)))%bool = (a * M + r <? c * M + s).
Proof.
  intros HM Hr Hs.
  destruct (Z.ltb_spec a c), (Z.eqb_spec a c), (Z.ltb_spec r s), (Z.ltb_spec (a * M + r) (c * M + s));
    cbn; try reflexivity; exfalso; nia.
Qed.

Lemma mod_split x k k' :
  0 <= k -> k' = k + 1 -> x mod 2 ^ (64 * k') = limb x k * 2 ^ (64 * k) + x mod 2 ^ (64 * k).
Proof.
  intros Hk ->. unfold limb. replace (64 * (k + 1)) with (64 * k + 64) by ring.
  rewrite Z.pow_add_r, Z.rem_mul_r by (try apply Z.pow_pos_nonneg; lia). ring.
Qed.

Lemma limb_mod x k : limb x k mod 2 ^ 64 = limb x k.
Proof. unfold limb. apply Z.mod_mod. lia. Qed.

Lemma mod_bound x k : 0 <= k -> 0 <= x mod 2 ^ (64 * k) < 2 ^ (64 * k).
Proof. intros Hk. apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia. Qed.

Theorem lt_const_spec w v q X bound :
  get_path q v = Some (encode 8 X) -> 0 <= X < 2 ^ 256 -> 0 <= bound < 2 ^ 256 ->
  (succeeds w (lt_const_t q bound) v <-> X < bound).
Proof.
  intros Hq HX Hb.
  assert (H0 : eval w (lt64_t (limb_t q [true; true]) (kw64 (limb bound 0))) v =
               Some (bit (limb X 0 <? limb bound 0 mod 2 ^ 64))).
  { unfold lt64_t, kw64. cbn [eval]. rewrite (limb_eval w v q X Hq [true; true] 0 eq_refl eq_refl).
    cbn [eval]. rewrite lt_64_any. reflexivity. }
  pose proof (lt_step_eval w v q X Hq [true; false] 1 (limb bound 1) _ _ eq_refl eq_refl H0) as H1.
  pose proof (lt_step_eval w v q X Hq [false; true] 2 (limb bound 2) _ _ eq_refl eq_refl H1) as H2.
  pose proof (lt_step_eval w v q X Hq [false; false] 3 (limb bound 3) _ _ eq_refl eq_refl H2) as H3.
  unfold succeeds, lt_const_t. cbn [eval]. rewrite H3. cbn beta iota. rewrite verify_bit, !limb_mod.
  replace (limb X 0) with (X mod 2 ^ (64 * 1)) by (unfold limb; rewrite Z.mul_0_r, Z.div_1_r; reflexivity).
  replace (limb bound 0) with (bound mod 2 ^ (64 * 1))
    by (unfold limb; rewrite Z.mul_0_r, Z.div_1_r; reflexivity).
  rewrite (lex2 (limb X 1) (limb bound 1) _ _ (2 ^ (64 * 1))) by (apply Z.pow_pos_nonneg || apply mod_bound; lia).
  rewrite <- (mod_split X 1 2), <- (mod_split bound 1 2) by lia.
  rewrite (lex2 (limb X 2) (limb bound 2) _ _ (2 ^ (64 * 2))) by (apply Z.pow_pos_nonneg || apply mod_bound; lia).
  rewrite <- (mod_split X 2 3), <- (mod_split bound 2 3) by lia.
  rewrite (lex2 (limb X 3) (limb bound 3) _ _ (2 ^ (64 * 3))) by (apply Z.pow_pos_nonneg || apply mod_bound; lia).
  rewrite <- (mod_split X 3 4), <- (mod_split bound 3 4) by lia.
  replace (2 ^ (64 * 4)) with (2 ^ 256) by reflexivity.
  rewrite !Z.mod_small by lia.
  destruct (Z.ltb_spec X bound); split; try congruence; lia.
Qed.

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

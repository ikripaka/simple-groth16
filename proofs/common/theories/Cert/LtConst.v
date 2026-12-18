(** * A word below a constant: [curve.py: lt_const_check] (G5)

    Moved here from groth16-bn254/theories/Arith/Blocks.v ([lt_const_t], [lt_const_spec], [and1_t], [or1_t]) and
    bls12-381/theories/Main/Range.v and Cert/IR.v (their copies), which were the same (bls12-381/roadmap.md,
    D-G-23).  The proofs are BN254's, unchanged.  Nothing here depends on the curve.

    [and1_t], [or1_t]: the [And1], [Or1] jets on two bits.  [lt_const_t q bound]: the word at path [q] of the input
    is below [bound], by its four 64-bit limbs from the most significant one: lt0 or (eq0 and (lt1 or ...)), then
    [Verify].  [lt_const_spec]: for a 256-bit word and bound, a run succeeds iff the word is below the bound. *)

From Stdlib Require Import ZArith Bool List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
Import ListNotations.
Open Scope Z_scope.

Definition and1_t (a b : term) : term := Comp (Pair a b) (Jet And1).
Definition or1_t (a b : term) : term := Comp (Pair a b) (Jet Or1).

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
  (* the comparison, limb by limb, is the comparison of the words *)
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

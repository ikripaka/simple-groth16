(** * The key-independent functions [BITS8], [DIGIT8], [BITS4], [DIGIT4] (level 0, A8)

    Copied from groth16-bn254/theories/Functions/Words.v (commit a0290b7).  Changed: no [TOP2] (BLS12-381's
    2^384 checks are [Arith/Blocks.v]'s [topz_t]); [BITS4] and [DIGIT4] added, for the 4-bit digits.

    They read a digit for a table lookup ([curve.py: select_const], [digit_fn]): [BITS<w>] turns a w-bit word into
    its bits, [DIGIT<w>] into its value as a nested sum, and a case tree on it reaches the table's entry.  Each
    theorem holds for every input. *)

From Stdlib Require Import ZArith Bool List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Common Require Import Simplicity.Layout.
From BLS12381 Require Import Generated.Functions.
Import ListNotations.
Open Scope Z_scope.

(** ** [BITS8], [DIGIT8]: a byte *)

Theorem BITS8_eval w x : eval w BITS8 (encode 3 x) = Some (bitlist 8 x).
Proof.
  change BITS8 with (pairs [
    at_path [false; false; false] Iden; at_path [false; false; true] Iden;
    at_path [false; true; false] Iden; at_path [false; true; true] Iden;
    at_path [true; false; false] Iden; at_path [true; false; true] Iden;
    at_path [true; true; false] Iden; at_path [true; true; true] Iden; Unit]).
  cbn [pairs eval]. rewrite !(eval_bit w _ 3 x) by reflexivity. reflexivity.
Qed.

Theorem DIGIT8_eval w x : eval w DIGIT8 (encode 3 x) = Some (VPair (nsum 8 x) VUnit).
Proof.
  change DIGIT8 with (Pair (Comp (Comp Iden BITS8) (digit_tree 8)) Unit).
  cbn [eval]. rewrite BITS8_eval, eval_digit_tree. reflexivity.
Qed.

(** ** [BITS4], [DIGIT4]: a 4-bit word *)

Theorem BITS4_eval w x : eval w BITS4 (encode 2 x) = Some (bitlist 4 x).
Proof.
  change BITS4 with (pairs [
    at_path [false; false] Iden; at_path [false; true] Iden;
    at_path [true; false] Iden; at_path [true; true] Iden; Unit]).
  cbn [pairs eval]. rewrite !(eval_bit w _ 2 x) by reflexivity. reflexivity.
Qed.

Theorem DIGIT4_eval w x : eval w DIGIT4 (encode 2 x) = Some (VPair (nsum 4 x) VUnit).
Proof.
  change DIGIT4 with (Pair (Comp (Comp Iden BITS4) (digit_tree 4)) Unit).
  cbn [eval]. rewrite BITS4_eval, eval_digit_tree. reflexivity.
Qed.

(** ** [select_const] on an aligned digit: the case tree on the digit of the word at [p] reaches its entry *)

Theorem eval_select8 w p v x leaf :
  get_path p v = Some (encode 3 x) ->
  eval w (Comp (Comp (at_path p Iden) DIGIT8) (ctree 8 leaf 0)) v =
  eval w (leaf (x mod 256)) (VPair VUnit VUnit).
Proof.
  intros Hp. cbn [eval]. rewrite eval_at_path, Hp. cbn [eval].
  rewrite DIGIT8_eval, eval_ctree. reflexivity.
Qed.

Theorem eval_select4 w p v x leaf :
  get_path p v = Some (encode 2 x) ->
  eval w (Comp (Comp (at_path p Iden) DIGIT4) (ctree 4 leaf 0)) v =
  eval w (leaf (x mod 16)) (VPair VUnit VUnit).
Proof.
  intros Hp. cbn [eval]. rewrite eval_at_path, Hp. cbn [eval].
  rewrite DIGIT4_eval, eval_ctree. reflexivity.
Qed.

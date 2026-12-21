(** * Tables of big numbers as hexadecimal digits (B9)

    New.  A Z numeral is one kernel node per bit; the key's 8064 table entries (49000 numbers below p) did not
    compile that way in 10 minutes and 10 GB.  Here a number is its hexadecimal digits (Stdlib's
    [Hexadecimal.uint]), one node per digit, turned into Z by the VM when a check runs.  Write one definition per
    window: one list with all the entries is slow in either form. *)

From Stdlib Require Import ZArith List Hexadecimal.
From BLS12381 Require Import Base.Params Spec.ZInst.

Definition hx_of (n : Number.uint) : option Hexadecimal.uint :=
  match n with Number.UIntHexadecimal d => Some d | Number.UIntDecimal _ => None end.
Definition hx_to (d : Hexadecimal.uint) : Number.uint := Number.UIntHexadecimal d.

Declare Scope hx_scope.
Delimit Scope hx_scope with hx.
Number Notation Hexadecimal.uint hx_of hx_to : hx_scope.

Definition hx6 : Type :=
  (Hexadecimal.uint * Hexadecimal.uint * Hexadecimal.uint * Hexadecimal.uint * Hexadecimal.uint * Hexadecimal.uint)%type.

(** (a0, a1, b0, b1, c0, c1) is (a0 + a1 u) + (b0 + b1 u) v + (c0 + c1 u) v^2. *)
Definition of_hx6 (x : hx6) : fp6 :=
  let '(a0, a1, b0, b1, c0, c1) := x in
  f6 (Z.of_hex_uint a0, Z.of_hex_uint a1) (Z.of_hex_uint b0, Z.of_hex_uint b1) (Z.of_hex_uint c0, Z.of_hex_uint c1).

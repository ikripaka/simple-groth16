(** * The curve equations, shared by both tracks (G0, frozen)

    Copied from groth16-bn254/theories/Main/SetupChecks.v (commit a0290b7), lines 17-30: [on_g1], [on_g2] and the
    twist's b'.  What changed: E: y^2 = x^3 + 4 (was + 3); E': y^2 = x^3 + 4 xi, an M-type twist, so b' = 4 xi
    (BN254's b' = 3 / xi), with TWIST_B from [Base.Params]. *)

From Stdlib Require Import ZArith.
From BLS12381 Require Import Base.Params Base.Zp.
Open Scope Z_scope.

(** b' = 4 xi. *)
Lemma twist_b_xi4 : TWIST_B = f2mul (4, 0) XI.
Proof. exact twist_b_xi. Qed.

(** E: y^2 = x^3 + 4 over F_p; E': y^2 = x^3 + b' over F_p2. *)
Definition on_g1 (x y : Z) : Prop := eqp (y * y) (x * x * x + 4).
Definition on_g2 (x y : fp2) : Prop :=
  eqp (fst (f2mul y y)) (fst (f2mul (f2mul x x) x) + fst TWIST_B) /\
  eqp (snd (f2mul y y)) (snd (f2mul (f2mul x x) x) + snd TWIST_B).

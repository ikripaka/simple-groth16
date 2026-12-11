(** * BLS12-381's integers from x (B1)

    Copied from groth16-bn254/theories/Math/BN254.v (commit a0290b7).  What changed: the BLS12 family's formulas in
    x ([ref.py]) instead of BN's; the cofactor h1, Lambda and h; the loop is over the bits of |x| (no NAF).

    [ref.py]: r = x^4 - x^2 + 1, p = (x - 1)^2 r / 3 + x for x = [BLS_X] ([p_of_x], [r_of_x] in [Base.Params]); the
    trace t = x + 1, with #E(F_p) = p + 1 - t = p - x = h1 r for h1 = (x - 1)^2 / 3 ([h1_r]); Lambda = p - x, a
    multiple of r ([r_div_lambda]); h = (p^12 - 1) / r ([h_exact]).  |x| has 64 bits, 6 of them set, so [STEPS]
    ([pairing.loop_steps]) has 63 doublings and 5 additions ([steps_count], [x_abs_bits]).  All by computation.
    That p and r are prime: [Math/Primes.v]. *)

From Stdlib Require Import ZArith List Znumtheory.
From BLS12381 Require Import Base.Params.
Import ListNotations. Open Scope Z_scope.

Definition bls_r (x : Z) : Z := x ^ 4 - x ^ 2 + 1.
Definition bls_p (x : Z) : Z := (x - 1) ^ 2 * bls_r x / 3 + x.
Definition bls_t (x : Z) : Z := x + 1.

Lemma p_of_x : p = bls_p BLS_X.
Proof. vm_compute. reflexivity. Qed.

Lemma r_of_x : r = bls_r BLS_X.
Proof. vm_compute. reflexivity. Qed.

(** 3 divides (x - 1)^2 r exactly: so p is an integer formula in x. *)
Lemma p_exact : ((BLS_X - 1) ^ 2 * r) mod 3 = 0.
Proof. vm_compute. reflexivity. Qed.

(** ** The cofactor of G1: #E(F_p) = p + 1 - t = h1 r *)

(** ref.H1 *)
Definition H1 : Z := (BLS_X - 1) ^ 2 / 3.

Lemma h1_exact : (BLS_X - 1) ^ 2 mod 3 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_value : H1 = 0x396c8c005555e1568c00aaab0000aaab.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_r : H1 * r = p + 1 - bls_t BLS_X.
Proof. vm_compute. reflexivity. Qed.

Lemma h1_r_p_x : H1 * r = p - BLS_X.
Proof. vm_compute. reflexivity. Qed.

(** ** The residue witness's exponent: Lambda = p - x, and h = (p^12 - 1) / r *)

(** ref.LAMBDA *)
Definition LAMBDA : Z := p - BLS_X.

Lemma r_div_lambda : (r | LAMBDA).
Proof. exists H1. unfold LAMBDA. rewrite <- h1_r_p_x. ring. Qed.

(** r divides p^12 - 1 (the embedding degree is 12): h, the final exponent, is exact. *)
Lemma h_exact : (p ^ 12 - 1) mod r = 0.
Proof. vm_compute. reflexivity. Qed.

Definition H : Z := (p ^ 12 - 1) / r.

(** p^12 - 1 = (p^6 - 1) (p^2 + 1) ((p^4 - p^2 + 1) / r) r: the easy and the hard parts of the exponent. *)
Lemma h_split : H = (p ^ 6 - 1) * (p ^ 2 + 1) * ((p ^ 4 - p ^ 2 + 1) / r) /\ (p ^ 4 - p ^ 2 + 1) mod r = 0.
Proof. split; vm_compute; reflexivity. Qed.

(** ** The loop over |x| *)

(** |x| has 64 bits, the top one set, and 6 of them set: ref.ATE_BITS. *)
Definition popcount (bs : list bool) : nat := length (filter (fun b : bool => b) bs).

Lemma x_abs_bits : 2 ^ 63 <= X_ABS < 2 ^ 64 /\ popcount ATE_BITS = 5%nat /\ length ATE_BITS = 63%nat.
Proof. vm_compute. repeat split; discriminate. Qed.

(** [STEPS]: a doubling for each of the 63 bits below the top, and an addition after each set one. *)
Lemma steps_count' :
  length (filter (is_kind KD) STEPS) = 63%nat /\ length (filter (is_kind KA) STEPS) = 5%nat /\
  length STEPS = 68%nat.
Proof. exact steps_count. Qed.

(** The bits read back give |x|: Horner's rule from the top bit 1. *)
Definition bits_val (bs : list bool) : Z := fold_left (fun acc (b : bool) => 2 * acc + (if b then 1 else 0)) bs 1.

Lemma ate_bits_val : bits_val ATE_BITS = X_ABS.
Proof. vm_compute. reflexivity. Qed.

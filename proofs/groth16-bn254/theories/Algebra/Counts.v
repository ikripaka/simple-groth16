(** * M6b's facts by computation

    [pairing.py]'s module notes and [bn254.py]: Λ = 6x + 2 + p − p² + p³ ([bn254.LAMBDA]) is a multiple of r
    ([r_dvd_lambda]), gcd(Λ/r, (p⁶ + 1)/r) = 1 ([lambda_coprime]: every honest Miller value has a residue
    witness), h = (p¹² − 1)/r is a multiple of 27 ([h_27]) and 3 does not divide p⁶ + 1 = #T2 ([p6_not3]: the
    residue's 27th root of unity drops out of E); r | p⁶ + 1 ([r_dvd_p6]).

    The twist's order r(2p − r) is odd ([twist_odd]: no point of order 2, so y ≠ 0 at every doubling).

    [additions_avoid_q] ([pairing.additions_avoid_q]): along [STEPS], T = [k] B before each addition of
    Q = [q] B (q = ±1), and gcd(k − q, r(2p − r)) = 1, so T = Q only if B = O; the loop reaches k = 6x + 2
    before the Frobenius additions ([kend_ate]), and there, for each prime l of r(2p − r) and ψ's eigenvalue μ
    on the l-torsion ([psi_eigen_table], [Math/GroupOrders.v]: [psi_eigen]), T = [6x + 2] B ≠ ψ(B) = [μ] B and
    T + ψ(B) = [6x + 2 + μ] B ≠ −ψ²(B) = [−μ²] B on that component, unless it is O. *)

From Stdlib Require Import ZArith List Lia Bool.
From BN254 Require Import Arith.Constants Pairing.Relations Math.BN254 Math.GroupData.
Import ListNotations. Open Scope Z_scope. Open Scope bool_scope. Open Scope Z_scope.

(** ** The residue witness's exponents *)

Definition LAMBDA : Z := 6 * BN_X + 2 + p - p ^ 2 + p ^ 3.
Definition H12 : Z := (p ^ 12 - 1) / BN_R.

Lemma r_dvd_lambda : LAMBDA mod BN_R = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma r_dvd_p6 : (p ^ 6 + 1) mod BN_R = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma h12_exact : H12 * BN_R = p ^ 12 - 1.
Proof. vm_compute. reflexivity. Qed.

Lemma h_27 : H12 mod 27 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma p6_not3 : (p ^ 6 + 1) mod 3 <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma lambda_coprime : Z.gcd (LAMBDA / BN_R) ((p ^ 6 + 1) / BN_R) = 1.
Proof. vm_compute. reflexivity. Qed.

(** ** The twist's group *)

(** r(2p − r), #E'(F_p2) ([Math/GroupOrders.v]: [card_E']), the product of the primes [L0] .. [L4]. *)
Definition TW : Z := BN_R * (2 * p - BN_R).

Lemma tw_primes : TW = Zpos L0 * Zpos L1 * Zpos L2 * Zpos L3 * Zpos L4.
Proof. vm_compute. reflexivity. Qed.

Lemma twist_odd : Z.odd TW = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The loop's scalars

    [kadds k ss]: the pairs (k, q) at each addition of ±B along the steps [ss], from [k] B; [kend] the scalar
    after them.  The Frobenius steps are checked separately ([frob_avoid]). *)

Fixpoint kadds (k : Z) (ss : list kind) : list (Z * Z) :=
  match ss with
  | [] => []
  | KD :: s => kadds (2 * k) s
  | KAp :: s => (k, 1) :: kadds (k + 1) s
  | KAm :: s => (k, -1) :: kadds (k - 1) s
  | _ :: s => kadds k s
  end.

Fixpoint kend (k : Z) (ss : list kind) : Z :=
  match ss with
  | [] => k
  | KD :: s => kend (2 * k) s
  | KAp :: s => kend (k + 1) s
  | KAm :: s => kend (k - 1) s
  | _ :: s => kend k s
  end.

(** The loop is 86 doublings and additions of ±B, then F1, F2. *)
Definition STEPS86 : list kind := firstn 86 STEPS.

Lemma steps_shape : STEPS = STEPS86 ++ [KF1; KF2] /\
  forallb (fun kd => match kd with KF1 | KF2 => false | _ => true end) STEPS86 = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma kend_ate : kend 1 STEPS = 6 * BN_X + 2.
Proof. vm_compute. reflexivity. Qed.

Lemma kadds_count : length (kadds 1 STEPS) = 21%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem additions_avoid_q k q : In (k, q) (kadds 1 STEPS) -> Z.gcd (k - q) TW = 1.
Proof.
  intros H. assert (Hall : forallb (fun kq => Z.gcd (fst kq - snd kq) TW =? 1) (kadds 1 STEPS) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. apply Z.eqb_eq. exact (Hall _ H).
Qed.

(** ψ's eigenvalue on each prime component, as [Math/GroupOrders.v]'s [psi_eigen_table]. *)
Definition EIGEN : list (Z * Z) :=
  [(Zpos L0, Zpos MU0); (Zpos L1, Zpos MU1); (Zpos L2, Zpos MU2); (Zpos L3, Zpos MU3); (Zpos L4, Zpos MU4)].

Theorem frob_avoid l mu : In (l, mu) EIGEN ->
  (6 * BN_X + 2 - mu) mod l <> 0 /\ (6 * BN_X + 2 + mu + mu * mu) mod l <> 0.
Proof.
  intros H.
  assert (Hall : forallb (fun lm => negb ((6 * BN_X + 2 - snd lm) mod fst lm =? 0) &&
                                     negb ((6 * BN_X + 2 + snd lm + snd lm * snd lm) mod fst lm =? 0)) EIGEN = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. specialize (Hall _ H). cbn [fst snd] in Hall.
  apply andb_prop in Hall as [H1 H2]. apply negb_true_iff, Z.eqb_neq in H1, H2. split; assumption.
Qed.

(** The end check ([Algebra/Steps.v]): [6x + 2] B + ψ(B) − ψ²(B) = −ψ³(B) puts on each prime component l ≠ r
    the factor 6x + 2 + μ − μ² + μ³, which l does not divide; so only the r-component of B survives. *)
Theorem end_avoid l mu : In (l, mu) EIGEN -> l <> Zpos L0 ->
  (6 * BN_X + 2 + mu - mu * mu + mu * mu * mu) mod l <> 0.
Proof.
  intros H Hl.
  assert (Hall : forallb (fun lm => (fst lm =? Zpos L0) ||
                   negb ((6 * BN_X + 2 + snd lm - snd lm * snd lm + snd lm * snd lm * snd lm) mod fst lm =? 0))
                   EIGEN = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. specialize (Hall _ H). cbn [fst snd] in Hall.
  apply orb_prop in Hall as [H1|H1]; [apply Z.eqb_eq in H1; contradiction|].
  apply negb_true_iff, Z.eqb_neq in H1. exact H1.
Qed.

(** Before each addition, the scalar after it is at least 1 (A− never reaches 0). *)
Lemma kadds_pos k q : In (k, q) (kadds 1 STEPS) -> 1 <= k + q.
Proof.
  intros H. assert (Hall : forallb (fun kq => 1 <=? fst kq + snd kq) (kadds 1 STEPS) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. apply Z.leb_le. exact (Hall _ H).
Qed.

Lemma kadds86 : kadds 1 STEPS86 = kadds 1 STEPS.
Proof. vm_compute. reflexivity. Qed.

Lemma kend86 : kend 1 STEPS86 = 6 * BN_X + 2.
Proof. vm_compute. reflexivity. Qed.

(** ψ's eigenvalue on G2 is p mod r. *)
Lemma mu0_p : Zpos MU0 = p mod BN_R.
Proof. vm_compute. reflexivity. Qed.

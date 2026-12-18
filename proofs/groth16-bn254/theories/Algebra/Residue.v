(** * The residue witness in torus form (M6b)

    Copied from BLS12-381's [Algebra/Residue.v] (commit 5656d83's tree); changed for BN254: Λ = 6x + 2 + p − p² +
    p³ ([Counts.LAMBDA]) = LR·r ([lambda_lr]), h = [Counts.H12]; the program's form of c^Λ is
    c^(6x+2) π(c) π²(c)⁻¹ π³(c) ([lambda_split], [lambda_split_inv]).

    N2 = (p⁶ + 1)/r, h = (p¹² − 1)/r = (p⁶ − 1) N2 ([H_N2]).  Λ is prime to N2 ([lambda_gcd]); the proofs use the
    explicit Bezout pair LINV Λ = 1 + KB N2 ([bezout]), all by computation on Z, carried to the exponents (nat)
    by [Z.of_nat] ([nat_*]; nothing unary is ever computed).

    The theorem ([residue]): for f ≠ 0 in F_p12, f^h = 1 iff E(f) = c^Λ for some c in T2.  As f^h = E(f)^N2
    ([final_easy]): if E(f) = c^Λ with c in T2, E(f)^N2 = (c^(p⁶ + 1))^LR = 1; conversely c = E(f)^LINV is in T2
    and c^Λ = E(f) (E(f)^N2 = 1).  A GT element (g^r = 1) is in T2 ([GT_T2]), so [Algebra/Torus.v]'s [compress]
    gives its T2 form.  Soundness needs only the easy half: a nonzero x fixed by conj has x^h = 1 ([fixed_h]), and
    (c^Λ)^h = 1 ([lambda_h]). *)

From Stdlib Require Import ZArith Lia Znumtheory.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype finfield.
From BN254 Require Import Arith.Constants Pairing.Relations Math.BN254 Math.Fields Math.Flat Math.Frobenius.
From BN254 Require Import Algebra.Counts Algebra.Torus.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Notation Fr := (pFrobenius_aut pchar_F12).

(** ** The exponents, on Z *)
Definition r : Z := BN_R.
Definition H : Z := H12.
Definition X62 : Z := (6 * BN_X + 2)%Z.
Definition LR : Z := (LAMBDA / r)%Z.
Definition N2 : Z := ((p ^ 6 + 1) / r)%Z.
Definition EM : Z := (p ^ 6 - 1)%Z.

(** LINV = Λ⁻¹ mod N2 (pow(LAMBDA, -1, N2) in Python). *)
Definition LINV : Z :=
  3826012083221516404361177618099101452601370102101857375939641323500413828963548732631606127109928335391486269835248115567295543670978343842696745095390551900083417947176155339526671171096668140796376284132404088790397708732149067636209362921713149019003098685656873932201095191409344473556978777152433937491539618868266670175910034219855978006040577107668751459024888125325253965179%Z.
Definition KB : Z := ((LINV * LAMBDA - 1) / N2)%Z.

Lemma p6_r : (p ^ 6 + 1 = r * N2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma H_N2 : H = (EM * N2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma bezout : (LINV * LAMBDA = 1 + KB * N2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma lambda_gcd : Z.gcd LAMBDA N2 = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma lambda_lr : LAMBDA = (LR * r)%Z.
Proof. vm_compute. reflexivity. Qed.

(** Λ + p² = 6x + 2 + p + p³. *)
Lemma lambda_frob : (LAMBDA + p ^ 2 = X62 + p + p ^ 3)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma N2_nn : (0 <= N2)%Z. Proof. vm_compute. discriminate. Qed.
Lemma EM_nn : (0 <= EM)%Z. Proof. vm_compute. discriminate. Qed.
Lemma LINV_nn : (0 <= LINV)%Z. Proof. vm_compute. discriminate. Qed.
Lemma KB_nn : (0 <= KB)%Z. Proof. vm_compute. discriminate. Qed.
Lemma LAMBDA_nn : (0 <= LAMBDA)%Z. Proof. vm_compute. discriminate. Qed.
Lemma H_nn : (0 <= H)%Z. Proof. vm_compute. discriminate. Qed.
Lemma LR_nn : (0 <= LR)%Z. Proof. vm_compute. discriminate. Qed.
Lemma r_nn : (0 <= r)%Z. Proof. vm_compute. discriminate. Qed.
Lemma X62_nn : (0 <= X62)%Z. Proof. vm_compute. discriminate. Qed.

(** ** The same, on the exponents (nat).  Trap (BLS12-381): Rocq crashed (exit 139, a stack overflow) when
    [rewrite] matched Z.of_nat (S _) against Z.of_nat (Z.to_nat r * Z.to_nat N2): it reduced the product to a
    unary nat.  So [nz] = Z.to_nat is sealed ([NZI], as [Fields.PNI] seals pn): nothing can unfold it. *)
Module Type NZ.
  Parameter nz : Z -> nat.
  Parameter nz_id : forall z, (0 <= z)%Z -> Z.of_nat (nz z) = z.
End NZ.

Module NZI : NZ.
  Definition nz (z : Z) : nat := Z.to_nat z.
  Lemma nz_id z : (0 <= z)%Z -> Z.of_nat (nz z) = z.
  Proof. exact: Z2Nat.id. Qed.
End NZI.
Import NZI.

Lemma Z_of_nat_muln m n : Z.of_nat (m * n)%N = (Z.of_nat m * Z.of_nat n)%Z.
Proof. by rewrite -multE Nat2Z.inj_mul. Qed.

Lemma Z_of_nat_addn m n : Z.of_nat (m + n)%N = (Z.of_nat m + Z.of_nat n)%Z.
Proof. by rewrite -plusE Nat2Z.inj_add. Qed.

Lemma Z_of_nat_expn m k : Z.of_nat (m ^ k)%N = (Z.of_nat m ^ Z.of_nat k)%Z.
Proof.
  elim: k => [|k IH]; first by [].
  rewrite expnS Z_of_nat_muln IH Nat2Z.inj_succ Z.pow_succ_r //. exact: Nat2Z.is_nonneg.
Qed.

Lemma pnk_Z k : Z.of_nat (pn ^ k)%N = (p ^ Z.of_nat k)%Z.
Proof. by rewrite Z_of_nat_expn pn_eq. Qed.

Lemma nat_p6_r : (pn ^ 6).+1 = (nz r * nz N2)%N.
Proof.
  apply: Nat2Z.inj. rewrite Nat2Z.inj_succ pnk_Z Z_of_nat_muln (nz_id r_nn) (nz_id N2_nn) -p6_r.
  exact: Z.add_1_r.
Qed.

Lemma nat_p6_em : (pn ^ 6)%N = (nz EM).+1.
Proof.
  apply: Nat2Z.inj. rewrite Nat2Z.inj_succ pnk_Z (nz_id EM_nn) /EM -Z.add_1_r.
  by rewrite Z.sub_add.
Qed.

Lemma nat_H : nz H = (nz EM * nz N2)%N.
Proof. apply: Nat2Z.inj. rewrite Z_of_nat_muln (nz_id H_nn) (nz_id EM_nn) (nz_id N2_nn). exact: H_N2. Qed.

Lemma nat_bezout : (nz LINV * nz LAMBDA)%N = (1 + nz KB * nz N2)%N.
Proof.
  apply: Nat2Z.inj. rewrite Z_of_nat_addn !Z_of_nat_muln (nz_id LINV_nn) (nz_id LAMBDA_nn) (nz_id KB_nn).
  rewrite (nz_id N2_nn). exact: bezout.
Qed.

Lemma nat_lambda_lr : nz LAMBDA = (nz LR * nz r)%N.
Proof. apply: Nat2Z.inj. rewrite Z_of_nat_muln (nz_id LAMBDA_nn) (nz_id LR_nn) (nz_id r_nn). exact: lambda_lr. Qed.

Lemma nat_lambda_frob : (nz LAMBDA + pn ^ 2)%N = (nz X62 + pn + pn ^ 3)%N.
Proof.
  apply: Nat2Z.inj. rewrite !Z_of_nat_addn !pnk_Z pn_eq (nz_id LAMBDA_nn) (nz_id X62_nn).
  exact: lambda_frob.
Qed.

Local Open Scope ring_scope.

(** ** f^h = E(f)^N2 *)
Lemma easy_pow f : f != 0 -> easy f = f ^+ nz EM.
Proof.
  move=> Hf. apply: (mulIf Hf). by rewrite easy_mul // conj_exp nat_p6_em exprSr.
Qed.

Theorem final_easy f : f != 0 -> f ^+ nz H = easy f ^+ nz N2.
Proof. move=> Hf. by rewrite nat_H exprM easy_pow. Qed.

(** ** The theorem *)
Lemma T2_pow c : T2 c -> c ^+ (nz r * nz N2) = 1.
Proof. by rewrite T2_exp nat_p6_r => /eqP. Qed.

Theorem residue (f : F12) : f != 0 -> f ^+ nz H = 1 <-> exists c, T2 c /\ easy f = c ^+ nz LAMBDA.
Proof.
  move=> Hf. rewrite final_easy //. split.
  - move=> Hu. exists (easy f ^+ nz LINV). split.
    + have HT := easy_T2 Hf. rewrite T2_exp in HT. rewrite T2_exp.
      by rewrite -exprM mulnC exprM (eqP HT) expr1n.
    + by rewrite -exprM nat_bezout exprD expr1 (mulnC (nz KB)) exprM Hu expr1n mulr1.
  - case=> c [HT ->]. rewrite -exprM nat_lambda_lr -mulnA (mulnC (nz LR)) exprM.
    by rewrite (T2_pow HT) expr1n.
Qed.

(** ** GT is in T2 *)
Lemma GT_T2 g : g ^+ nz r = 1 -> T2 g.
Proof. move=> Hg. by rewrite T2_exp nat_p6_r exprM Hg expr1n. Qed.

(** ** The program's form of c^Λ: c^(6x+2) π(c) π²(c)⁻¹ π³(c) *)
Lemma lambda_split c : c ^+ nz LAMBDA * iter 2 Fr c = c ^+ nz X62 * Fr c * iter 3 Fr c.
Proof. by rewrite !iter_Fr pFrobenius_autE -!exprD nat_lambda_frob. Qed.

Lemma lambda_split_inv c : c != 0 -> c ^+ nz LAMBDA = c ^+ nz X62 * Fr c * (iter 2 Fr c)^-1 * iter 3 Fr c.
Proof.
  move=> Hc. have H2 : iter 2 Fr c != 0 by rewrite iter_Fr expf_neq0.
  apply: (mulIf H2). by rewrite lambda_split [RHS]mulrAC (divfK H2).
Qed.

(** ** The soundness half: what conj fixes, and c^Λ, vanish under h *)
Lemma fixed_h x : conj x = x -> x != 0 -> x ^+ nz H = 1.
Proof. move=> Hx H0. by rewrite final_easy // /easy Hx (mulfV H0) expr1n. Qed.

Lemma mul4 (a b c d : nat) : (a * b * (c * d) = c * (b * d) * a)%N.
Proof. rewrite -!multE. lia. Qed.

Lemma lambda_h (c : F12) : c != 0 -> (c ^+ nz LAMBDA) ^+ nz H = 1.
Proof.
  move=> Hc. have HT := easy_T2 Hc. rewrite T2_exp nat_p6_r in HT.
  rewrite -exprM nat_lambda_lr nat_H mul4 exprM (exprM c) -easy_pow //. by rewrite (eqP HT) expr1n.
Qed.

(** ** The pairing of conj(f): its final exponentiation is 1 iff f's is *)
Lemma final_conj f n : (conj f ^+ n == 1) = (f ^+ n == 1).
Proof.
  rewrite -conjX. apply/eqP/eqP => [H0|->]; last exact: conj1.
  by rewrite -[f ^+ n]conj_conj H0 conj1.
Qed.

(** * The residue witness in torus form (B7)

    New (BN254's M6b has no proof to copy).  [ref.py]: Lambda = p - x = p + |x| = h1 r ([LAMBDA]), N2 =
    (p^6 + 1) / r, h = (p^12 - 1) / r = (p^6 - 1) N2 ([H_N2]).  Lambda is prime to N2 ([lambda_gcd]); the proofs use
    the explicit Bezout pair LINV Lambda = 1 + KB N2 ([bezout]), all by computation on Z, carried to the exponents
    (nat) by [Z.of_nat] ([nat_*]; nothing unary is ever computed).

    The theorem ([residue]): for f <> 0 in F_p12, f^h = 1 iff E(f) = c^Lambda for some c in T2.  As f^h = E(f)^N2
    ([final_easy]): if E(f) = c^Lambda with c in T2, E(f)^N2 = (c^(p^6 + 1))^h1 = 1; conversely c = E(f)^LINV is
    in T2 and c^Lambda = E(f) (E(f)^N2 = 1).  A GT element (g^r = 1) is in T2 ([GT_T2]), so [Algebra/Torus.v]'s
    [compress] gives its T2 form.  The program's form of c^Lambda is pi(c) c^|x| ([lambda_split]).  The pairing
    with x < 0 is the final exponentiation of conj(f): it is 1 iff f's is ([final_conj]). *)

From Stdlib Require Import ZArith Lia Znumtheory.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype finfield.
From BLS12381 Require Import Base.Params Math.BLS12381 Math.Fields Math.Flat Math.Frobenius Algebra.Torus.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Notation Fr := (pFrobenius_aut pchar_F12).

(** ** The exponents, on Z *)
Definition N2 : Z := ((p ^ 6 + 1) / r)%Z.
Definition EM : Z := (p ^ 6 - 1)%Z.

(** LINV = Lambda^-1 mod N2 (computed in [ref.py]: pow(LAMBDA, -1, N2)). *)
Definition LINV : Z :=
  73657837484457123929577535014859239084208326229305940189799186750661879751793534916487796124226718477955283796356631705364746688139516902308947886865292710435873852586419604212770247626789543220463678722010099410178381777970697942244309097020468032597793026680314017846273270788209391237284167498122255085742240061350259380202716740498283463279837584748240110896126180810831753247403836385306227679315313343117625082535194981165263732846714918926217745316614636306767485048658307735054501281751930172845344681135767605384147014596343514871900354732629129045736319763399235555877865457662457178641494460238548319%Z.
Definition KB : Z := ((LINV * LAMBDA - 1) / N2)%Z.

Lemma p6_r : (p ^ 6 + 1 = r * N2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma H_N2 : H = (EM * N2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma bezout : (LINV * LAMBDA = 1 + KB * N2)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma lambda_gcd : Z.gcd LAMBDA N2 = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma lambda_h1 : LAMBDA = (H1 * r)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma lambda_xabs : LAMBDA = (p + X_ABS)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma N2_nn : (0 <= N2)%Z. Proof. vm_compute. discriminate. Qed.
Lemma EM_nn : (0 <= EM)%Z. Proof. vm_compute. discriminate. Qed.
Lemma LINV_nn : (0 <= LINV)%Z. Proof. vm_compute. discriminate. Qed.
Lemma KB_nn : (0 <= KB)%Z. Proof. vm_compute. discriminate. Qed.
Lemma LAMBDA_nn : (0 <= LAMBDA)%Z. Proof. vm_compute. discriminate. Qed.
Lemma H_nn : (0 <= H)%Z. Proof. vm_compute. discriminate. Qed.
Lemma H1_nn : (0 <= H1)%Z. Proof. vm_compute. discriminate. Qed.
Lemma r_nn : (0 <= r)%Z. Proof. vm_compute. discriminate. Qed.
Lemma XA_nn : (0 <= X_ABS)%Z. Proof. vm_compute. discriminate. Qed.

(** ** The same, on the exponents (nat).  Trap: Rocq crashed (exit 139, a stack overflow) when [rewrite] matched
    Z.of_nat (S _) against Z.of_nat (Z.to_nat r * Z.to_nat N2): it reduced the product to a unary nat.  So
    [nz] = Z.to_nat is sealed ([NZI], as [Fields.PNI] seals pn): nothing can unfold it. *)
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

Lemma pn6_Z : Z.of_nat (pn ^ 6)%N = (p ^ 6)%Z.
Proof. by rewrite Z_of_nat_expn pn_eq. Qed.

Lemma nat_p6_r : (pn ^ 6).+1 = (nz r * nz N2)%N.
Proof.
  apply: Nat2Z.inj. rewrite Nat2Z.inj_succ pn6_Z Z_of_nat_muln (nz_id r_nn) (nz_id N2_nn) -p6_r.
  exact: Z.add_1_r.
Qed.

Lemma nat_p6_em : (pn ^ 6)%N = (nz EM).+1.
Proof.
  apply: Nat2Z.inj. rewrite Nat2Z.inj_succ pn6_Z (nz_id EM_nn) /EM -Z.add_1_r.
  by rewrite Z.sub_add.
Qed.

Lemma nat_H : nz H = (nz EM * nz N2)%N.
Proof. apply: Nat2Z.inj. rewrite Z_of_nat_muln (nz_id H_nn) (nz_id EM_nn) (nz_id N2_nn). exact: H_N2. Qed.

Lemma nat_bezout : (nz LINV * nz LAMBDA)%N = (1 + nz KB * nz N2)%N.
Proof.
  apply: Nat2Z.inj. rewrite Z_of_nat_addn !Z_of_nat_muln (nz_id LINV_nn) (nz_id LAMBDA_nn) (nz_id KB_nn).
  rewrite (nz_id N2_nn). exact: bezout.
Qed.

Lemma nat_lambda_h1 : nz LAMBDA = (nz H1 * nz r)%N.
Proof. apply: Nat2Z.inj. rewrite Z_of_nat_muln (nz_id LAMBDA_nn) (nz_id H1_nn) (nz_id r_nn). exact: lambda_h1. Qed.

Lemma nat_lambda_xabs : nz LAMBDA = (pn + nz X_ABS)%N.
Proof. apply: Nat2Z.inj. rewrite Z_of_nat_addn pn_eq (nz_id LAMBDA_nn) (nz_id XA_nn). exact: lambda_xabs. Qed.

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
  - case=> c [HT ->]. rewrite -exprM nat_lambda_h1 -mulnA (mulnC (nz H1)) exprM.
    by rewrite (T2_pow HT) expr1n.
Qed.

(** ** GT is in T2 *)
Lemma GT_T2 g : g ^+ nz r = 1 -> T2 g.
Proof. move=> Hg. by rewrite T2_exp nat_p6_r exprM Hg expr1n. Qed.

(** ** The program's form of c^Lambda: pi(c) c^|x| *)
Lemma lambda_split c : c ^+ nz LAMBDA = Fr c * c ^+ nz X_ABS.
Proof. by rewrite nat_lambda_xabs exprD pFrobenius_autE. Qed.

(** ** The pairing uses conj(f) (x < 0): its final exponentiation is 1 iff f's is *)
Lemma final_conj f n : (conj f ^+ n == 1) = (f ^+ n == 1).
Proof.
  rewrite -conjX. apply/eqP/eqP => [H|->]; last exact: conj1.
  by rewrite -[f ^+ n]conj_conj H conj1.
Qed.

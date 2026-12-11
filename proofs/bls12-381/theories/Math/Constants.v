(** * The pairing's F_p and F_p2 constants as field elements (B5)

    Copied from groth16-bn254/theories/Math/Constants.v (commit a0290b7).  What changed: BLS12-381's relations
    use neither 3/2 (the tangent relation is 2 lambda y - 3 x^2: [pairing.relations]) nor kappa, so those are gone;
    instead 2 and 4 are not 0 in F_p and F_p2 ([two_neq0], [two2_neq0], [four2_neq0]), so b' = 4 xi is not 0
    ([b2_neq0]).  The cube root of unity is psi's omega = N([PSI_X]) ([Math/Frobenius.v]'s [OMEGA_PSI]; BN254's was
    [Main/Final.v]'s [OMEGA]): a nontrivial cube root of 1 in F_p ([omega_cube], [omega_neq1]). *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Math.Frobenius.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** Small integers are not 0 *)
Lemma two_neq0 : (2%:R : F) != 0.
Proof.
  apply/eqP => H.
  have := @phi_inj 2%Z 0%Z ltac:(unfold p; lia) ltac:(unfold p; lia).
  rewrite (@phi_nat 2%Z ltac:(lia)) phi0 H. by move=> /(_ erefl).
Qed.

Lemma psi2_nat (n : nat) : psi2 (Z.of_nat n, 0)%Z = n%:R.
Proof.
  rewrite /psi2 /= (@phi_nat (Z.of_nat n) ltac:(lia)) Nat2Z.id phi0 polyC0 mul0r addr0 in_qpolyC.
  exact: rmorph_nat.
Qed.

Lemma nat2_neq0 (n : nat) : (0 < n)%N -> (Z.of_nat n < p)%Z -> (n%:R : F2) != 0.
Proof.
  move=> /ltP Hn Hp. apply/eqP => H.
  have Hr : reduced2 (Z.of_nat n, 0)%Z by rewrite /reduced2 /=; unfold p in *; lia.
  have Hr0 : reduced2 (0, 0)%Z by rewrite /reduced2 /=; unfold p; lia.
  have := psi2_inj Hr Hr0. rewrite psi2_nat psi2_zero H => /(_ erefl) [E]. lia.
Qed.

Lemma two2_neq0 : (2%:R : F2) != 0.
Proof. by apply: nat2_neq0. Qed.

Lemma four2_neq0 : (4%:R : F2) != 0.
Proof. by apply: nat2_neq0. Qed.

(** b' = 4 xi is not 0. *)
Lemma b2_neq0 : b2 != 0.
Proof. by rewrite b2_xi mulf_neq0 ?four2_neq0 ?xi2_neq0. Qed.

(** ** omega = N([PSI_X]), psi^2 (x, y) = (omega x, -y): a nontrivial cube root of 1 in F_p *)
Lemma omega_cube : phi OMEGA_PSI ^+ 3 = 1.
Proof.
  have E : (OMEGA_PSI * (OMEGA_PSI * OMEGA_PSI) mod p)%Z = 1%Z by vm_compute.
  by rewrite exprS expr2 -!phiM -phi_mod E phi1.
Qed.

Lemma omega_neq1 : phi OMEGA_PSI != 1.
Proof.
  (* [apply/eqP] would compute [phi OMEGA_PSI == 1]. *)
  apply: (contraTneq _ isT) => H.
  have H1 : (0 <= OMEGA_PSI < p)%Z by unfold OMEGA_PSI, p; lia.
  have H2 : (0 <= 1 < p)%Z by unfold p; lia.
  have := @phi_inj OMEGA_PSI 1%Z H1 H2. rewrite phi1 => /(_ H). by unfold OMEGA_PSI.
Qed.

(** psi^2's omega in F_p2 is omega in F_p. *)
Lemma om2_phi : om2 = qpolyC h2 (phi OMEGA_PSI).
Proof. by rewrite /om2 psi2_C /= phi0 rmorph0 mul0r addr0. Qed.

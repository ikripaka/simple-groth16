(** * Track A's facts read as track B's hypotheses (J1)

    New (BN254 has no join yet).  [Main.Impl.impl_spec] states the program's facts on Z (mod p, [Base.Zp.eqp]);
    track B's theorems take them in MathComp's F_p, F_p2 ([Math.Fields.phi], [psi2]).  Here:

    - [eqp_phi]: x ≡ y (mod p) gives phi x = phi y; [on_g1_E], [on_g1_neg_E], [on_g2_E']: [Base.OnCurve]'s checks
      as [Spec.BLS12381.on_E], [on_E'] on the tower [tower_mc];
    - [proof_of E RW ZW]: the proof (A, B, C) that main reads from its input's elements: A = −(rho 3, rho 4) (the
      program's P is −A, as the witness gives it), B = (rho 5, rho 6, rho 7, rho 8), C = (rho 9, rho 10), with
      rho = [Start.rho_of]; [links_PBC]: [Sound.links]' parts for P, B and C;
    - [eq_at_z]: the identity check (S(z) ≡ Q(z) M(z)) as [RootProg.root_count_prog]'s hypothesis, with Q the
      polynomial [pphi (q_coefs Qe)];
    - [challenges] (R-B-04): r = cR phi(RW), r2 = cR phi(RW mod 2^128), z = cR phi(ZW), cR = phi(R^-1) ≠ 0, the
      words as [BadCount.rch], [r2ch] read them.
    - [sizes_main]: R-B-02's sizes, and [WIN_COUNTS] = [Degree.WIN_PLAN] by [reflexivity]. *)

From Stdlib Require Import ZArith Lia List String.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype ssralg poly qpoly zmodp ring_tactic.
From Common Require Import Simplicity.Value Simplicity.Term.
From Common Require Import Math.Affine.
From BLS12381 Require Import Base.Params Math.Fields Math.Curves Math.Flat Spec.BLS12381 Spec.Groth16 Spec.Instance
  Spec.ZInst Spec.ZMorph Algebra.Param Algebra.LinkMiller Algebra.Link Algebra.Degree Keys.Lines.
From BLS12381 Require Base.Zp Base.OnCurve Pairing.Relations Arith.Constants Arith.Blocks.
From BLS12381 Require Main.Setup Main.Start Main.FinalMain Main.Impl.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation t := tower_mc.

(** ** F_p and the curves *)

Lemma eqp_phi a b : Base.Zp.eqp a b -> phi a = phi b.
Proof. rewrite /Base.Zp.eqp => H. by rewrite -phi_mod H phi_mod. Qed.

Lemma phi4 : phi 4 = 4%:R :> F. Proof. by rewrite phi_nat. Qed.

Lemma on_g1_curve x y : Base.OnCurve.on_g1 x y -> on_curve (4%:R : F) (phi x, phi y).
Proof.
  move=> /eqp_phi. rewrite /on_curve /= !phiM phiD !phiM phi4 => H. by rewrite expr2 H exprS expr2 mulrA.
Qed.

Lemma on_g1_E x y : Base.OnCurve.on_g1 x y -> on_E t (g1_of t (x, y)).
Proof. move=> /on_g1_curve H. exact/(on_E_mc x y).2. Qed.

Lemma on_g1_neg_E x y : Base.OnCurve.on_g1 x y -> on_E t (g1_of t (x, ((- y) mod p)%Z)).
Proof.
  move=> /on_g1_curve H. apply/(on_E_mc _ _).2. move: H. by rewrite /on_curve /= phi_mod phiN sqrrN.
Qed.

Lemma on_g2_E' x y : Base.OnCurve.on_g2 x y -> on_E' t (g2_of t (x, y)).
Proof.
  move=> [H1 H2]. apply/(on_E'_mc x y).2. rewrite /on_curve /=.
  have E : psi2 (f2mul y y) = psi2 (u2add (f2mul (f2mul x x) x) TWIST_B).
  { apply: psi2_ext; rewrite /u2add /=; exact: eqp_phi. }
  move: E. rewrite psi2_u2add !psi2_mul => E. by rewrite expr2 E exprS expr2 mulrA.
Qed.

(** ** The proof main reads *)

Section Proof.
Variables (E : nat -> Z * Z) (X RW ZW : Z) (w : env).
Local Notation rho := (Main.Start.rho_of E RW ZW).
Local Notation v := (Main.FinalMain.main_values E X RW ZW w).

Definition proof_of : proof :=
  Proof (rho 3, ((- rho 4) mod p)%Z) ((rho 5, rho 6), (rho 7, rho 8)) (rho 9, rho 10).

Lemma links_P : Pv v = (phi (pr_a proof_of).1, - phi (pr_a proof_of).2).
Proof. by rewrite /Pv /= phi_mod phiN opprK. Qed.

Lemma links_B : Bv v = pt2 (pr_b proof_of).
Proof. by []. Qed.

Lemma links_C : Cv v = (phi (pr_c proof_of).1, phi (pr_c proof_of).2).
Proof. by []. Qed.

(** −A, B, C on their curves, as [Spec.Groth16.verify] reads them. *)
Lemma curves_of :
  (Base.OnCurve.on_g1 (rho 3) (rho 4) /\ Base.OnCurve.on_g2 (rho 5, rho 6) (rho 7, rho 8) /\
   Base.OnCurve.on_g1 (rho 9) (rho 10)) ->
  [/\ on_E t (g1_of t (pr_a proof_of)), on_E t (g1_of t (pr_c proof_of)) & on_E' t (g2_of t (pr_b proof_of))].
Proof.
  move=> [HA [HB HC]]. split; [exact: on_g1_neg_E | exact: on_g1_E | exact: on_g2_E'].
Qed.

(** R-B-02: the values' sizes. *)
Lemma sizes_main : [/\ sizes_ok v, List.length (Relations.vac v) = 6%N & map (@List.length _) (Relations.vwin v) = WIN_PLAN].
Proof.
  have [Hac [Hta [Hf [Hw Hc]]]] := Main.Impl.main_values_shape E X RW ZW w.
  have Sa : size (Relations.vac v) = 6%N by exact: Hac.
  have St : size (Relations.vtau v) = 6%N by exact: Hta.
  split; [|exact: Hac|exact: Hc].
  split.
  - by rewrite Sa.
  - by rewrite St.
  - move=> i. apply/leP. exact: Hf.
  - move=> i a Ha. have H : size a = 6%N by exact: (Hw i a Ha). by rewrite H.
Qed.
End Proof.

Lemma win_counts : Main.Impl.WIN_COUNTS = WIN_PLAN.
Proof. reflexivity. Qed.

(** ** The identity check in F_p *)

Lemma phi_powz z n : phi (z ^ Z.of_nat n) = phi z ^+ n.
Proof.
  elim: n => [|n IH]; first by rewrite /= phi1 expr0.
  by rewrite Nat2Z.inj_succ (Z.pow_succ_r _ _ (Nat2Z.is_nonneg n)) phiM IH exprS.
Qed.

Lemma M_at (x : F) : Flat.M.[x] = x ^+ 12 - 2%:R * x ^+ 6 + 2%:R.
Proof.
  rewrite /Flat.M /Flat.Mlow hornerD hornerXn hornerD hornerN hornerCM hornerXn hornerC. ring.
Qed.

Lemma eq_at_z z a S : Base.Zp.eqp S (Relations.peval a z * (z ^ 12 - 2 * z ^ 6 + 2)) ->
  phi S = (pphi a * Flat.M).[phi z].
Proof.
  move=> /eqp_phi ->. rewrite hornerM M_at phiM phi_peval.
  change 12%Z with (Z.of_nat 12). change 6%Z with (Z.of_nat 6).
  have P2 : phi 2 = 2%:R :> F by rewrite phi_nat.
  by rewrite phiD phiB phiM !phi_powz P2.
Qed.

Lemma size_pphi a : (size (pphi a) <= List.length a)%N.
Proof. rewrite /pphi. apply: leq_trans (size_Poly _) _. by rewrite size_map. Qed.

(** ** The challenges as words (R-B-04) *)

Definition cR : 'F_pn := phi Arith.Constants.R_inv.

(** On variables: [phi] of the constants would unfold to unary nats. *)
Lemma unit_nz (a b : Z) : ((a * a * b) mod p = 1)%Z -> phi b != 0.
Proof.
  move=> H1. apply/eqP => Hb. have := congr1 phi H1. rewrite phi_mod !phiM Hb mulr0 phi1 => /esym/eqP.
  by rewrite oner_eq0.
Qed.

Lemma cR_nz : cR != 0 :> 'F_pn.
Proof.
  have H1 := Arith.Constants.R_inv_spec. rewrite Arith.Constants.q_eq in H1. exact: unit_nz H1.
Qed.

Lemma phi_fe2_gen (a b W : Z) : phi (((W + 0 * a) * b) mod p) = phi b * phi W.
Proof. by rewrite phi_mod phiM mulrC Z.mul_0_l Z.add_0_r. Qed.

Lemma phi_fe2 W : phi (Arith.Blocks.fe2 W 0) = cR * phi W.
Proof. rewrite /Arith.Blocks.fe2 Arith.Constants.q_eq. exact: phi_fe2_gen. Qed.

Lemma phi_wval W : phi (Main.Setup.wval W) = cR * phi W.
Proof. rewrite /Main.Setup.wval /=. rewrite phiD phiM phi1 phi0 mulr1 addr0. exact: phi_fe2. Qed.

Lemma challenges E RW ZW :
  [/\ phi (Main.Start.rho_of E RW ZW 0) = cR * phi ZW, phi (Main.Start.rho_of E RW ZW 1) = cR * phi RW &
      phi (Main.Start.rho_of E RW ZW 2) = cR * phi (RW mod 2 ^ 128)%Z].
Proof. by split; rewrite /= ?phi_wval ?phi_fe2. Qed.

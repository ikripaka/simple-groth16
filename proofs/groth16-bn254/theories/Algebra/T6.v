(** * The window factors in F_p12: T6 compression (M6b)

    New (BLS12-381's window factors are a − w, with no T6 form).  [Relations.step] multiplies N by σ(b) + b₂ and D
    by σ(b) − b₂ for each window entry b = (b₁, b₂), and both by w after an odd count.  Read in F_p12 ([R12]:
    [Param.ring_at] with [Flat.E] and w), an F_p2 constant is its image [emb (psi2 a)] ([phi12]) and
    σ = (κ + b₁²) w + b₁ b₂ w³ + b₂² w⁵ ([sigma12], [sig]).

    - σ is odd in w, so conj σ = −σ ([sig_conj]) and conj(σ + b₂) = −(σ − b₂) ([fac_conj]); σ ± b₂ are 0 only
      when b₂ = 0 ([fac_neq0]).
    - g = (σ + b₂)/(σ − b₂) is in T2 ([gfac_T2]), and E(σ + b₂) = −g⁻¹ ([easy_fac]).
    - T6 form: with b₀ = (κ + b₁²)/b₂, b₀ b₂ − b₁² = κ ([b0_kappa]), σ = b₂ s for s = b₀ w + b₁ w³ + b₂ w⁵
      ([sig_s]), so g = (s + 1)/(s − 1) ([gfac_s]).
    - A step's windows: the fold multiplies N by [pN] and D by [pD] ([wfold12]); conj(pN) = (−1)^n pD
      ([conj_pN]), so with the extra w for an odd count, conj(N's factor) = D's factor ([conj_wN]).

    That the key's table entries give the 2^k-th roots of e(IC_i, γ)-products is M7a's checker. *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp.
From mathcomp Require Import ring_tactic.
From BN254 Require Import Arith.Constants Math.Fields Math.Flat Math.Curves Algebra.Param Algebra.Torus.
From BN254 Require Math.Frobenius Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, radd, rsub, rmul, rk, rX, fp2).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** [Relations] in F_p12 *)
Definition R12 : ring_ops := ring_at (E : {rmorphism F -> F12}) w12.

Lemma E9 : E (phi 9) = 9%:R.
Proof. by rewrite (@phi_nat 9%Z ltac:(lia)) rmorph_nat. Qed.

Lemma phi12 a : Relations.phi R12 a = emb (psi2 a).
Proof.
  rewrite /Relations.phi /Relations.U /Relations.X3 /= Frobenius.emb_psi2.
  have W : w12 * w12 * w12 * (w12 * w12 * w12) = w12 ^+ 6 by ring.
  by rewrite W w12_6 E9 [9%:R + _]addrC addrK.
Qed.

Definition kap : F2 := psi2 Relations.KAPPA.

(** σ of a window entry (b₁, b₂), in F_p12. *)
Definition sig (b1 b2 : F2) : F12 :=
  emb (kap + b1 ^+ 2) * w12 + emb (b1 * b2) * w12 ^+ 3 + emb (b2 ^+ 2) * w12 ^+ 5.

(** Over variables: [ring] would follow [emb] and [psi2] down to the constant's huge nat (a segfault). *)
Lemma sig_expand (k b1 b2 : F2) :
  (emb k + emb b1 * emb b1) * w12 + emb b1 * emb b2 * (w12 * w12 * w12) +
  emb b2 * emb b2 * (w12 * w12 * w12 * w12 * w12) =
  emb (k + b1 ^+ 2) * w12 + emb (b1 * b2) * w12 ^+ 3 + emb (b2 ^+ 2) * w12 ^+ 5.
Proof. rewrite !rmorphD ?rmorphM ?rmorphXn. ring. Qed.

Lemma sigma12 b : Relations.sigma R12 b = sig (psi2 b.1) (psi2 b.2).
Proof.
  rewrite /Relations.sigma /Relations.X5 /Relations.X3; cbv zeta. rewrite !phi12 /= -/kap /sig.
  exact: sig_expand.
Qed.

(** ** σ is odd *)
Lemma conj_emb a : conj (emb a) = emb a. Proof. exact: conj_C12. Qed.

Lemma conj_wodd n : conj (w12 ^+ n.*2.+1) = - w12 ^+ n.*2.+1.
Proof. by rewrite conjX conj_w exprNn -signr_odd /= odd_double /= expr1 mulN1r. Qed.

Lemma conj_w3 : conj (w12 ^+ 3) = - w12 ^+ 3. Proof. exact: (conj_wodd 1). Qed.
Lemma conj_w5 : conj (w12 ^+ 5) = - w12 ^+ 5. Proof. exact: (conj_wodd 2). Qed.

Lemma sig_conj b1 b2 : conj (sig b1 b2) = - sig b1 b2.
Proof.
  rewrite /sig !conjD !conjM !conj_emb conj_w.
  move: (emb (kap + b1 ^+ 2)) (emb (b1 * b2)) (emb (b2 ^+ 2)) => x y z. ring.
Qed.

Lemma fac_conj b1 b2 : conj (sig b1 b2 + emb b2) = - (sig b1 b2 - emb b2).
Proof. rewrite conjD sig_conj conj_emb. move: (sig b1 b2) (emb b2) => x y. ring. Qed.

Lemma fac_conj' b1 b2 : conj (sig b1 b2 - emb b2) = - (sig b1 b2 + emb b2).
Proof. rewrite conjB sig_conj conj_emb. move: (sig b1 b2) (emb b2) => x y. ring. Qed.

Lemma conj0 : conj 0 = 0. Proof. by apply/eqP; rewrite conj_eq0. Qed.

Lemma emb_neq0 a : a != 0 -> emb a != 0.
Proof. move=> Ha. by rewrite (fmorph_eq0 (emb : {rmorphism F2 -> F12})). Qed.

Lemma fac_neq0 b1 b2 : b2 != 0 -> (sig b1 b2 + emb b2 != 0) && (sig b1 b2 - emb b2 != 0).
Proof.
  move=> Hb. have He := emb_neq0 Hb.
  have K (s e : F12) : s + e = 0 -> s - e = 0 -> e = 0.
  { move=> H1 H2. apply/eqP. have : (s + e) - (s - e) = e * 2%:R by ring.
    rewrite H1 H2 subr0 => /esym /eqP. by rewrite mulf_eq0 (negbTE two12_neq0) orbF. }
  apply/andP; split; apply/eqP => H.
  - have H' := fac_conj b1 b2. rewrite H conj0 in H'. move/esym/eqP: H'. rewrite oppr_eq0 => /eqP H'.
    by move: He; rewrite (K _ _ H H') eqxx.
  - have H' := fac_conj' b1 b2. rewrite H conj0 in H'. move/esym/eqP: H'. rewrite oppr_eq0 => /eqP H'.
    by move: He; rewrite (K _ _ H' H) eqxx.
Qed.

(** ** g = (σ + b₂)/(σ − b₂) is in T2 *)
Definition gfac (b1 b2 : F2) : F12 := (sig b1 b2 + emb b2) / (sig b1 b2 - emb b2).

Theorem gfac_T2 b1 b2 : b2 != 0 -> T2 (gfac b1 b2).
Proof.
  move=> Hb. case/andP: (fac_neq0 b1 Hb) => Hp Hm.
  apply/eqP. rewrite /gfac conj_div fac_conj fac_conj' invrN mulrNN.
  by rewrite mulrA (divfK Hp) (mulfV Hm).
Qed.

Theorem easy_fac b1 b2 : b2 != 0 -> easy (sig b1 b2 + emb b2) = - (gfac b1 b2)^-1.
Proof. move=> Hb. by rewrite /easy /gfac fac_conj invf_div mulNr. Qed.

(** ** The T6 form *)
Definition b0 (b1 b2 : F2) : F2 := (kap + b1 ^+ 2) / b2.

Lemma b0_kappa b1 b2 : b2 != 0 -> b0 b1 b2 * b2 - b1 ^+ 2 = kap.
Proof. move=> Hb. by rewrite /b0 (divfK Hb) addrK. Qed.

Definition s6 (b1 b2 : F2) : F12 := emb (b0 b1 b2) * w12 + emb b1 * w12 ^+ 3 + emb b2 * w12 ^+ 5.

(** Over a variable k for kappa: a rewrite with kappa's [emb] would unify it with the other terms (a segfault). *)
Lemma sig_s_gen (k b1 b2 c : F2) : c * b2 = k + b1 ^+ 2 ->
  emb (k + b1 ^+ 2) * w12 + emb (b1 * b2) * w12 ^+ 3 + emb (b2 ^+ 2) * w12 ^+ 5 =
  emb b2 * (emb c * w12 + emb b1 * w12 ^+ 3 + emb b2 * w12 ^+ 5).
Proof.
  move=> H. rewrite -H Frobenius.emb_exp (Frobenius.emb_mul c) (Frobenius.emb_mul b1).
  move: (emb b2) (emb b1) (emb c) w12 => x y z w. ring.
Qed.

Lemma sig_s b1 b2 : b2 != 0 -> sig b1 b2 = emb b2 * s6 b1 b2.
Proof. move=> Hb. rewrite /sig /s6. apply: sig_s_gen. by rewrite /b0 (divfK Hb). Qed.

Theorem gfac_s b1 b2 : b2 != 0 -> gfac b1 b2 = (s6 b1 b2 + 1) / (s6 b1 b2 - 1).
Proof.
  move=> Hb. have He := emb_neq0 Hb. case/andP: (fac_neq0 b1 Hb) => _ Hm.
  have Hm' : emb b2 * (s6 b1 b2 - 1) != 0 by move: Hm; rewrite sig_s // mulrBr mulr1.
  have Hs : s6 b1 b2 - 1 != 0 by move: Hm'; rewrite mulf_eq0 negb_or => /andP [].
  have H1 : emb b2 * s6 b1 b2 - emb b2 != 0 by rewrite -[X in _ - X]mulr1 -mulrBr.
  rewrite /gfac (sig_s b1 Hb). apply: (div_eq H1 Hs).
  move: (emb b2) (s6 b1 b2) => x y. ring.
Qed.

(** ** A step's window factors *)
Section Windows.
Local Notation e2 b := (psi2 (b : fp2 * fp2).2).
Local Notation fac b := (sig (psi2 (b : fp2 * fp2).1) (e2 b)).

Definition pN (ws : list (fp2 * fp2)) : F12 := fold_left (fun a b => a * (fac b + emb (e2 b))) ws 1.
Definition pD (ws : list (fp2 * fp2)) : F12 := fold_left (fun a b => a * (fac b - emb (e2 b))) ws 1.

Lemma fold_mul (A : Type) (f : A -> F12) (ws : list A) (a : F12) :
  fold_left (fun a b => a * f b) ws a = a * fold_left (fun a b => a * f b) ws 1.
Proof.
  elim: ws a => [|b ws IH] a /=; first by rewrite mulr1.
  by rewrite IH [in RHS]IH mul1r mulrA.
Qed.

Lemma pN_cons b ws : pN (b :: ws) = (fac b + emb (e2 b)) * pN ws.
Proof. by rewrite /pN /= fold_mul mul1r. Qed.

Lemma pD_cons b ws : pD (b :: ws) = (fac b - emb (e2 b)) * pD ws.
Proof. by rewrite /pD /= fold_mul mul1r. Qed.

Theorem wfold12 (ws : list (fp2 * fp2)) (N D : F12) :
  fold_left (fun nd b => (rmul R12 (fst nd) (radd R12 (Relations.sigma R12 b) (Relations.phi R12 (snd b))),
                          rmul R12 (snd nd) (rsub R12 (Relations.sigma R12 b) (Relations.phi R12 (snd b))))) ws (N, D) =
  (N * pN ws, D * pD ws).
Proof.
  elim: ws N D => [|b ws IH] N D; first by rewrite /pN /pD /= !mulr1.
  rewrite fold_left_cons; cbv beta; cbn [fst snd].
  by rewrite IH sigma12 phi12 pN_cons pD_cons /= !mulrA.
Qed.

Theorem conj_pN ws : conj (pN ws) = (-1) ^+ size ws * pD ws.
Proof.
  elim: ws => [|b ws IH]; first by rewrite /pN /pD /= conj1 mulr1.
  rewrite pN_cons pD_cons conjM fac_conj IH /= exprS.
  move: (sig _ _ - _) ((-1) ^+ size ws) (pD ws) => x y z. ring.
Qed.

Theorem pN_neq0 ws : all (fun b : fp2 * fp2 => e2 b != 0) ws -> (pN ws != 0) && (pD ws != 0).
Proof.
  elim: ws => [|b ws IH] /=; first by rewrite /pN /pD /= oner_neq0.
  case/andP => Hb /IH /andP [H1 H2]. case/andP: (fac_neq0 (psi2 b.1) Hb) => Hp Hm.
  by rewrite pN_cons pD_cons !mulf_neq0.
Qed.

(** With the extra w after an odd count, D's factor is the conjugate of N's. *)
Definition wodd (ws : list (fp2 * fp2)) : F12 := if Nat.odd (length ws) then w12 else 1.
Definition wN ws : F12 := pN ws * wodd ws.
Definition wD ws : F12 := pD ws * wodd ws.

Lemma odd_size (ws : list (fp2 * fp2)) : Nat.odd (length ws) = odd (size ws).
Proof. elim: ws => [|b ws IH] //=. by rewrite Nat.odd_succ -Nat.negb_odd IH. Qed.

Theorem conj_wN ws : conj (wN ws) = wD ws.
Proof.
  rewrite /wN /wD /wodd conjM conj_pN odd_size.
  case Ho : (odd (size ws)).
  - rewrite conj_w -signr_odd Ho expr1. move: (pD ws) w12 => x y. ring.
  - rewrite conj1 -signr_odd Ho expr0. move: (pD ws) => x. ring.
Qed.

Theorem wN_neq0 ws : all (fun b : fp2 * fp2 => e2 b != 0) ws -> (wN ws != 0) && (wD ws != 0).
Proof.
  move=> /pN_neq0 /andP [H1 H2]. have Hw : wodd ws != 0 by rewrite /wodd; case: ifP => _; [exact: w12_neq0 | exact: oner_neq0].
  by rewrite /wN /wD !mulf_neq0.
Qed.
End Windows.

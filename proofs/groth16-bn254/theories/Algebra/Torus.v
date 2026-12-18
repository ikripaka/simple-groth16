(** * The torus T2 and the compression c = (a + w) / (a - w) (M6b)

    Copied from BLS12-381's [Algebra/Torus.v] (track B, B7, D-B-10); only the imports changed (BN254's tower has
    the same shape: F_p12 = F_p6[w]/(w^2 - v), and [Math/Frobenius.v] has [frob_w6]).  F_p12 = F_p6[w]/(w^2 - v) ([Math/Fields.v]).  The conjugation is
    pi^6 ([conj], = f^(p^6): [conj_exp]), so it is a ring morphism for free; it fixes F_p6 ([conj_C12]: #F_p6 =
    p^6) and sends w to -w ([conj_w], [Math/Frobenius.v]'s [frob_w6]), so it is the program's w |-> -w: on the
    flat form, conj(r(w)) = r(-w) ([conj_hm]).  It is an involution ([conj_conj]: #F_p12 = p^12), and its fixed
    points are F_p6 ([conj_fix]).  w is not in F_p6 ([w_notF6]), so a + w and a - w are not 0 for a in F_p6
    ([aw_neq0]).

    T2 = { f : conj(f) f = 1 } ([T2]), = { f : f^(p^6 + 1) = 1 } ([T2_exp]): a subgroup ([T2_1], [T2M], [T2V],
    [T2X]), on which the inverse is conj ([T2_inv]).  E(f) = conj(f) / f ([easy]) is in T2 for f <> 0
    ([easy_T2]).  For a in F_p6, c(a) = (a + w) / (a - w) ([cw]) is in T2 ([cw_T2]) and E(a + w) = c(a)^-1
    ([easy_aw]).  Every g in T2 other than 1 is c(a) for a = w (g + 1) / (g - 1) in F_p6 ([compress]): this is the
    T2 form a of a constant such as tau. *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype finfield bigop.
From mathcomp Require Import ssrint ring_tactic field_tactic.
From BN254 Require Import Arith.Constants Math.Fields Math.Flat Math.Curves Math.Frobenius.
From BN254 Require Import Math.Constants.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C12 := (qpolyC h12).
Local Notation hm := (horner_morph E_comm).
Local Notation Fr := (pFrobenius_aut pchar_F12).
Local Notation FrM := (pFrobenius_aut pchar_F12 : {rmorphism F12 -> F12}).

(** ** The conjugation pi^6 *)
Definition conj (f : F12) : F12 := iter 6 Fr f.

Lemma conj_exp f : conj f = f ^+ (pn ^ 6). Proof. exact: iter_Fr. Qed.

Lemma Fr_add a b : Fr (a + b) = Fr a + Fr b. Proof. exact: (rmorphD FrM). Qed.
Lemma Fr_opp a : Fr (- a) = - Fr a. Proof. exact: (rmorphN FrM). Qed.
Lemma Fr_one : Fr 1 = 1. Proof. exact: (rmorph1 FrM). Qed.

Lemma conjD a b : conj (a + b) = conj a + conj b.
Proof. rewrite /conj. move: 6%N => n. elim: n => [|n IH] //. by rewrite !iterS IH Fr_add. Qed.

Lemma conjM a b : conj (a * b) = conj a * conj b.
Proof. rewrite /conj. move: 6%N => n. elim: n => [|n IH] //. by rewrite !iterS IH Fr_mul. Qed.

Lemma conjN a : conj (- a) = - conj a.
Proof. rewrite /conj. move: 6%N => n. elim: n => [|n IH] //. by rewrite !iterS IH Fr_opp. Qed.

Lemma conj1 : conj 1 = 1.
Proof. rewrite /conj. move: 6%N => n. elim: n => [|n IH] //. by rewrite !iterS IH Fr_one. Qed.

Lemma conjB a b : conj (a - b) = conj a - conj b. Proof. by rewrite conjD conjN. Qed.

Lemma conjX a n : conj (a ^+ n) = conj a ^+ n. Proof. by rewrite !conj_exp -!exprM mulnC. Qed.

Lemma conjV a : conj a^-1 = (conj a)^-1. Proof. by rewrite !conj_exp exprVn. Qed.

Lemma conj_div a b : conj (a / b) = conj a / conj b. Proof. by rewrite conjM conjV. Qed.

Lemma conj_conj f : conj (conj f) = f.
Proof.
  rewrite !conj_exp -exprM -expnD.
  have -> : (pn ^ (6 + 6))%N = #|F12| by rewrite card_F12_pn.
  exact: expf_card.
Qed.

Lemma conj_inj : injective conj. Proof. exact: (can_inj conj_conj). Qed.

Lemma conj_eq0 f : (conj f == 0) = (f == 0).
Proof. by rewrite conj_exp expf_eq0 expn_gt0 (ltn_trans _ pn_gt2). Qed.

Lemma card_F6_pn : #|F6| = (pn ^ 6)%N.
Proof. by rewrite card_F6 card_F2 -expnM. Qed.

Lemma conj_C12 c : conj (C12 c) = C12 c.
Proof.
  rewrite conj_exp -card_F6_pn.
  have H : C12 (c ^+ #|F6|) = C12 c ^+ #|F6| by exact: rmorphXn.
  by rewrite -H expf_card.
Qed.

Lemma conj_w : conj w12 = - w12. Proof. exact: frob_w6. Qed.

(** The program's conjugation of a flat polynomial: w |-> -w. *)
Theorem conj_hm r : conj (hm r) = (map_poly E r).[- w12].
Proof. by rewrite /conj iter_Fr_hm frob_w6. Qed.

Lemma conj_tower a b : conj (C12 a + C12 b * w12) = C12 a - C12 b * w12.
Proof. by rewrite conjD conjM !conj_C12 conj_w mulrN. Qed.

Lemma two12_neq0 : (2%:R : F12) != 0.
Proof. by rewrite -(rmorph_nat E) fmorph_eq0 two_neq0. Qed.

(** y = -y forces y = 0 (the characteristic is not 2). *)
Lemma opp_fix0 (y : F12) : - y = y -> y = 0.
Proof.
  move=> H. have H2 : y * 2%:R = 0 by rewrite mulr_natr mulr2n -{1}H addNr.
  by move: H2 => /eqP; rewrite mulf_eq0 (negbTE two12_neq0) orbF => /eqP.
Qed.

Lemma tower_split (x : F12) : x = C12 (x : {poly F6})`_0 + C12 (x : {poly F6})`_1 * w12.
Proof. by rewrite {1}(expand12 x) big_ord_recr big_ord1 /= expr0 mulr1 expr1. Qed.

Theorem conj_fix x : conj x = x -> exists c, x = C12 c.
Proof.
  move=> Hx. pose x0 := (x : {poly F6})`_0. pose x1 := (x : {poly F6})`_1.
  have Ex : x = C12 x0 + C12 x1 * w12 := tower_split x.
  exists x0.
  have H0 : C12 x1 * w12 = 0.
  { apply: opp_fix0. have H := Hx. rewrite [in RHS]Ex [in conj _]Ex conj_tower in H. exact: (addrI _ H). }
  by rewrite Ex H0 addr0.
Qed.

Lemma w_notF6 c : w12 != C12 c.
Proof.
  apply/eqP => H. have := conj_w. rewrite H conj_C12 -H => /esym /opp_fix0 H0.
  by move: w12_neq0; rewrite H0 eqxx.
Qed.

Lemma aw_neq0 a : (C12 a + w12 != 0 :> F12) && (C12 a - w12 != 0 :> F12).
Proof.
  apply/andP; split; apply/eqP => H.
  - have : w12 = C12 (- a) by rewrite rmorphN; apply/eqP; rewrite -addr_eq0 addrC H.
    by apply/eqP/w_notF6.
  - have : w12 = C12 a by apply/eqP; rewrite eq_sym -subr_eq0 H.
    by apply/eqP/w_notF6.
Qed.

(** ** T2 *)
Definition T2 (f : F12) : bool := conj f * f == 1.

Lemma T2_exp f : T2 f = (f ^+ (pn ^ 6).+1 == 1).
Proof. by rewrite /T2 conj_exp exprSr. Qed.

Lemma T2_neq0 f : T2 f -> f != 0.
Proof. move=> /eqP H. apply/eqP => H0. move: H. rewrite H0 mulr0 => /eqP. by rewrite eq_sym oner_eq0. Qed.

Lemma T2_inv f : T2 f -> f^-1 = conj f.
Proof.
  move=> HT. have Hf := T2_neq0 HT. move/eqP: HT => H.
  by rewrite -[LHS]mul1r -H -mulrA (mulfV Hf) mulr1.
Qed.

Lemma T2_1 : T2 1. Proof. by rewrite /T2 conj1 mulr1. Qed.

Lemma mul_one4 (R : comNzRingType) (a b c d : R) : a * c = 1 -> b * d = 1 -> a * b * (c * d) = 1.
Proof. move=> H1 H2. by rewrite mulrACA H1 H2 mulr1. Qed.

Lemma T2M f g : T2 f -> T2 g -> T2 (f * g).
Proof.
  move=> /eqP Hf /eqP Hg. apply/eqP. rewrite conjM. exact: mul_one4 Hf Hg.
Qed.

Lemma T2X f n : T2 f -> T2 (f ^+ n).
Proof. move=> /eqP H. apply/eqP. by rewrite conjX -exprMn H expr1n. Qed.

Lemma T2V f : T2 f -> T2 f^-1.
Proof. move=> /eqP H. apply/eqP. by rewrite conjV -invfM H invr1. Qed.

(** ** E(f) = conj(f) / f *)
Definition easy (f : F12) : F12 := conj f / f.

Lemma easy_mul f : f != 0 -> easy f * f = conj f.
Proof. move=> Hf. by rewrite /easy (mulfVK Hf). Qed.

Theorem easy_T2 f : f != 0 -> T2 (easy f).
Proof.
  move=> Hf. have Hc : conj f != 0 by rewrite conj_eq0.
  apply/eqP. rewrite /easy conj_div conj_conj.
  by rewrite mulrA (divfK Hc) (mulfV Hf).
Qed.

(** ** c(a) = (a + w) / (a - w) *)
Definition cw (a : F6) : F12 := (C12 a + w12) / (C12 a - w12).

Theorem cw_T2 a : T2 (cw a).
Proof.
  case/andP: (aw_neq0 a) => Hp Hm.
  apply/eqP. rewrite /cw conj_div conjD conjB conj_C12 conj_w opprK.
  by rewrite mulrA (divfK Hp) (mulfV Hm).
Qed.

Theorem easy_aw a : easy (C12 a + w12) = (cw a)^-1.
Proof.
  by rewrite /easy /cw conjD conj_C12 conj_w invf_div.
Qed.

(** Two identities over any field, so that [field] never sees F_p12's constants.  [field] discharges a side
    condition only in its own normal form: g + (-1) for g - 1 ([H1']). *)
Lemma div_eq (K : fieldType) (a b c d : K) : b != 0 -> d != 0 -> a * d = c * b -> a / b = c / d.
Proof.
  move=> Hb Hd H. apply: (mulIf Hb). rewrite (divfK Hb). apply: (mulIf Hd).
  by rewrite mulrAC (divfK Hd).
Qed.

Lemma compress_id1 (K : fieldType) (w g : K) :
  g != 0 -> g - 1 != 0 -> g^-1 - 1 != 0 -> - w * (g^-1 + 1) / (g^-1 - 1) = w * (g + 1) / (g - 1).
Proof. move=> H0 H1 H2. apply: div_eq => //. field. Qed.

Lemma compress_id2 (K : fieldType) (w g : K) :
  g - 1 != 0 -> g * (w * (g + 1) / (g - 1) - w) = w * (g + 1) / (g - 1) + w.
Proof. move=> H1. have H1' : g + intmul 1 (Negz 0) != 0 := H1. field. Qed.

Lemma subr1_neq0 (K : fieldType) (g : K) : g != 1 -> g - 1 != 0.
Proof. by rewrite subr_eq0. Qed.

Lemma invr1_neq0 (K : fieldType) (g : K) : g != 1 -> g^-1 - 1 != 0.
Proof. move=> H. rewrite subr_eq0. apply/eqP => Hi. move: H. by rewrite -[g]invrK Hi invr1 eqxx. Qed.

(** Every g <> 1 in T2 is c(a), with a = w (g + 1) / (g - 1) in F_p6. *)
Theorem compress g : T2 g -> g != 1 -> exists a, g = cw a.
Proof.
  move=> HT Hg1. have Hg0 := T2_neq0 HT.
  have Hgm := subr1_neq0 Hg1. have Hi := invr1_neq0 Hg1.
  pose y := w12 * (g + 1) / (g - 1).
  have Hy : conj y = y.
  { rewrite /y !conj_div conjM conjD conjB conj1 conj_w -(T2_inv HT).
    exact: compress_id1. }
  case: (conj_fix Hy) => a Ha. exists a.
  case/andP: (aw_neq0 a) => _ Hm. rewrite /cw -Ha. rewrite -Ha in Hm.
  apply: (mulIf Hm). rewrite (divfK Hm). exact: compress_id2.
Qed.

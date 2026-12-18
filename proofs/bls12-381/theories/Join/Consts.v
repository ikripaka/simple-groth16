(** * main's constants are the key's (J2)

    New (BN254 has no join yet).  Track A states what main reads from its own text, on Z: the windows' entries at
    X's digits ([Values.win_of], [WinLoop.wents] over the tables [WinLoop.wtq1] .. [wtq67]), τ's ([SetupEnd.tau_vals],
    the depth-7 table [SetupEnd.CT]) and δ's lines ([Values.LINES]).  Track B's [Sound.links] wants them as the
    key's constants [c : kconst] read in F_p6 ([Keys.Constants.plan_of], [top_of], [k_lines]).

    [prog_consts c] is a check on Z that compares the two, entry by entry (256 per window, 128 for τ), with no
    reference to X: [plan_chk], [top_chk] and [LINES = k_lines c].  [prog_links] turns it into [l_win] and
    [l_tau] for every X ≥ 0: an entry's flat coefficients [ent_a e] (in the basis 1, v, .., v^5 of F_p6, as
    [LinkMiller.a6] reads them) equal [z6 t] mod p for the key's entry t ([a6_z6]: a6 (z6 t) = psi6 t, from
    v^3 = ξ = 1 + u), and a table's case tree reads only its digit's bits ([tleaf6_mod], [bleaf_mod]).
    The check itself runs on the fixture's key in [Join/Fixture.v] (out of [prove]). *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly zmodp ring_tactic.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Spec.ZInst Spec.ZMorph.
From BLS12381 Require Import Algebra.Param Algebra.LinkMiller Keys.Windows Keys.Constants.
From BLS12381 Require Main.Windows Main.WinVal Main.WinLoop Main.Values Main.SetupEnd.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation C2 := (qpolyC h2).
Local Notation C6 := (qpolyC h6).

(** ** An entry of F_p6 in the flat basis *)

(** (x0 + y0 u) + (x1 + y1 u) v + (x2 + y2 u) v^2 with u = v^3 − 1: coefficients of 1, v, .., v^5. *)
Definition z6 (t : fp6) : list Z :=
  [:: (f6c0 t).1 - (f6c0 t).2; (f6c1 t).1 - (f6c1 t).2; (f6c2 t).1 - (f6c2 t).2;
      (f6c0 t).2; (f6c1 t).2; (f6c2 t).2]%Z.

Lemma psi2_split x y : psi2 (x, y) = C2 (phi x) + C2 (phi y) * u2.
Proof.
  have E1 : psi2 (x, y) = psi2 (u2add (x, 0%Z) (0%Z, y)).
  { apply: psi2_ext; rewrite /u2add /=; by rewrite ?Z.add_0_r ?Z.add_0_l. }
  have E2 : psi2 (0%Z, y) = psi2 (f2mul (y, 0%Z) (0%Z, 1%Z)).
  { apply: psi2_ext; rewrite /f2mul /= phi_mod; congr phi; lia. }
  have Eu : psi2 (0%Z, 1%Z) = u2.
  { by rewrite /psi2 /u2 /= phi0 phi1 polyC0 polyC1 add0r mul1r. }
  by rewrite E1 psi2_u2add psi2_C E2 psi2_mul psi2_C Eu.
Qed.

Lemma C6u2 : C6 u2 = v6 ^+ 3 - 1.
Proof. by rewrite v6_3 xi2_E rmorphD rmorph1 addrAC subrr add0r. Qed.

Lemma flat_id (R : comNzRingType) (a0 b0 a1 b1 a2 b2 v : R) :
  (((((0 * v + b2) * v + b1) * v + b0) * v + (a2 - b2)) * v + (a1 - b1)) * v + (a0 - b0) =
  a0 + b0 * (v ^+ 3 - 1) + (a1 + b1 * (v ^+ 3 - 1)) * v + (a2 + b2 * (v ^+ 3 - 1)) * v ^+ 2.
Proof. ring. Qed.

Lemma a6_z6 t : a6 (z6 t) = psi6 t.
Proof.
  case: t => [[[x0 y0] [x1 y1]] [x2 y2]].
  rewrite /a6 /pphi map_Poly_id0 ?rmorph0 //.
  rewrite horner_Poly /psi6 /ser6 /ser3 /z6 /f6c0 /f6c1 /f6c2 /= !psi2_split.
  rewrite !phiB !qpolyCD !qpolyCN !qpolyCM C6u2.
  exact: flat_id.
Qed.

Definition modl (l : list Z) : list Z := List.map (fun x => (x mod p)%Z) l.

Lemma a6_modl l : a6 (modl l) = a6 l.
Proof.
  rewrite /a6 /pphi /modl. congr (horner _ _). congr (map_poly _ _). congr Poly.
  by elim: l => //= x l ->; rewrite phi_mod.
Qed.

Fixpoint zl_eqb (a b : list Z) : bool :=
  match a, b with
  | [::], [::] => true
  | x :: a', y :: b' => Z.eqb x y && zl_eqb a' b'
  | _, _ => false
  end.

Lemma zl_eqb_eq a b : zl_eqb a b -> a = b.
Proof.
  elim: a b => [|x a IH] [|y b] //= /andP [/Z.eqb_eq -> /IH ->]. by [].
Qed.

(** An entry (c1, c2) of main's tables against an entry t of the key's, both read mod p. *)
Definition ent_chk (c : Z * Z) (t : fp6) : bool :=
  zl_eqb (modl (Main.WinVal.ent_a (Main.Windows.ent c.1 c.2))) (modl (z6 t)).

Lemma ent_chk_a6 c t : ent_chk c t -> a6 (Main.WinVal.ent_a (Main.Windows.ent c.1 c.2)) = psi6 t.
Proof. move=> /zl_eqb_eq H. by rewrite -a6_modl H a6_modl a6_z6. Qed.

(** ** A case tree reads only its digit's bits *)

Lemma odd_div_bit x i : (0 <= i)%Z -> Z.odd (x / 2 ^ i) = Z.testbit x i.
Proof. move=> Hi. by rewrite -Z.shiftr_div_pow2 // -Z.bit0_odd Z.shiftr_spec // Z.add_0_l. Qed.

Lemma odd_div_mod x k i : (i < k)%N -> (0 <= x)%Z ->
  Z.odd ((x mod 2 ^ Z.of_nat k) / 2 ^ Z.of_nat i) = Z.odd (x / 2 ^ Z.of_nat i).
Proof.
  move=> /ltP Hik Hx. rewrite !odd_div_bit; try lia. apply: Z.mod_pow2_bits_low. lia.
Qed.

Lemma tleaf6_mod k t x : (0 <= x)%Z ->
  Main.Windows.tleaf6 k t (x mod 2 ^ Z.of_nat k) = Main.Windows.tleaf6 k t x.
Proof.
  move=> Hx. pose P (y : Z) := forall i, (i < k)%N -> Z.odd (y / 2 ^ Z.of_nat i) = Z.odd (x / 2 ^ Z.of_nat i).
  have HP : P (x mod 2 ^ Z.of_nat k)%Z by move=> i Hi; exact: odd_div_mod.
  move: (x mod 2 ^ Z.of_nat k)%Z HP. rewrite /P {P}.
  elim: k t => [|k IH] t y Hy; first by [].
  case: t => //= a b. rewrite (Hy k (ltnSn k)).
  have Hy' : forall i, (i < k)%N -> Z.odd (y / 2 ^ Z.of_nat i) = Z.odd (x / 2 ^ Z.of_nat i).
  { move=> i Hi. apply: Hy. exact: ltnW. }
  by case: (Z.odd _); rewrite IH.
Qed.

Lemma bleaf_mod k t x : (0 <= x)%Z ->
  Main.SetupEnd.bleaf k t (x mod 2 ^ Z.of_nat k) = Main.SetupEnd.bleaf k t x.
Proof.
  move=> Hx. pose P (y : Z) := forall i, (i < k)%N -> Z.odd (y / 2 ^ Z.of_nat i) = Z.odd (x / 2 ^ Z.of_nat i).
  have HP : P (x mod 2 ^ Z.of_nat k)%Z by move=> i Hi; exact: odd_div_mod.
  move: (x mod 2 ^ Z.of_nat k)%Z HP. rewrite /P {P}.
  elim: k t => [|k IH] t y Hy; first by [].
  case: t => //= a b. rewrite (Hy k (ltnSn k)).
  have Hy' : forall i, (i < k)%N -> Z.odd (y / 2 ^ Z.of_nat i) = Z.odd (x / 2 ^ Z.of_nat i).
  { move=> i Hi. apply: Hy. exact: ltnW. }
  by rewrite IH.
Qed.

(** ** The windows *)

(** The own steps' tables (each with its byte path), [] at the shared steps. *)
Definition own_tq (n : nat) : list (term * list bool) :=
  match n with
  | 1 => Main.WinLoop.wtq1 | 8 => Main.WinLoop.wtq8 | 18 => Main.WinLoop.wtq18
  | 63 => Main.WinLoop.wtq63 | 65 => Main.WinLoop.wtq65 | 67 => Main.WinLoop.wtq67 | _ => [::]
  end%nat.

Lemma win_of_own X n : Main.Values.win_of X n = List.map Main.WinVal.ent_a (Main.WinLoop.wents (own_tq n) X).
Proof. rewrite /Main.Values.win_of. do 68 (case: n => [|n]; first by []). by case: n. Qed.

(** One window: width 8 at the byte of its path, 256 entries, each main's at that digit. *)
Definition win_chk (tq : term * list bool) (zw : zwin) : bool :=
  [&& zwd zw == 8%N, Z.eqb (Z.of_nat (zlo zw)) (8 * low tq.2)%Z, size (ztab zw) == 256%N &
      all (fun d => ent_chk (Main.Windows.tleaf6 8 tq.1 (Z.of_nat d)) (nth f6zero (ztab zw) d)) (iota 0 256)].

Fixpoint wins_chk (tq : list (term * list bool)) (zws : list zwin) : bool :=
  match tq, zws with
  | [::], [::] => true
  | t :: tq', zw :: zws' => win_chk t zw && wins_chk tq' zws'
  | _, _ => false
  end.

Fixpoint plan_chk_from (n : nat) (pl : list (list zwin)) : bool :=
  match pl with
  | [::] => n == 68%N
  | zws :: pl' => wins_chk (own_tq n) zws && plan_chk_from n.+1 pl'
  end.

Definition plan_chk (c : kconst) : bool := plan_chk_from 0 (k_plan c).

(** τ's table: width 7 at bit 248, 128 entries. *)
Definition top_chk (c : kconst) : bool :=
  let zw := k_top c in
  [&& zwd zw == 7%N, zlo zw == 248%N, size (ztab zw) == 128%N &
      all (fun d => ent_chk (Main.SetupEnd.bleaf 7 Main.SetupEnd.CT (Z.of_nat d)) (nth f6zero (ztab zw) d))
          (iota 0 128)].

Record prog_consts (c : kconst) : Prop := ProgConsts {
  pc_lines : Main.Values.LINES = k_lines c;
  pc_plan : plan_chk c;
  pc_top : top_chk c }.

Lemma low_nonneg q : (0 <= low q)%Z.
Proof. elim: q => [|b q IH] /=; first lia. have := Z.pow_nonneg 2 (Z.of_nat (size q)). case: b; lia. Qed.

Lemma win_chk_ok t zw X : win_chk t zw -> (0 <= X)%Z ->
  a6 (Main.WinVal.ent_a (Main.Windows.ent (Main.Windows.tleaf6 8 t.1 (Main.Windows.wdig X t.2)).1
                                          (Main.Windows.tleaf6 8 t.1 (Main.Windows.wdig X t.2)).2)) =
  ent (imw zw) (dig X (imw zw)).
Proof.
  case/and4P => /eqP Hw /Z.eqb_eq Hl /eqP Hs /allP Ha HX.
  have Hlow := @low_nonneg t.2.
  set d := dig X (imw zw).
  have Hd : d = Main.Windows.wdig X t.2 mod 2 ^ Z.of_nat 8.
  { rewrite /d /dig /pos /imw /zdig /pw /= Hw Hl /Main.Windows.wdig.
    have -> : (Simplicity.Value.modulus 3 = 2 ^ 8)%Z by reflexivity.
    by rewrite -Z.pow_mul_r; [|lia|lia]. }
  have Hd0 : (0 <= d < 256)%Z by rewrite Hd; apply: Z.mod_pos_bound.
  have Hwd : (0 <= Main.Windows.wdig X t.2)%Z.
  { rewrite /Main.Windows.wdig. apply: Z.div_pos => //. apply: Z.pow_pos_nonneg => //. }
  have Hlt : (Z.to_nat d < size (ztab zw))%N by rewrite Hs; apply/ltP; lia.
  rewrite -(@tleaf6_mod 8 t.1 _ Hwd) -Hd (ent_imw Hlt).
  have Hin : (Z.to_nat d \in iota 0 256) by rewrite mem_iota add0n leq0n /=; apply/ltP; lia.
  have Hdd : Z.of_nat (Z.to_nat d) = d by lia.
  have := Ha _ Hin. rewrite Hdd. by move=> /ent_chk_a6 ->.
Qed.

Lemma wins_chk_ok tq zws X : wins_chk tq zws -> (0 <= X)%Z ->
  map a6 (List.map Main.WinVal.ent_a (Main.WinLoop.wents tq X)) = map (fun w => ent w (dig X w)) (map imw zws).
Proof.
  rewrite /Main.WinLoop.wents. elim: tq zws => [|t tq IH] [|zw zws] H HX; cbn [wins_chk] in H.
  - by [].
  - by [].
  - by [].
  case/andP: H => Ht Hs. cbn [List.map seq.map].
  by rewrite (win_chk_ok Ht HX) (IH _ Hs HX).
Qed.

Lemma plan_chk_size n pl : plan_chk_from n pl -> (n + size pl = 68)%N.
Proof.
  elim: pl n => [|zws pl IH] n H; cbn [plan_chk_from] in H; first by rewrite addn0; apply/eqP.
  case/andP: H => _ /IH. by rewrite /= addnS.
Qed.

Lemma plan_chk_from_ok n pl X : plan_chk_from n pl -> (0 <= X)%Z ->
  map (map a6) (List.map (fun m => List.map Main.WinVal.ent_a (Main.WinLoop.wents (own_tq m) X)) (List.seq n (size pl))) =
  map (map (fun w => ent w (dig X w))) (map (map imw) pl).
Proof.
  elim: pl n => [|zws pl IH] n H HX; first by [].
  cbn [plan_chk_from] in H. case/andP: H => Hw Hp. cbn [size List.seq List.map seq.map].
  by rewrite (wins_chk_ok Hw HX) (IH _ Hp HX).
Qed.

Lemma tau_vals_ent X :
  Main.SetupEnd.tau_vals X = Main.WinVal.ent_a (Main.Windows.ent (Main.SetupEnd.tau_ent X).1 (Main.SetupEnd.tau_ent X).2).
Proof. reflexivity. Qed.

(** What [Sound.links] needs of the windows and τ, for every X ≥ 0. *)
Theorem prog_links c X : prog_consts c -> (0 <= X)%Z ->
  map (map a6) (List.map (Main.Values.win_of X) (List.seq 0 68)) = map (map (fun w => ent w (dig X w))) (plan_of c) /\
  a6 (Main.SetupEnd.tau_vals X) = ent (top_of c) (dig X (top_of c)).
Proof.
  move=> [_ Hp Ht] HX. split.
  - have Hs := plan_chk_size Hp. rewrite add0n in Hs.
    rewrite (List.map_ext _ _ (fun n => win_of_own X n)) -Hs. exact: plan_chk_from_ok Hp HX.
  - move: Ht. rewrite /top_chk. case/and4P => /eqP Hw /eqP Hl /eqP Hs /allP Ha.
    set d := dig X (top_of c).
    have Hd : d = (X / 2 ^ 248) mod 2 ^ Z.of_nat 7.
    { by rewrite /d /dig /pos /top_of /imw /zdig /pw /= Hw Hl. }
    have Hd0 : (0 <= d < 128)%Z by rewrite Hd; apply: Z.mod_pos_bound.
    have Hx : (0 <= X / 2 ^ 248)%Z by apply: Z.div_pos.
    have Hlt : (Z.to_nat d < size (ztab (k_top c)))%N by rewrite Hs; apply/ltP; lia.
    rewrite tau_vals_ent /Main.SetupEnd.tau_ent -(@bleaf_mod 7 Main.SetupEnd.CT _ Hx) -Hd /top_of (ent_imw Hlt).
    have Hin : (Z.to_nat d \in iota 0 128) by rewrite mem_iota add0n leq0n /=; apply/ltP; lia.
    have Hdd : Z.of_nat (Z.to_nat d) = d by lia.
    have := Ha _ Hin. rewrite Hdd. by move=> /ent_chk_a6 ->.
Qed.

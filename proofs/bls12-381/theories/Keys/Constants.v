(** * The key's constants, checked (B9)

    New.  main has, for a key with one public input: delta's lines, the window tables (entries a of a - w), and the
    end's table (entries a of a + w).  [kconst] is that data plus b1, the compressed constant of IC_1 (b1 - w is
    main's [gt_constants] value up to F_p6).  The checks run on the Z tower:

    - [chk_lines]: delta's lines replay from delta ([Keys/Lines.v]), and delta is on E';
    - [chk_layout]: the windows cover the bits 0 .. 254 of x once;
    - [chk_tabs]: in each table (a' - w) = (a - w)(a_0 - w) up to F_p6 for neighbours a, a' (two products in F_p6),
      and (a_0 - w)^(2^k) = (b1 - w)^(2^lo) up to F_p6, k the doublings after the window's step;
    - [chk_b1]: ((b1 - w) / f_{IC_1, gamma})^h = 1;
    - [chk_top]: the same for the end's table, and its first entry against f_{alpha, beta} f_{IC_0, gamma}.

    h kills F_p6, so only the last two need an exponentiation by h ([prop_h], [cross_h]).  If they accept, the
    tables give the constants' equation of [Core.core_sound] for every input x ([keys_sound]), given bilinearity of
    e(., gamma) on IC_0 + [x] IC_1 ([bilin_at]: an instance of the labelled axiom 3, a hypothesis here). *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path ssralg poly qpoly qfpoly zmodp fintype.
From mathcomp Require Import ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.Instance Spec.ZInst Spec.Morph Spec.ZMorph.
From BLS12381 Require Import Algebra.Torus Algebra.Core Keys.Lines Keys.Windows.
From BLS12381 Require Math.BLS12381 Algebra.Residue Algebra.Steps.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation C12 := (qpolyC h12).
Local Notation nz := Residue.NZI.nz.
Local Notation h := (nz Math.BLS12381.H).

(** ** The data *)
Record zwin := ZWin { zlo : nat; zwd : nat; ztab : list fp6 }.
Record kconst := KConst { k_lines : list (fp2 * fp2); k_b1 : fp6; k_plan : list (list zwin); k_top : zwin }.

(** As [Keys/Windows.v] reads it, on MathComp's F_p6. *)
Definition imw (w : zwin) : win := Win (zlo w) (zwd w) (map psi6 (ztab w)).
Definition plan_of (c : kconst) : seq (seq win) := map (map imw) (k_plan c).
Definition top_of (c : kconst) : win := imw (k_top c).

(** ** The checks, on Z *)
Definition vZ : fp6 := f6v f6one.
Definition amZ (a : fp6) : fp12 := (a, f6neg f6one).
Definition apZ (a : fp6) : fp12 := (a, f6one).

Fixpoint sqsZ (k : nat) (y : fp12) : fp12 := if k is S k' then sqsZ k' (f12mul y y) else y.
(** y, y^2, y^4, .. (n of them) *)
Fixpoint sqtab (n : nat) (y : fp12) : list fp12 := if n is S n' then y :: sqtab n' (f12mul y y) else nil.

Definition crossZ (x y : fp12) : bool := f6eqb (f6mul (fst x) (snd y)) (f6mul (snd x) (fst y)).

(** a' (a + a0) = a a0 + v *)
Definition stepZ (a0 a a' : fp6) : bool := f6eqb (f6mul a' (f6add a a0)) (f6add (f6mul a a0) vZ).
(** a' (a c1 + c0) = a c0 + v c1 *)
Definition tstepZ (c : fp12) (a a' : fp6) : bool :=
  f6eqb (f6mul a' (f6add (f6mul a (snd c)) (fst c))) (f6add (f6mul a (fst c)) (f6mul vZ (snd c))).

Fixpoint neighbours (P : fp6 -> fp6 -> bool) (a : fp6) (t : list fp6) : bool :=
  if t is a' :: t' then P a a' && neighbours P a' t' else true.

Definition win_chk (bsq : list fp12) (k : nat) (w : zwin) : bool :=
  if ztab w is a0 :: t then
    [&& size (ztab w) == (2 ^ zwd w)%N, zlo w < size bsq, neighbours (stepZ a0) a0 t
      & crossZ (sqsZ k (amZ a0)) (nth f12zero bsq (zlo w))]%N
  else false.

Fixpoint plan_chk (bsq : list fp12) (ks : list Base.Params.kind) (plan : list (list zwin)) : bool :=
  match ks, plan with
  | nil, nil => true
  | _ :: ks', ws :: plan' => forallb (win_chk bsq (dbls ks')) ws && plan_chk bsq ks' plan'
  | _, _ => false
  end.

Definition NSQ : nat := 249.
Definition bsq_of (c : kconst) : list fp12 := sqtab NSQ (amZ (k_b1 c)).
Definition chk_tabs (c : kconst) : bool := plan_chk (bsq_of c) STEPS (k_plan c).

Definition zpos (w : zwin) : nat * nat := (zlo w, zwd w).
Definition all_wins (c : kconst) : list zwin := k_top c :: flatten (k_plan c).
Definition chk_layout (c : kconst) : bool :=
  let qs := map zpos (all_wins c) in covers 255 qs (sort (fun a b => a.1 <= b.1)%N qs).

Definition chk_lines (vk : vkey) (c : kconst) : bool :=
  on_E' tower_Z (g2_of tower_Z (vk_delta vk)) && lines_ok (vk_delta vk) (k_lines c).

(** The spec's Miller value of integer points, on a tower. *)
Definition fm (t : tower) (P : g1Z) (Q : g2Z) : K12 t := miller (o12 t) (lift1 t (g1_of t P)) (untwist t (g2_of t Q)).

(** (x / y)^h = 1 *)
Definition hone (x y : fp12) : bool := f12eqb (gpow o12Z (f12mul x (f12inv y)) H_POS) f12one.

Definition redZ (a : Z) : bool := (0 <=? a)%Z && (a <? p)%Z.
Definition red2 (a : fp2) : bool := redZ (fst a) && redZ (snd a).
Definition red6 (a : fp6) : bool := [&& red2 (f6c0 a), red2 (f6c1 a) & red2 (f6c2 a)].

Definition chk_b1 (vk : vkey) (c : kconst) : bool :=
  if vk_ic vk is [:: _; ic1] then hone (amZ (k_b1 c)) (fm tower_Z ic1 (vk_gamma vk)) else false.

Definition offZ (c : kconst) : Z := zsum (fun w => pw (zlo w)) (all_wins c).

Definition chk_top (vk : vkey) (c : kconst) : bool :=
  let w := k_top c in
  match vk_ic vk, ztab w with
  | [:: ic0; _], a0 :: t =>
      let B := nth f12zero (bsq_of c) (zlo w) in
      [&& size (ztab w) == (2 ^ zwd w)%N, (zlo w < NSQ)%N, neighbours (tstepZ B) a0 t
        & hone (f12mul (apZ a0) (gpow o12Z (amZ (k_b1 c)) (Z.to_pos (offZ c))))
               (f12mul (f12mul (fm tower_Z (vk_alpha vk) (vk_beta vk)) (fm tower_Z ic0 (vk_gamma vk))) B)]
  | _, _ => false
  end.

(** The quick part and the two exponentiations. *)
Definition chk_quick (vk : vkey) (c : kconst) : bool :=
  [&& red6 (k_b1 c), chk_lines vk c, chk_layout c & chk_tabs c].
Definition keys_ok (vk : vkey) (c : kconst) : bool := [&& chk_quick vk c, chk_b1 vk c & chk_top vk c].

(** ** Up to F_p6, under h *)
Lemma prop_h (x y : F12) (s : F6) : x = C12 s * y -> x != 0 -> x ^+ h = y ^+ h.
Proof.
  move=> E Hx. have Hs : C12 s != 0 by apply: contraNneq Hx => H; rewrite E H mul0r.
  by rewrite E exprMn (fixed_h (conj_C12 s) Hs) mul1r.
Qed.

(** On any field extension, so that nothing looks inside F_p12. *)
Lemma cross_id (K : fieldType) (R : comNzRingType) (f : {rmorphism K -> R}) (w : R) (x0 x1 y0 y1 : K) :
  x0 * y1 = x1 * y0 -> (y0 != 0) || (y1 != 0) -> exists s, f x0 + f x1 * w = f s * (f y0 + f y1 * w).
Proof.
  move=> E HY. have [Z1|N1] := eqVneq y1 0.
  - have N0 : y0 != 0 by move: HY; rewrite Z1 eqxx orbF.
    have X1 : x1 = 0 by apply: (mulIf N0); rewrite -E Z1 mulr0 mul0r.
    exists (x0 / y0). by rewrite X1 Z1 !rmorph0 !mul0r !addr0 -rmorphM (divfK N0).
  - exists (x1 / y1). have E0 : x0 = x1 / y1 * y0 by apply: (mulIf N1); rewrite E mulrAC (divfK N1).
    by rewrite mulrDr mulrA -!rmorphM -E0 (divfK N1).
Qed.

Lemma cross_h (x0 x1 y0 y1 : F6) : x0 * y1 = x1 * y0 ->
  C12 x0 + C12 x1 * w12 != 0 -> C12 y0 + C12 y1 * w12 != 0 ->
  (C12 x0 + C12 x1 * w12) ^+ h = (C12 y0 + C12 y1 * w12) ^+ h.
Proof.
  move=> E HX HY. have HY' : (y0 != 0) || (y1 != 0).
  { rewrite -negb_and. apply: contraNN HY => /andP [/eqP -> /eqP ->]. by rewrite !rmorph0 mul0r addr0. }
  have [s Es] := cross_id C12 w12 E HY'. exact: prop_h Es HX.
Qed.

Lemma step_idR (R : comNzRingType) (a b a' w v : R) : w ^+ 2 = v -> a' * (a + b) = a * b + v ->
  (a - w) * (b - w) = (a + b) * (a' - w).
Proof. move=> <- E. have -> : (a + b) * (a' - w) = a' * (a + b) - (a + b) * w by ring. rewrite E. ring. Qed.

Lemma tstep_idR (R : comNzRingType) (a c0 c1 a' w v : R) : w ^+ 2 = v -> a' * (a * c1 + c0) = a * c0 + v * c1 ->
  (a + w) * (c0 + c1 * w) = (a * c1 + c0) * (a' + w).
Proof.
  move=> <- E. have -> : (a * c1 + c0) * (a' + w) = a' * (a * c1 + c0) + (a * c1 + c0) * w by ring.
  rewrite E. ring.
Qed.

Lemma step_h (a b a' : F6) : a' * (a + b) = a * b + v6 ->
  (C12 a' - w12) ^+ h = (C12 a - w12) ^+ h * (C12 b - w12) ^+ h.
Proof.
  move=> E. have [_ Ha] := andP (aw_neq0 a). have [_ Hb] := andP (aw_neq0 b).
  have E' : C12 a' * (C12 a + C12 b) = C12 a * C12 b + C12 v6 by have := congr1 C12 E; rewrite !(rmorphM, rmorphD).
  rewrite -exprMn. apply: esym. apply: (@prop_h _ _ (a + b)); last exact: mulf_neq0 Ha Hb.
  rewrite rmorphD. exact: step_idR w12_sq E'.
Qed.

Lemma tstep_h (a c0 c1 a' : F6) : a' * (a * c1 + c0) = a * c0 + v6 * c1 -> C12 c0 + C12 c1 * w12 != 0 ->
  (C12 a' + w12) ^+ h = (C12 a + w12) ^+ h * (C12 c0 + C12 c1 * w12) ^+ h.
Proof.
  move=> E Hc. have [Ha _] := andP (aw_neq0 a).
  have E' : C12 a' * (C12 a * C12 c1 + C12 c0) = C12 a * C12 c0 + C12 v6 * C12 c1.
  { by have := congr1 C12 E; rewrite !(rmorphM, rmorphD). }
  rewrite -exprMn. apply: esym. apply: (@prop_h _ _ (a * c1 + c0)); last exact: mulf_neq0 Ha Hc.
  rewrite rmorphD rmorphM. exact: tstep_idR w12_sq E'.
Qed.

(** ** The Z elements *)
Lemma f6eqb_sound x y : f6eqb x y -> psi6 x = psi6 y.
Proof.
  case: x => [[x0 x1] x2]; case: y => [[y0 y1] y2]. rewrite /f6eqb /f6c0 /f6c1 /f6c2. cbn [fst snd].
  move=> /andP [/andP [/f2eqb_psi E0 /f2eqb_psi E1] /f2eqb_psi E2].
  by rewrite /psi6 /f6c0 /f6c1 /f6c2; cbn [fst snd]; rewrite E0 E1 E2.
Qed.

Lemma f12eqb_sound x y : f12eqb x y -> psi12 x = psi12 y.
Proof. by rewrite /f12eqb /psi12 => /andP [/f6eqb_sound -> /f6eqb_sound ->]. Qed.

Lemma psi6_vZ : psi6 vZ = v6. Proof. by rewrite /vZ psi6_v psi6_1 mulr1. Qed.

Local Opaque f6add f6sub f6mul f6neg f6v f6inv f6eqb psi6 f12mul f12inv f12eqb.

Lemma psi12_pair x : psi12 x = C12 (psi6 x.1) + C12 (psi6 x.2) * w12. Proof. by []. Qed.
Lemma psi12_amZ a : psi12 (amZ a) = C12 (psi6 a) - w12.
Proof. by rewrite psi12_pair; cbn [fst snd amZ]; rewrite psi6_neg psi6_1 rmorphN rmorph1 mulN1r. Qed.
Lemma psi12_apZ a : psi12 (apZ a) = C12 (psi6 a) + w12.
Proof. by rewrite psi12_pair; cbn [fst snd apZ]; rewrite psi6_1 rmorph1 mul1r. Qed.

Lemma ok6_neg1 : ok6 (f6neg f6one). Proof. exact: ok6_neg ok6_1. Qed.

Lemma sqn_exp k (y : F12) : sqn k y = y ^+ (2 ^ k)%N.
Proof. elim: k y => [|k IH] y; first by rewrite expn0 expr1. by rewrite sqnS IH -exprM -expnS. Qed.

(* no [//] here: it would compute in F_p12 *)
Lemma psi12_sq y : psi12 (f12mul y y) = psi12 y ^+ 2. Proof. exact: (etrans (psi12_mul y y) (esym (expr2 _))). Qed.

Lemma psi12_sqsZ k : forall y, psi12 (sqsZ k y) = sqn k (psi12 y).
Proof.
  elim: k => [|k IH] y; first by reflexivity.
  exact: (etrans (IH _) (etrans (congr1 (sqn k) (psi12_sq y)) (esym (sqnS k _)))).
Qed.

Lemma size_sqtab n : forall y, size (sqtab n y) = n.
Proof. elim: n => [|n IH] y; first by reflexivity. exact: (congr1 S (IH _)). Qed.

Lemma nth_sqtab n : forall y k, (k < n)%N -> nth f12zero (sqtab n y) k = sqsZ k y.
Proof.
  elim: n => [|n IH] y k Hk; first by move: Hk; rewrite ltn0.
  case: k Hk => [|k] Hk; first by reflexivity. exact: (IH _ k Hk).
Qed.

Lemma psi12_sqtab n y k : (k < n)%N -> psi12 (nth f12zero (sqtab n y) k) = sqn k (psi12 y).
Proof. move=> Hk. exact: (etrans (congr1 psi12 (nth_sqtab y Hk)) (psi12_sqsZ k y)). Qed.

Lemma crossZ_h x y : crossZ x y -> psi12 x != 0 -> psi12 y != 0 -> psi12 x ^+ h = psi12 y ^+ h.
Proof.
  move=> /f6eqb_sound. rewrite !psi6_mul !psi12_pair => E Hx Hy. exact: cross_h E Hx Hy.
Qed.

Lemma stepZ_h a0 a a' : stepZ a0 a a' ->
  (C12 (psi6 a') - w12) ^+ h = (C12 (psi6 a) - w12) ^+ h * (C12 (psi6 a0) - w12) ^+ h.
Proof. move=> /f6eqb_sound. rewrite psi6_mul !psi6_add psi6_mul psi6_vZ. exact: step_h. Qed.

Lemma tstepZ_h c a a' : tstepZ c a a' -> psi12 c != 0 ->
  (C12 (psi6 a') + w12) ^+ h = (C12 (psi6 a) + w12) ^+ h * psi12 c ^+ h.
Proof.
  move=> /f6eqb_sound. rewrite psi6_mul !psi6_add !psi6_mul psi6_vZ psi12_pair. exact: tstep_h.
Qed.

(** A table whose neighbours multiply by g: entry d is the first one times g^d. *)
Lemma table_pow (f : fp6 -> F12) (P : fp6 -> fp6 -> bool) (g : F12) :
  (forall a a', P a a' -> f a' = f a * g) ->
  forall t a d, neighbours P a t -> (d < size (a :: t))%N -> f (nth f6zero (a :: t) d) = f a * g ^+ d.
Proof.
  move=> HP. elim=> [|a' t IH] a [|d] //; try by rewrite expr0 mulr1.
  move=> /andP [Ha Ht] Hd. have -> : nth f6zero [:: a, a' & t] d.+1 = nth f6zero (a' :: t) d by [].
  by rewrite (IH a' d Ht Hd) (HP _ _ Ha) exprS mulrA.
Qed.

Lemma pw_nat n : Z.of_nat (2 ^ n)%N = pw n.
Proof.
  rewrite /pw. elim: n => [|n IH]; first by reflexivity.
  rewrite expnS -multE Nat2Z.inj_mul IH (Nat2Z.inj_succ n) (Z.pow_succ_r 2 _ (Nat2Z.is_nonneg n)). by [].
Qed.

Lemma nz_shift d lo : (0 <= d)%Z -> nz ((d + 1) * pw lo) = (2 ^ lo * (Z.to_nat d).+1)%N.
Proof.
  move=> Hd. have Hp := pw_gt0 lo. have H0 : (0 <= (d + 1) * pw lo)%Z by nia.
  apply: Nat2Z.inj. rewrite (Residue.NZI.nz_id H0) -multE Nat2Z.inj_mul pw_nat (Nat2Z.inj_succ (Z.to_nat d)) (Z2Nat.id _ Hd). lia.
Qed.

Lemma digit_nat d n : (0 <= d < pw n)%Z -> (Z.to_nat d < 2 ^ n)%N.
Proof.
  move=> [H0 H1]. apply/ltP. apply: (proj2 (Nat2Z.inj_lt _ _)). by rewrite pw_nat (Z2Nat.id _ H0).
Qed.

Lemma ent_imw w d : (Z.to_nat d < size (ztab w))%N -> ent (imw w) d = psi6 (nth f6zero (ztab w) (Z.to_nat d)).
Proof. move=> Hd. rewrite /ent /imw. cbn [wtab]. exact: (nth_map f6zero). Qed.

(** The exponents, on variables (m is h). *)
Lemma win_alg (X B : F12) (m p q d : nat) : (X ^+ p) ^+ m = (B ^+ q) ^+ m ->
  (X ^+ m * (X ^+ m) ^+ d) ^+ p = (B ^+ m) ^+ (q * d.+1).
Proof. move=> E. by rewrite -exprS exprAC [(X ^+ m) ^+ p]exprAC E [(B ^+ q) ^+ m]exprAC -exprM. Qed.

Lemma top_alg (A B : F12) (m q d : nat) : A ^+ m * ((B ^+ q) ^+ m) ^+ d = A ^+ m * (B ^+ m) ^+ (q * d).
Proof. by rewrite [(B ^+ q) ^+ m]exprAC -exprM. Qed.

Section Tabs.
Variable c : kconst.
Let Bb : F12 := C12 (psi6 (k_b1 c)) - w12.
Definition Gk : F12 := Bb ^+ h.

Lemma Bb_neq0 : Bb != 0. Proof. by have [_ H] := andP (aw_neq0 (psi6 (k_b1 c))). Qed.
Lemma Gk_neq0 : Gk != 0. Proof. exact: expf_neq0 _ Bb_neq0. Qed.

Lemma bsq_nth k : (k < NSQ)%N -> psi12 (nth f12zero (bsq_of c) k) = Bb ^+ (2 ^ k)%N.
Proof. move=> Hk. by rewrite /bsq_of (psi12_sqtab _ Hk) psi12_amZ sqn_exp. Qed.

Lemma win_chk_ok k w : win_chk (bsq_of c) k w -> win_ok Gk k (imw w).
Proof.
  rewrite /win_chk. case Et : (ztab w) => [|a0 t] //. move=> /and4P [/eqP Hs Hlo Hn Hc] d Hd.
  rewrite size_sqtab in Hlo.
  have Hd' : (Z.to_nat d < size (a0 :: t))%N by rewrite Hs; exact: digit_nat Hd.
  have Hsz : (Z.to_nat d < size (ztab w))%N by rewrite Et.
  have Ht : (C12 (ent (imw w) d) - w12) ^+ h =
            (C12 (psi6 a0) - w12) ^+ h * ((C12 (psi6 a0) - w12) ^+ h) ^+ Z.to_nat d.
  { rewrite (ent_imw Hsz) Et.
    exact: (@table_pow (fun a => (C12 (psi6 a) - w12) ^+ h) (stepZ a0) ((C12 (psi6 a0) - w12) ^+ h)
      (fun a a' H => stepZ_h H) t a0 (Z.to_nat d) Hn Hd'). }
  have [_ Ha0] := andP (aw_neq0 (psi6 a0)).
  have Hx : psi12 (sqsZ k (amZ a0)) = (C12 (psi6 a0) - w12) ^+ (2 ^ k)%N by rewrite psi12_sqsZ psi12_amZ sqn_exp.
  have Hy := bsq_nth Hlo.
  have := crossZ_h Hc. rewrite Hx Hy => /(_ (expf_neq0 _ Ha0) (expf_neq0 _ Bb_neq0)) E.
  apply: (etrans (congr1 (sqn k) Ht)). apply: (etrans _ (congr1 (fun n => Gk ^+ n) (esym (nz_shift (zlo w) (proj1 Hd))))).
  apply: (etrans (sqn_exp k _)). exact: (win_alg _ E).
Qed.

Lemma plan_chk_ok ks : forall plan, plan_chk (bsq_of c) ks plan -> plan_ok Gk ks (map (map imw) plan).
Proof.
  elim: ks => [|k ks IH] [|ws plan] //= /andP [Hw Hp]. split; last exact: IH.
  elim: ws Hw => [|w ws IHw] /=; first by move=> _; constructor.
  move=> /andP [H1 H2]. constructor; [exact: win_chk_ok H1 | exact: IHw].
Qed.

(** The end's table: entry d is the first one times G^(2^lo d). *)
Lemma top_ent a0 t d : let w := k_top c in ztab w = a0 :: t -> size (ztab w) = (2 ^ zwd w)%N -> (zlo w < NSQ)%N ->
  neighbours (tstepZ (nth f12zero (bsq_of c) (zlo w))) a0 t -> (0 <= d < pw (zwd w))%Z ->
  (C12 (ent (imw w) d) + w12) ^+ h = (C12 (psi6 a0) + w12) ^+ h * Gk ^+ (2 ^ zlo w * Z.to_nat d)%N.
Proof.
  move=> w Et Hs Hlo Hn Hd.
  have Hsz : (Z.to_nat d < size (ztab w))%N by rewrite Hs; exact: digit_nat Hd.
  have HB := bsq_nth Hlo. have HB0 : psi12 (nth f12zero (bsq_of c) (zlo w)) != 0 by rewrite HB; exact: expf_neq0 _ Bb_neq0.
  have Ht : (C12 (ent (imw w) d) + w12) ^+ h =
            (C12 (psi6 a0) + w12) ^+ h * (psi12 (nth f12zero (bsq_of c) (zlo w)) ^+ h) ^+ Z.to_nat d.
  { rewrite (ent_imw Hsz) Et. rewrite Et in Hsz.
    exact: (@table_pow (fun a => (C12 (psi6 a) + w12) ^+ h) _ (psi12 (nth f12zero (bsq_of c) (zlo w)) ^+ h)
      (fun a a' H => tstepZ_h H HB0) t a0 (Z.to_nat d) Hn Hsz). }
  rewrite HB in Ht. exact: (etrans Ht (top_alg _ _ _ _ _)).
Qed.
End Tabs.

(** ** The two exponentiations by h *)
Definition fM (P : g1Z) (Q : g2Z) : F12 := fm tower_mc P Q.

Lemma fm_rel P Q : rel ok12 psi12 (fm tower_Z P Q) (fM P Q).
Proof.
  apply: (miller_mor _ _ _ _ o12Z_mor).
  - exact: (lift1_mor tower_Z_mor _ _ (g1_of_mor tower_Z_mor P)).
  - exact: (untwist_mor tower_Z_mor _ _ (g2_of_mor tower_Z_mor Q)).
Qed.

Lemma ok12_amZ a : ok6 a -> ok12 (amZ a). Proof. move=> H. split; [exact: H | exact: ok6_neg1]. Qed.

Lemma gpowZ x k : ok12 x -> psi12 (gpow o12Z x k) = psi12 x ^+ Pos.to_nat k.
Proof.
  move=> Hx. have [_ E] := gpow_mor _ _ _ _ o12Z_mor x (psi12 x) k (Logic.conj Hx erefl).
  exact: (etrans E (gpow_mc (K := F12) _ _)).
Qed.

Lemma psi12_mulE x y X Y : psi12 x = X -> psi12 y = Y -> psi12 (f12mul x y) = X * Y.
Proof. move=> <- <-. exact: psi12_mul. Qed.

(** On variables. *)
Lemma quot_h (x y : F12) : (x * y^-1) ^+ h = 1 -> x ^+ h = y ^+ h.
Proof.
  move=> E. have Hh : (0 < h)%N by rewrite -H_POS_nz; apply/ltP; exact: Pos2Nat.is_pos.
  have Hy : y != 0.
  { apply/eqP => Z0. move: E. rewrite Z0 invr0 mulr0 expr0n (gtn_eqF Hh) => /eqP. by rewrite eq_sym oner_eq0. }
  have Hyh : y ^+ h != 0 := expf_neq0 _ Hy.
  apply: (mulIf (invr_neq0 Hyh)). by rewrite -exprVn -exprMn E exprVn (divff Hyh).
Qed.

Lemma hone_h x y : hone x y -> psi12 x ^+ h = psi12 y ^+ h.
Proof.
  move=> /f12eqb_sound H. apply: quot_h.
  have E := gpowZ H_POS (ok12_mul x (f12inv y)).
  have Em : psi12 (f12mul x (f12inv y)) = psi12 x * (psi12 y)^-1 := psi12_mulE erefl (psi12_inv y).
  have En := congr1 (fun n => psi12 (f12mul x (f12inv y)) ^+ n) H_POS_nz.
  have Eh := congr1 (fun z => z ^+ h) Em.
  exact: (etrans (esym Eh) (etrans (esym En) (etrans (esym E) (etrans H psi12_1)))).
Qed.

Lemma red2_ok a : red2 a -> ok2 a.
Proof.
  case: a => a0 a1. rewrite /red2 /redZ. cbn [fst snd].
  move=> /andP [/andP [/Z.leb_le ? /Z.ltb_lt ?] /andP [/Z.leb_le ? /Z.ltb_lt ?]]. by split; split.
Qed.
Lemma red6_ok a : red6 a -> ok6 a.
Proof. move=> /and3P [H0 H1 H2]. split; [exact: red2_ok H0 | exact: red2_ok H1 | exact: red2_ok H2]. Qed.

Section Keys.
Variables (vk : vkey) (c : kconst) (ic0 ic1 : g1Z).
Hypothesis Hic : vk_ic vk = [:: ic0; ic1].
Let ga := vk_gamma vk.

Lemma chk_b1_ok : chk_b1 vk c -> Gk c = fM ic1 ga ^+ h.
Proof.
  rewrite /chk_b1 Hic => /hone_h. rewrite psi12_amZ. by rewrite (proj2 (fm_rel ic1 ga)).
Qed.

Lemma offZ_pos : (0 < offZ c)%Z.
Proof.
  rewrite /offZ /all_wins /=. have := pw_gt0 (zlo (k_top c)).
  have : (0 <= zsum (fun w => pw (zlo w)) (flatten (k_plan c)))%Z by apply: zsum_ge0 => w; have := pw_gt0 (zlo w); lia.
  lia.
Qed.

Lemma offsets_of : offsets (top_of c :: flatten (plan_of c)) = offZ c.
Proof.
  rewrite /offsets /offZ /all_wins /top_of /plan_of -map_flatten.
  exact: (zsum_map imw (fun w => pw (wlo w)) (k_top c :: flatten (k_plan c))).
Qed.

Lemma end_alg (A B f : F12) (m n k d : nat) : (A * B ^+ n) ^+ m = (f * B ^+ k) ^+ m ->
  A ^+ m * (B ^+ m) ^+ (k * d) * (B ^+ m) ^+ n = f ^+ m * (B ^+ m) ^+ (k * d.+1).
Proof.
  rewrite !exprMn [(B ^+ n) ^+ m]exprAC [(B ^+ k) ^+ m]exprAC => E.
  by rewrite mulrAC E -mulrA -exprD mulnS.
Qed.

Lemma off_nat : Pos.to_nat (Z.to_pos (offZ c)) = nz (offZ c).
Proof.
  apply: Nat2Z.inj. rewrite positive_nat_Z (Residue.NZI.nz_id (Z.lt_le_incl _ _ offZ_pos)). exact: Z2Pos.id offZ_pos.
Qed.

Lemma chk_top_ok : chk_top vk c -> ok6 (k_b1 c) ->
  end_ok (Gk c) ((fM (vk_alpha vk) (vk_beta vk) * fM ic0 ga) ^+ h) (top_of c) (plan_of c).
Proof.
  rewrite /chk_top Hic. case Et : (ztab (k_top c)) => [|a0 t] //. rewrite -Et.
  move=> /and4P [/eqP Hs Hlo Hn /hone_h Hh] Hok d Hd.
  have EB : psi12 (gpow o12Z (amZ (k_b1 c)) (Z.to_pos (offZ c))) = (C12 (psi6 (k_b1 c)) - w12) ^+ nz (offZ c).
  { apply: (etrans (gpowZ _ (ok12_amZ Hok))).
    exact: (etrans (congr1 (fun z => z ^+ _) (psi12_amZ _)) (congr1 (fun n => _ ^+ n) off_nat)). }
  have EL := psi12_mulE (psi12_apZ a0) EB.
  have ER := psi12_mulE (psi12_mulE (proj2 (fm_rel (vk_alpha vk) (vk_beta vk))) (proj2 (fm_rel ic0 ga))) (bsq_nth c Hlo).
  have E := etrans (esym (congr1 (fun z => z ^+ h) EL)) (etrans Hh (congr1 (fun z => z ^+ h) ER)).
  have Eo := congr1 (fun z => Gk c ^+ nz z) offsets_of.
  have Es := congr1 (fun n => Gk c ^+ n) (nz_shift (zlo (k_top c)) (proj1 Hd)).
  apply: (etrans (f_equal2 *%R (top_ent Et Hs Hlo Hn Hd) Eo)).
  apply: (etrans _ (esym (congr1 (fun z => _ * z) Es))).
  exact: end_alg _ E.
Qed.

(** e(IC_0 + [x] IC_1, gamma) = e(IC_0, gamma) e(IC_1, gamma)^x: bilinearity, at this key and input. *)
Definition bilin_at (x : Z) : Prop :=
  e tower_mc (lin_comb tower_mc (vk_ic vk) [:: x]) (g2_of tower_mc ga) =
  e tower_mc (g1_of tower_mc ic0) (g2_of tower_mc ga) * e tower_mc (g1_of tower_mc ic1) (g2_of tower_mc ga) ^+ nz x.

Lemma inv_bilin (fL f0 f1 : F12) (n : nat) : fL^-1 ^+ h = f0^-1 ^+ h * (f1^-1 ^+ h) ^+ n -> fL ^+ h = f0 ^+ h * (f1 ^+ h) ^+ n.
Proof.
  rewrite !exprVn -invfM => E. exact: invr_inj E.
Qed.

Lemma e_fM P Q : e tower_mc P Q = (miller (o12 tower_mc) (lift1 tower_mc P) (untwist tower_mc Q))^-1 ^+ h.
Proof. exact: final_mc. Qed.

Theorem keys_sound x : keys_ok vk c -> (0 <= x < 2 ^ 255)%Z -> bilin_at x ->
  (vrun (vs_of x (plan_of c)) * end_of x (top_of c)) ^+ h =
  (fM (vk_alpha vk) (vk_beta vk) *
   miller (o12 tower_mc) (lift1 tower_mc (lin_comb tower_mc (vk_ic vk) [:: x])) (untwist tower_mc (g2_of tower_mc ga))) ^+ h.
Proof.
  move=> /and3P [/and4P [/red6_ok Hok _ Hlay Htab] Hb1 Htop] Hx Hbil.
  have HG := chk_b1_ok Hb1.
  rewrite /bilin_at !e_fM in Hbil. have Hb := inv_bilin Hbil.
  have Hcov : covers 255 (map pos (top_of c :: flatten (plan_of c)))
     (sort (fun a b => a.1 <= b.1)%N (map zpos (all_wins c))).
  { have <- : map zpos (all_wins c) = map pos (top_of c :: flatten (plan_of c)); last exact: Hlay.
    by rewrite /all_wins /top_of /plan_of -map_flatten -map_cons -map_comp. }
  apply: (constants_sound (Gk_neq0 c) (plan_chk_ok Htab) (chk_top_ok Htop Hok) Hcov Hx).
  rewrite HG. exact: Hb.
Qed.

Lemma vs_size x : keys_ok vk c -> size (vs_of x (plan_of c)) = size STEPS.
Proof. move=> /and3P [/and4P [_ _ _ Htab] _ _]. rewrite /vs_of size_map. exact: plan_size (plan_chk_ok Htab). Qed.

(** delta's side of [Core.core_sound]. *)
Theorem delta_sound C : keys_ok vk c -> let D := pt2 (vk_delta vk) in
  on_curve b2 D /\ exists sD, [/\ Steps.kinds sD = STEPS, Steps.steps_ok D D sD &
    slines C D sD = map (cline C) (k_lines c)].
Proof.
  move=> /and3P [/and4P [_ /andP [Hon Hl] _ _] _ _] D. split; last exact: lines_sound Hl.
  have [M _ _ _ _ _ _ _] := tower_Z_mor. move: Hon.
  rewrite /on_E' (gon_mor _ _ _ _ o2Z_mor _ _ _ _ (m_of2 _ _ _ _ _ _ _ _ tower_Z_mor TWIST_B) (g2_of_mor tower_Z_mor (vk_delta vk))).
  rewrite /D /pt2. case: (vk_delta vk) => x y. exact: (proj1 (on_E'_mc x y)).
Qed.
End Keys.

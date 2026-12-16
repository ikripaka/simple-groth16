(** * The window tables give the public input's term (B9, the key's constants)

    New.  main multiplies D, at some steps, by a - w for the table entry a of a window's digit, and at the end by
    a_tau + w for the entry of the top window's digit ([pairing.Prover]).  After h, with G = f_{IC_1, gamma}^h:

    - an entry d of a window at bit lo, at a step with k doublings after it, must satisfy
      ((a_d - w)^h)^(2^k) = G^((d + 1) 2^lo) ([win_ok]); then the loop on the factors gives
      G^(sum (digit + 1) 2^lo) ([run_h]);
    - the end's entry d carries the rest: (a_d + w)^h G^(sum 2^lo) = K0 G^((d + 1) 2^lo_top) ([end_ok]), K0 =
      (f_{alpha, beta} f_{IC_0, gamma})^h;
    - the windows cover the bits of x once ([covers], on the positions, by computation), so the digits make x
      ([digits_sum]), the offsets 2^lo cancel, and the product is K0 G^x ([windows_sound]).

    With bilinearity at this key and input ([bilin_at], an instance of the labelled axiom 3: a hypothesis here), it is
    (f_{alpha, beta} f_{L, gamma})^h, L = IC_0 + [x] IC_1 ([constants_sound]): the last hypothesis of
    [Core.core_sound].  One public input, as main has.  That the key's tables satisfy [plan_ok] and [end_ok] is for
    the checker. *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From mathcomp Require Import ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves.
From BLS12381 Require Import Algebra.Torus Algebra.Core.
From BLS12381 Require Math.BLS12381 Algebra.Residue.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation C12 := (qpolyC h12).
Local Notation nz := Residue.NZI.nz.
Local Notation h := (nz Math.BLS12381.H).

(** ** Exponents on Z *)
Lemma nzD a b : (0 <= a)%Z -> (0 <= b)%Z -> nz (a + b) = (nz a + nz b)%N.
Proof.
  move=> Ha Hb. apply: Nat2Z.inj. rewrite -plusE Nat2Z.inj_add !Residue.NZI.nz_id //. lia.
Qed.

Definition pw (n : nat) : Z := (2 ^ Z.of_nat n)%Z.
Lemma pw_gt0 n : (0 < pw n)%Z. Proof. apply: Z.pow_pos_nonneg; lia. Qed.
Lemma pwD a b : pw (a + b) = (pw a * pw b)%Z.
Proof. rewrite /pw -plusE Nat2Z.inj_add Z.pow_add_r //; lia. Qed.

(** ** Sums over lists, on Z *)
Fixpoint zsum (T : Type) (f : T -> Z) (s : seq T) : Z := match s with nil => 0%Z | a :: s' => (f a + zsum f s')%Z end.

Lemma zsum_cat T (f : T -> Z) s1 s2 : zsum f (s1 ++ s2) = (zsum f s1 + zsum f s2)%Z.
Proof. elim: s1 => [|a s IH] //=. by rewrite IH Z.add_assoc. Qed.
Lemma zsum_map T U (g : T -> U) f s : zsum f (map g s) = zsum (fun a => f (g a)) s.
Proof. elim: s => [|a s IH] //=. by rewrite IH. Qed.
Lemma zsum_ge0 T (f : T -> Z) s : (forall a, (0 <= f a)%Z) -> (0 <= zsum f s)%Z.
Proof. move=> Hf. elim: s => [|a s IH] /=; first by []. have := Hf a. lia. Qed.
Lemma zsumD T (f g : T -> Z) s : zsum (fun a => (f a + g a)%Z) s = (zsum f s + zsum g s)%Z.
Proof. elim: s => [|a s IH] //=. rewrite IH. lia. Qed.

Lemma zsum_perm (T : eqType) (f : T -> Z) s t : perm_eq s t -> zsum f s = zsum f t.
Proof.
  move=> Hp. have := @catCA_perm_ind T (fun u => zsum f s = zsum f u) _ s t Hp erefl. apply.
  move=> s1 s2 s3. rewrite !zsum_cat. lia.
Qed.

(** ** Digits: windows (lo, width) that cover the bits 0 .. n - 1 once give x mod 2^n *)
Definition zdig (x : Z) (q : nat * nat) : Z := ((x / pw q.1) mod pw q.2)%Z.

Fixpoint chain (lo : nat) (qs : seq (nat * nat)) : nat :=
  match qs with nil => lo | q :: qs' => chain (lo + q.2) qs' end.
Fixpoint chained (lo : nat) (qs : seq (nat * nat)) : bool :=
  match qs with nil => true | q :: qs' => (q.1 == lo) && chained (lo + q.2) qs' end.

Lemma chain_sum x qs : forall lo, chained lo qs ->
  zsum (fun q => (zdig x q * pw q.1)%Z) qs = (x mod pw (chain lo qs) - x mod pw lo)%Z.
Proof.
  elim: qs => [|[l w] qs IH] lo /=; first by move=> _; lia.
  move=> /andP [/eqP -> Hc]. rewrite (IH _ Hc) /zdig. cbn [fst snd].
  have H1 := pw_gt0 lo. have H2 := pw_gt0 w.
  have E : (x mod pw (lo + w) = x mod pw lo + pw lo * ((x / pw lo) mod pw w))%Z.
  { rewrite pwD. apply: Z.rem_mul_r; lia. }
  rewrite E. lia.
Qed.

(** The positions are a permutation of a chain from bit 0 to bit n. *)
Definition covers (n : nat) (qs sorted : seq (nat * nat)) : bool :=
  [&& perm_eq qs sorted, chained 0 sorted & chain 0 sorted == n].

Lemma digits_sum n qs sorted x : covers n qs sorted -> (0 <= x < pw n)%Z ->
  zsum (fun q => (zdig x q * pw q.1)%Z) qs = x.
Proof.
  move=> /and3P [Hp Hc /eqP En] Hx. rewrite (zsum_perm _ Hp) (chain_sum _ Hc) En Z.mod_small //.
  rewrite /pw Z.mod_1_r. lia.
Qed.

(** ** Windows and their factors *)
Record win := Win { wlo : nat; wwd : nat; wtab : seq F6 }.
Definition pos (w : win) : nat * nat := (wlo w, wwd w).
Definition dig (x : Z) (w : win) : Z := zdig x (pos w).
Definition ent (w : win) (d : Z) : F6 := nth 0 (wtab w) (Z.to_nat d).

Definition fac (x : Z) (w : win) : F12 := C12 (ent w (dig x w)) - w12.
Definition facs (x : Z) (ws : seq win) : F12 := foldr (fun w acc => fac x w * acc) 1 ws.
(** The factors of each step; the end's. *)
Definition vs_of (x : Z) (plan : seq (seq win)) : list F12 := map (facs x) plan.
Definition end_of (x : Z) (top : win) : F12 := C12 (ent top (dig x top)) + w12.

Lemma dig_ge0 x w : (0 <= dig x w < pw (wwd w))%Z.
Proof. rewrite /dig /zdig. cbn [fst snd pos]. exact: Z.mod_pos_bound (pw_gt0 _). Qed.

Lemma facs_neq0 x ws : facs x ws != 0.
Proof.
  elim: ws => [|w ws IH] /=; first exact: oner_neq0.
  rewrite mulf_neq0 //. by case/andP: (aw_neq0 (ent w (dig x w))).
Qed.

Lemma vs_neq0 x plan : all (fun v => v != 0) (vs_of x plan).
Proof. elim: plan => [|ws plan IH] //=. by rewrite facs_neq0. Qed.

(** ** The loop on the factors, after h *)
Definition sqn (k : nat) (y : F12) : F12 := iter k (fun z => z ^+ 2) y.
Lemma sqnM k a b : sqn k (a * b) = sqn k a * sqn k b.
Proof. elim: k => [|k IH] //. by rewrite /sqn !iterS -/(sqn k _) -/(sqn k _) -/(sqn k _) IH exprMn. Qed.
Lemma sqn1 k : sqn k 1 = 1.
Proof. elim: k => [|k IH] //. by rewrite /sqn iterS -/(sqn k 1) IH expr1n. Qed.

(** The doublings left. *)
Fixpoint dbls (ks : list Base.Params.kind) : nat :=
  match ks with nil => 0%N | Base.Params.KD :: ks' => (dbls ks').+1 | Base.Params.KA :: ks' => dbls ks' end.

Section Tables.
Variable G : F12.

Definition win_ok (k : nat) (w : win) : Prop :=
  forall d, (0 <= d < pw (wwd w))%Z -> sqn k ((C12 (ent w d) - w12) ^+ h) = G ^+ nz ((d + 1) * pw (wlo w)).

Fixpoint plan_ok (ks : list Base.Params.kind) (plan : seq (seq win)) : Prop :=
  match ks, plan with
  | nil, nil => True
  | _ :: ks', ws :: plan' => List.Forall (win_ok (dbls ks')) ws /\ plan_ok ks' plan'
  | _, _ => False
  end.

Definition shifted (x : Z) (w : win) : Z := ((dig x w + 1) * pw (wlo w))%Z.

Lemma shifted_ge0 x w : (0 <= shifted x w)%Z.
Proof. rewrite /shifted. have := dig_ge0 x w. have := pw_gt0 (wlo w). nia. Qed.

Lemma expG_sum x ws1 ws2 :
  G ^+ nz (zsum (shifted x) (ws1 ++ ws2)) = G ^+ nz (zsum (shifted x) ws1) * G ^+ nz (zsum (shifted x) ws2).
Proof. rewrite zsum_cat nzD ?exprD //; apply: zsum_ge0; exact: shifted_ge0. Qed.

Lemma expG_cons x w ws :
  G ^+ nz (zsum (shifted x) (w :: ws)) = G ^+ nz (shifted x w) * G ^+ nz (zsum (shifted x) ws).
Proof. by rewrite [zsum _ (w :: ws)]/= nzD ?exprD //; [exact: shifted_ge0 | apply: zsum_ge0; exact: shifted_ge0]. Qed.

Lemma nz0 : nz 0 = 0%N. Proof. apply: Nat2Z.inj. by rewrite Residue.NZI.nz_id. Qed.

Lemma facs_h x k ws : List.Forall (win_ok k) ws -> sqn k (facs x ws ^+ h) = G ^+ nz (zsum (shifted x) ws).
Proof.
  elim=> [|w ws' Hw _ IH]; first by rewrite /= expr1n sqn1 nz0 expr0.
  have -> : facs x (w :: ws') = fac x w * facs x ws' by [].
  by rewrite exprMn sqnM IH (Hw _ (dig_ge0 x w)) expG_cons.
Qed.

Lemma sqnS k y : sqn k.+1 y = sqn k (y ^+ 2). Proof. by rewrite /sqn iterSr. Qed.

Theorem run_h x ks : forall plan d, plan_ok ks plan ->
  run 1 d ks (vs_of x plan) ^+ h = sqn (dbls ks) (d ^+ h) * G ^+ nz (zsum (shifted x) (flatten plan)).
Proof.
  elim: ks => [|k ks IH] [|ws plan] d; try by case.
  { move=> _. have E : G ^+ nz 0 = 1 by rewrite nz0.
    exact: (esym (etrans (congr1 (fun y => d ^+ h * y) E) (mulr1 _))). }
  move=> [Hws Hpl]. have Hf := facs_h x Hws. case: k.
  - have -> : run 1 d (Base.Params.KD :: ks) (vs_of x (ws :: plan)) = run 1 (d ^+ 2 * facs x ws) ks (vs_of x plan) by [].
    rewrite (IH _ _ Hpl) (exprMn _ (d ^+ 2)) sqnM Hf exprAC -sqnS -mulrA -expG_sum. by [].
  - have -> : run 1 d (Base.Params.KA :: ks) (vs_of x (ws :: plan)) = run 1 (d * 1 * facs x ws) ks (vs_of x plan) by [].
    rewrite (IH _ _ Hpl) (exprMn _ (d * 1)) sqnM Hf (mulr1 d) -mulrA -expG_sum. by [].
Qed.

Lemma plan_size ks : forall plan, plan_ok ks plan -> size plan = size ks.
Proof. elim: ks => [|k ks IH] [|ws plan] //= [_ H]. by rewrite (IH _ H). Qed.

(** The end's table, with the offsets of all the windows. *)
Definition offsets (ws : seq win) : Z := zsum (fun w => pw (wlo w)) ws.
Lemma shifted_sum x ws :
  zsum (shifted x) ws = (zsum (fun q => (zdig x q * pw q.1)%Z) (map pos ws) + offsets ws)%Z.
Proof. elim: ws => [|w ws IH] //=. rewrite IH /shifted /dig /offsets /=. lia. Qed.

Definition end_ok (K0 : F12) (top : win) (plan : seq (seq win)) : Prop :=
  forall d, (0 <= d < pw (wwd top))%Z ->
    (C12 (ent top d) + w12) ^+ h * G ^+ nz (offsets (top :: flatten plan)) = K0 * G ^+ nz ((d + 1) * pw (wlo top)).

(** On variables: the goal's loop must not be unfolded. *)
Lemma cancel_off (v e gr goff gt gx K0 : F12) : goff != 0 ->
  v ^+ h = gr -> e ^+ h * goff = K0 * gt -> gx * goff = gt * gr -> (v * e) ^+ h = K0 * gx.
Proof.
  move=> Ho Hv He Hg. apply: (mulIf Ho). by rewrite exprMn Hv -mulrA He -mulrA Hg mulrCA (mulrC gr).
Qed.

Theorem windows_sound K0 top plan n sorted x :
  G != 0 -> plan_ok STEPS plan -> end_ok K0 top plan ->
  covers n (map pos (top :: flatten plan)) sorted -> (0 <= x < pw n)%Z ->
  (vrun (vs_of x plan) * end_of x top) ^+ h = K0 * G ^+ nz x.
Proof.
  move=> HG Hpl Hend Hcov Hx. set all_ws := top :: flatten plan.
  have Hoff : (0 <= offsets all_ws)%Z by apply: zsum_ge0 => w; have := pw_gt0 (wlo w); lia.
  have Es : zsum (shifted x) all_ws = (x + offsets all_ws)%Z by rewrite shifted_sum (digits_sum Hcov Hx).
  have Hrun : vrun (vs_of x plan) ^+ h = G ^+ nz (zsum (shifted x) (flatten plan)).
  { apply: (etrans (run_h x 1 Hpl)).
    have E : sqn (dbls STEPS) (1 ^+ h) = 1 := etrans (congr1 (sqn _) (expr1n _ h)) (sqn1 _).
    exact: (etrans (congr1 (fun y => y * _) E) (mul1r _)). }
  have Hc := expG_cons x top (flatten plan). rewrite -/all_ws Es (nzD (proj1 Hx) Hoff) exprD in Hc.
  apply: (cancel_off (expf_neq0 (nz (offsets all_ws)) HG) Hrun (Hend _ (dig_ge0 x top))). exact: Hc.
Qed.

(** With bilinearity at this input. *)
Theorem constants_sound f_ab f_0 f_L top plan n sorted x :
  G != 0 -> plan_ok STEPS plan -> end_ok ((f_ab * f_0) ^+ h) top plan ->
  covers n (map pos (top :: flatten plan)) sorted -> (0 <= x < pw n)%Z ->
  f_L ^+ h = f_0 ^+ h * G ^+ nz x ->
  (vrun (vs_of x plan) * end_of x top) ^+ h = (f_ab * f_L) ^+ h.
Proof.
  move=> HG Hpl Hend Hcov Hx Hb. rewrite (windows_sound HG Hpl Hend Hcov Hx).
  by rewrite (exprMn _ f_ab f_0) (exprMn _ f_ab f_L) Hb mulrA.
Qed.
End Tables.

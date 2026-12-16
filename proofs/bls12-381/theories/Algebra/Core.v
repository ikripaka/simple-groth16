(** * The relations' end gives the pairing product (B8, the core of Sound.v that does not read Relations.v)

    New.  [pairing.relations] read in F_p12: one value D, from cp = a_c + w; a doubling D^2 V l_B l_C, an addition
    D cp V l_B l_C, with l_B, l_C the scaled lines of B at P = -A and of delta at C ([MillerSpec.sline]) and V the
    public inputs' factors of the step; at the end X = D pi(cp) (a_tau + w) must satisfy conj(X) = X.

    - [drun_split]: D = cp^|x| pmiller(P, B) pmiller(C, delta) V*, with V* the same loop on the V's alone
      ([vrun]): an identity of commutative rings.
    - X <> 0: lines at a point with y <> 0 are not 0 ([sline_neq0]: the w^3 part is odd, the rest even), E(F_p)
      has no point with y = 0 ([no_2tors1]: its order is odd), and the other factors are not 0 (hypotheses here).
    - conj(X) = X and X <> 0 give X^h = 1 ([fixed_h]).  cp^|x| pi(cp) = cp^Lambda, and (cp^Lambda)^h = 1 as
      r | Lambda ([lambda_h]); so this direction needs neither the residue theorem nor c' in T2.  The lines' powers
      of w make a square of w^(3c), fixed by conj.
    - [core_sound]: so, if (V* (a_tau + w))^h = (K)^h for K the other two Miller values (the key's constants:
      [Keys/]), the four Miller values' product has final exponentiation 1; and B is in G2 ([Steps.steps_g2]). *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div ssralg poly.
From mathcomp Require Import qpoly qfpoly zmodp finalg fingroup ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Spec.BLS12381 Spec.Instance.
From BLS12381 Require Import Algebra.Torus Algebra.MillerSpec.
From BLS12381 Require Math.BLS12381 Math.Constants Math.GroupOrders Math.G2 Math.Frobenius.
From BLS12381 Require Algebra.Residue Algebra.Steps Algebra.PairNeg Spec.Equation.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation o12 := (mc_ops F12).
Local Notation C12 := (qpolyC h12).
Local Notation Fr := (pFrobenius_aut Math.Frobenius.pchar_F12).
Local Notation nz := Residue.NZI.nz.
Local Notation h := (nz Math.BLS12381.H).

(** ** The loop on D, in any commutative ring *)
Section Run.
Variable R : comNzRingType.

(** One double-and-add loop with a factor per step. *)
Fixpoint run (cp d : R) (ks : list Base.Params.kind) (ms : list R) : R :=
  match ks, ms with
  | Base.Params.KD :: ks', m :: ms' => run cp (d ^+ 2 * m) ks' ms'
  | Base.Params.KA :: ks', m :: ms' => run cp (d * cp * m) ks' ms'
  | _, _ => d
  end.

Fixpoint mul2 (xs ys : list R) : list R :=
  match xs, ys with x :: xs', y :: ys' => x * y :: mul2 xs' ys' | _, _ => nil end.

Lemma size_mul2 xs ys : size xs = size ys -> size (mul2 xs ys) = size xs.
Proof. elim: xs ys => [|x xs IH] [|y ys] //= [H]. by rewrite IH. Qed.

Lemma run_mul c1 c2 ks xs ys d1 d2 : size xs = size ks -> size ys = size ks ->
  run (c1 * c2) (d1 * d2) ks (mul2 xs ys) = run c1 d1 ks xs * run c2 d2 ks ys.
Proof.
  elim: ks xs ys d1 d2 => [|k ks IH] [|x xs] [|y ys] d1 d2 //= [Hx] [Hy].
  case: k; rewrite -(IH xs ys _ _ Hx Hy); congr (run _ _ _ _); ring.
Qed.

(** cp alone: cp^k, with the loop's scalar k ([GroupOrders.kend]). *)
Lemma run_pow cp ks k : run cp (cp ^+ Pos.to_nat k) ks (nseq (size ks) 1) =
  cp ^+ Pos.to_nat (Math.GroupOrders.kend k ks).
Proof.
  elim: ks k => [|[] ks IH] k //=.
  - rewrite -IH mulr1 -exprM. congr (run _ (_ ^+ _) _ _). rewrite Pos2Nat.inj_xO /muln /muln_rec. lia.
  - rewrite -IH mulr1 -exprSr. by rewrite Pos2Nat.inj_succ.
Qed.
End Run.

(** ** The scaled lines along a run of steps *)
Fixpoint slines (P : F * F) (T : F2 * F2) (ss : seq Steps.step) : list F12 :=
  match ss with
  | nil => nil
  | s :: ss' => sline P T s.1.2 :: slines P s.2 ss'
  end.

Lemma size_slines P T ss : size (slines P T ss) = size ss.
Proof. elim: ss T => [|s ss IH] T //=. by rewrite IH. Qed.

Lemma size_kinds ss : size (Steps.kinds ss) = size ss.
Proof. exact: size_map. Qed.

Lemma run_slines P T f ss : (foldl (pstep P) (f, T) ss).1 = run 1 f (Steps.kinds ss) (slines P T ss).
Proof.
  elim: ss T f => [|[[[] l] T'] ss IH] T f; first by [].
  - exact: IH.
  - have E : (foldl (pstep P) (f, T) ((Base.Params.KA, l, T') :: ss)).1 =
      (foldl (pstep P) (f * sline P T l, T') ss).1 by [].
    rewrite E IH.
    have E2 : run 1 f (Steps.kinds ((Base.Params.KA, l, T') :: ss)) (slines P T ((Base.Params.KA, l, T') :: ss)) =
      run 1 (f * 1 * sline P T l) (Steps.kinds ss) (slines P T' ss) by [].
    by rewrite E2 (mulr1 f).
Qed.

(** The program's D after the loop: factors V, then B's line at P, then delta's at C. *)
Definition drun (cp : F12) (P C : F * F) (B Dl : F2 * F2) (sB sD : seq Steps.step) (vs : list F12) : F12 :=
  run cp cp STEPS (mul2 vs (mul2 (slines P B sB) (slines C Dl sD))).

Definition vrun (vs : list F12) : F12 := run 1 1 STEPS vs.

Theorem drun_split cp P C B Dl sB sD vs :
  Steps.kinds sB = STEPS -> Steps.kinds sD = STEPS -> size vs = size STEPS ->
  drun cp P C B Dl sB sD vs =
  cp ^+ Pos.to_nat (Math.GroupOrders.kend 1 STEPS) * (vrun vs * (pmiller P B sB * pmiller C Dl sD)).
Proof.
  move=> HB HD Hv.
  have SB : size (slines P B sB) = size STEPS by rewrite size_slines -size_kinds HB.
  have SD : size (slines C Dl sD) = size STEPS by rewrite size_slines -size_kinds HD.
  have SM : size (mul2 (slines P B sB) (slines C Dl sD)) = size STEPS by rewrite size_mul2 ?SB ?SD.
  have SV : size (mul2 vs (mul2 (slines P B sB) (slines C Dl sD))) = size STEPS by rewrite size_mul2 ?Hv ?SM.
  have E1 (ms : list F12) : size ms = size STEPS ->
    run cp cp STEPS ms = run cp cp STEPS (nseq (size STEPS) 1) * run 1 1 STEPS ms.
  { move=> Hm. rewrite -run_mul ?size_nseq // !mulr1. congr (run _ _ _ _).
    elim: ms (size STEPS) Hm => [|m ms IH] [|n] //= [Hm]. by rewrite mul1r -IH. }
  rewrite /drun (E1 _ SV) -(run_pow cp STEPS 1) expr1. congr (_ * _).
  have E2 (xs ys : list F12) : size xs = size STEPS -> size ys = size STEPS ->
    run 1 1 STEPS (mul2 xs ys) = run 1 1 STEPS xs * run 1 1 STEPS ys.
  { move=> Hx Hy. by rewrite -(run_mul 1 1 1 1 Hx Hy) mulr1. }
  rewrite (E2 _ _ Hv SM) (E2 _ _ SB SD) /vrun /pmiller !run_slines. by rewrite HB HD.
Qed.

(** ** Elements killed by h *)
Lemma fixed_h x : conj x = x -> x != 0 -> x ^+ h = 1.
Proof. move=> Hc Hx. by rewrite (Residue.final_easy Hx) /easy Hc (divff Hx) expr1n. Qed.

Lemma lambda_h (cp : F12) : cp != 0 -> (cp ^+ nz Math.BLS12381.LAMBDA) ^+ h = 1.
Proof.
  move=> Hc. apply: (iffRL (Residue.residue (expf_neq0 _ Hc))).
  exists (easy cp). split; first exact: easy_T2.
  by rewrite /easy conjX expr_div_n.
Qed.

Lemma kend_nz : Pos.to_nat (Math.GroupOrders.kend 1 STEPS) = nz X_ABS.
Proof.
  apply: Nat2Z.inj. rewrite positive_nat_Z (Residue.NZI.nz_id Residue.XA_nn). exact: Math.GroupOrders.kend_x.
Qed.

(** The square of a power of w is fixed by conj. *)
Lemma conj_wsq n : conj (w12 ^+ n * w12 ^+ n) = w12 ^+ n * w12 ^+ n.
Proof. by rewrite (conjM (w12 ^+ n)) conjX conj_w -exprMn mulrNN exprMn. Qed.

(** ** Nothing is 0 *)
Lemma run_neq0 (K : fieldType) (cp : K) : cp != 0 -> forall ks ms d, d != 0 -> all (fun m => m != 0) ms ->
  run cp d ks ms != 0.
Proof.
  move=> Hc. elim=> [|k ks IH] [|m ms] d Hd //=; first by case: k.
  move=> /andP [Hm Hms]. case: k; apply: IH => //; by rewrite !mulf_neq0 // expf_neq0.
Qed.

Lemma odd_even_neq0 (K : fieldType) (x y z : K) : (2%:R : K) != 0 -> x != 0 -> x + y + z = 0 -> - x + y + z = 0 -> False.
Proof.
  move=> H2 Hx H H'. have E : 2%:R * x = (x + y + z) - (- x + y + z) by ring.
  move: (mulf_neq0 H2 Hx). by rewrite E H H' subrr eqxx.
Qed.

(** conj of a line, on variables (rewriting in [sline] itself took two minutes). *)
Lemma conj_line (a b c d u : F12) : conj a = a -> conj b = b -> conj c = c -> conj d = d -> conj u = - u ->
  conj (a * u ^+ 3 + b * c * u ^+ 2 + d) = - (a * u ^+ 3) + b * c * u ^+ 2 + d.
Proof.
  move=> Ha Hb Hc Hd Hu. rewrite (conjD (a * u ^+ 3 + b * c * u ^+ 2)) (conjD (a * u ^+ 3)).
  rewrite (conjM a) (conjM (b * c)) (conjM b) !conjX Ha Hb Hc Hd Hu.
  by rewrite PairNeg.cubeN sqrrN mulrN.
Qed.

Lemma sline_neq0 (P : F * F) T l : P.2 != 0 -> sline P T l != 0.
Proof.
  move=> Hy. apply/eqP => H.
  have Hx : E P.2 * w12 ^+ 3 != 0 by rewrite mulf_neq0 ?expf_neq0 ?w12_neq0 // fmorph_eq0.
  have H' : conj (sline P T l) = 0 by rewrite H PairNeg.conj0.
  apply: (odd_even_neq0 two12_neq0 Hx H).
  exact: (etrans (esym (conj_line (PairNeg.conj_E P.2) (PairNeg.conj_emb (- l)) (PairNeg.conj_E P.1)
                                  (PairNeg.conj_emb (l * T.1 - T.2)) conj_w)) H').
Qed.

Lemma slines_neq0 (P : F * F) T ss : P.2 != 0 -> all (fun m => m != 0) (slines P T ss).
Proof. move=> Hy. elim: ss T => [|s ss IH] T //=. by rewrite (sline_neq0 _ _ Hy) IH. Qed.

Lemma pmiller_neq0 P B ss : P.2 != 0 -> pmiller P B ss != 0.
Proof.
  move=> Hy. rewrite /pmiller run_slines. apply: run_neq0; [exact: oner_neq0 | exact: oner_neq0 | exact: slines_neq0].
Qed.

(** E(F_p) has no point of order 2: #E = h1 r is odd. *)
Local Notation H2F := Math.GroupCerts.two_F.
Local Notation H3F := Math.GroupCerts.three_F.
Local Notation H4F := Math.GroupCerts.four_F.

Lemma card_E_odd : Z.odd (Math.BLS12381.H1 * r) = true. Proof. by vm_compute. Qed.

Lemma no_2tors1 (P : F * F) : on_curve (4%:R : F) P -> P.2 != 0.
Proof.
  case: P => x y Hc. cbn [snd]. apply/eqP => Hy. rewrite Hy {y Hy} in Hc. pose P := Some (x, 0 : F).
  have HPo : oc (4%:R : F) P := Hc. have HP : ocb (4%:R : F) P by apply/ocP.
  have H2P : mulp 2 P = None.
  { have -> : mulp 2 P = if x == x then (if (0 : F) == - 0 then None else Some (aff_dbl (x, 0)))
      else Some (aff_add (x, 0) (x, 0)) by [].
    by rewrite eqxx oppr0 eqxx. }
  have Hord := order_prime H2F H3F H4F HP (l := 2) isT ltac:(discriminate) H2P.
  have Hd := order_dvd_card H2F H3F H4F (exist _ P HP). rewrite Hord in Hd.
  case/dvdnP: Hd => m Em. have := card_E_odd.
  rewrite -Math.GroupOrders.card_E Em Math.GroupOrders.Z_of_nat_muln Z.odd_mul. by rewrite andbF.
Qed.

(** ** The end of the relations *)

(** The argument on variables: cx = cp^|x|, wn = w^(3c), V the factors' run, ta = a_tau + w, K the constants. *)
Lemma core_alg cp V ta n mB mD pB pD K :
  cp != 0 -> V != 0 -> ta != 0 -> pB != 0 -> pD != 0 -> pB = mB * w12 ^+ n -> pD = mD * w12 ^+ n ->
  let X := cp ^+ nz X_ABS * (V * (pB * pD)) * Fr cp * ta in
  conj X = X -> (V * ta) ^+ h = K ^+ h -> (mB * mD * K) ^+ h = 1.
Proof.
  move=> Hcp HV Hta NB ND LB LD X HX HK.
  have Hw : w12 ^+ n != 0 by rewrite expf_neq0 // w12_neq0.
  have Ew : (w12 ^+ n * w12 ^+ n) ^+ h = 1 by apply: fixed_h; [exact: conj_wsq | rewrite mulf_neq0].
  have Hl := lambda_h Hcp. rewrite (Residue.lambda_split cp) in Hl.
  have HF : Fr cp != 0 by rewrite pFrobenius_autE expf_neq0.
  have NX : X != 0 by rewrite /X !mulf_neq0 ?expf_neq0.
  have E1 := fixed_h HX NX. move: E1. rewrite /X LB LD.
  move: (w12 ^+ n) (Fr cp) (cp ^+ nz X_ABS) Ew Hl => wn fc cx Ew Hl.
  have regroup (R : comNzRingType) (a b c m1 m2 u t : R) :
    a * (b * (m1 * u * (m2 * u))) * c * t = (c * a) * (u * u) * (m1 * m2 * (b * t)) by ring.
  rewrite regroup (exprMn _ (fc * cx * (wn * wn))) (exprMn _ (fc * cx)) Hl Ew !mul1r.
  by rewrite (exprMn _ (mB * mD)) HK -exprMn.
Qed.

Theorem core_miller (P C : F * F) B Dl sB sD vs ac atau (K : F12) :
  P.2 != 0 -> C.2 != 0 -> on_curve b2 B -> on_curve b2 Dl ->
  Steps.kinds sB = STEPS -> Steps.steps_ok B B sB -> Steps.kinds sD = STEPS -> Steps.steps_ok Dl Dl sD ->
  size vs = size STEPS -> all (fun v => v != 0) vs ->
  let cp := C12 ac + w12 in
  let X := drun cp P C B Dl sB sD vs * Fr cp * (C12 atau + w12) in
  conj X = X ->
  (vrun vs * (C12 atau + w12)) ^+ h = K ^+ h ->
  ((mloop o12 (E P.1, E P.2) (Curves.untwist B)).1 * (mloop o12 (E C.1, E C.2) (Curves.untwist Dl)).1 * K) ^+ h = 1.
Proof.
  move=> HP HC HB HD kB oB kD oD Sv Nv cp X HX HK.
  have Hcp : cp != 0 by case/andP: (aw_neq0 ac).
  have Hta : C12 atau + w12 != 0 :> F12 by case/andP: (aw_neq0 atau).
  have Hv : vrun vs != 0 by apply: run_neq0 => //; exact: oner_neq0.
  have LB := proj1 (miller_link P HB kB oB). have LD := proj1 (miller_link C HD kD oD).
  have ED := drun_split cp P C B Dl kB kD Sv. rewrite kend_nz in ED.
  have HX' := etrans (esym (f_equal (fun d => conj (d * Fr cp * (C12 atau + w12))) ED))
    (etrans HX (f_equal (fun d => d * Fr cp * (C12 atau + w12)) ED)).
  exact: (core_alg Hcp Hv Hta (pmiller_neq0 B sB HP) (pmiller_neq0 Dl sD HC) LB LD HX' HK).
Qed.

(** ** In the spec's terms *)
Local Notation t := tower_mc.

(** By rewriting [untwist_mc]: left to conversion, the two forms of the untwist do not end. *)
Lemma miller_mloop (P : F * F) (Q : F2 * F2) :
  miller o12 (lift1 t (Some P)) (untwist t (Some Q)) = (mloop o12 (E P.1, E P.2) (Curves.untwist Q)).1.
Proof. by rewrite untwist_mc. Qed.

Lemma e_prod_final P1 Q1 P2 Q2 P3 Q3 P4 Q4 :
  e_prod_one t [:: (P1, Q1); (P2, Q2); (P3, Q3); (P4, Q4)] =
    (final o12 (1 * miller o12 (lift1 t P1) (untwist t Q1) * miller o12 (lift1 t P2) (untwist t Q2) *
                miller o12 (lift1 t P3) (untwist t Q3) * miller o12 (lift1 t P4) (untwist t Q4)) == 1).
Proof. by []. Qed.

(** If the end is -psi(B) and the constants' factors agree with e(alpha, beta) e(L, gamma) after h, then B is in
    G2 and e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta), e(A, B) <> 0. *)
Theorem core_sound (A C : F * F) B Dl sB sD vs ac atau al be L ga :
  on_curve (4%:R : F) A -> on_curve (4%:R : F) C -> on_curve b2 B -> on_curve b2 Dl ->
  Steps.kinds sB = STEPS -> Steps.steps_ok B B sB -> Steps.kinds sD = STEPS -> Steps.steps_ok Dl Dl sD ->
  Some (Steps.last_pt B sB) = neg (Math.G2.psio (Some B)) ->
  size vs = size STEPS -> all (fun v => v != 0) vs ->
  let cp := C12 ac + w12 in
  let X := drun cp (A.1, - A.2) C B Dl sB sD vs * Fr cp * (C12 atau + w12) in
  conj X = X ->
  (vrun vs * (C12 atau + w12)) ^+ h =
    (miller o12 (lift1 t al) (untwist t be) * miller o12 (lift1 t L) (untwist t ga)) ^+ h ->
  [/\ bmul Math.G2.RP' (Some B) = None, e t (Some A) (Some B) != 0 &
      e t (Some A) (Some B) = e t al be * e t L ga * e t (Some C) (Some Dl)].
Proof.
  move=> HA HC HB HD kB oB kD oD He Sv Nv cp X HX HK.
  have HG : bmul Math.G2.RP' (Some B) = None.
  { rewrite (bmul_mulp Math.Constants.two2_neq0 Math.GroupOrders.three2_neq0 Math.Constants.b2_neq0 Math.G2.RP' (HB : oc b2 (Some B))). exact: Steps.steps_g2 HB kB oB He. }
  have NA : (A.1, - A.2).2 != 0 by rewrite oppr_eq0; exact: no_2tors1.
  have H1 := core_miller NA (no_2tors1 HC) HB HD kB oB kD oD Sv Nv HX HK.
  have Ef (m1 m2 m3 m4 : F12) : (m1 * m4 * (m2 * m3)) ^+ h = 1 -> final o12 (1 * m1 * m2 * m3 * m4) == 1.
  { move=> Hm. have -> : 1 * m1 * m2 * m3 * m4 = m1 * m4 * (m2 * m3).
    { by rewrite (mul1r m1) -(mulrA m1 m2 m3) mulrAC. }
    by rewrite final_mc exprVn Hm invr1. }
  have H2 : e_prod_one t [:: (gneg (op t) (Some A), Some B); (al, be); (L, ga); (Some C, Some Dl)] = true.
  { apply: (etrans (e_prod_final _ _ _ _ _ _ _ _)). apply: Ef.
    by rewrite (miller_mloop (A.1, - A.2) B) (miller_mloop C Dl). }
  rewrite Equation.e_prod_neg in H2. case/andP: H2 => N /eqP H2. by split.
Qed.

(** * The spec's Miller loop is the product of the program's scaled lines (B8, the part that does not read
    Relations.v)

    New.  [Spec/BLS12381.v]'s loop runs on E(F_p12): P lifted, B untwisted, F_p12 slopes, the line l_{T,R}(P).  The
    program runs on E'(F_p2) with the slopes as hints and multiplies the lines times w^3 ([sline]: yP w^3 +
    c3 xP w^2 + c4, c3 = -l, c4 = l xT - yT; [Math/Lines.v]).  [pmiller] is that product along a run of steps
    ([Algebra/Steps.v]'s [step]: kind, slope, next point): f^2 l at a doubling, f l at an addition, from f = 1.

    [miller_link]: if the run's relations hold ([steps_ok], over [STEPS]), then [pmiller] is the spec's Miller value
    times w^(3c), c = [wc STEPS 0] (2c + 1 at a doubling, c + 1 at an addition), and the spec's last point is the
    untwisted last point of the run.  At each step the spec takes the program's case: the tangent (T's y <> 0, no
    2-torsion on E') or the chord (T <> B, [Math/GroupOrders.v]'s [additions_avoid_q]), as in [Steps.loop_inv].
    The exponent c is a nat term, never computed: [Sound.v] needs only that it is the same for every pair, so the
    four pairs' factors make (w^6)^(2c), in F_p6. *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly qpoly qfpoly.
From mathcomp Require Import zmodp finalg ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Math.Lines Spec.BLS12381 Spec.Instance.
From BLS12381 Require Math.Constants Math.Frobenius Math.GroupOrders Math.G2 Algebra.Steps.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation o12 := (mc_ops F12).
Local Notation H2n := Math.Constants.two2_neq0.
Local Notation H3n := Math.GroupOrders.three2_neq0.
Local Notation Hbn := Math.Constants.b2_neq0.

(** ** The program's product *)
Definition sline (P : F * F) (T : F2 * F2) (l : F2) : F12 :=
  E P.2 * w12 ^+ 3 + emb (- l) * E P.1 * w12 ^+ 2 + emb (l * T.1 - T.2).

Definition pstep (P : F * F) (st : F12 * (F2 * F2)) (s : Steps.step) : F12 * (F2 * F2) :=
  let: (kd, l, T') := s in
  match kd with
  | Base.Params.KD => (st.1 ^+ 2 * sline P st.2 l, T')
  | Base.Params.KA => (st.1 * sline P st.2 l, T')
  end.

Definition pmiller (P : F * F) (B : F2 * F2) (ss : seq Steps.step) : F12 := (foldl (pstep P) (1, B) ss).1.

(** The power of w^3 the scaled lines add up to. *)
Fixpoint wc (ks : list Base.Params.kind) (c : nat) : nat :=
  match ks with
  | nil => c
  | Base.Params.KD :: ks' => wc ks' c.*2.+1
  | Base.Params.KA :: ks' => wc ks' c.+1
  end.

(** ** Facts on the untwisted points *)

(* Do not [case] an equation of two [Some]s of F_p2 points: injection normalises the terms.  Project with
   [f_equal] instead (as [Frobenius.untwist_inj]). *)
Lemma two12_neq0 : (2%:R : F12) != 0.
Proof. by rewrite -(rmorph_nat emb) fmorph_eq0 H2n. Qed.

Lemma emb_inj : injective emb.
Proof. exact: (fmorph_inj (emb : {rmorphism F2 -> F12})). Qed.

Lemma untwist_y (T : F2 * F2) : T.2 != 0 -> (Curves.untwist T).2 != 0.
Proof.
  move=> Hy. rewrite /Curves.untwist /scale /fmap2. cbn [fst snd].
  rewrite mulf_neq0 ?expf_neq0 ?w12_inv_neq0 //. by rewrite fmorph_eq0.
Qed.

Lemma untwist_x (T B : F2 * F2) : T.1 != B.1 -> (Curves.untwist T).1 != (Curves.untwist B).1.
Proof.
  move=> Hx. rewrite /Curves.untwist /scale /fmap2. cbn [fst snd].
  apply/eqP => /(mulIf (expf_neq0 2 w12_inv_neq0)) /emb_inj E. by rewrite E eqxx in Hx.
Qed.

(** The doubling's relation fixes l = dbl_l T; the addition's gives T.1 <> B.1 and l = add_l T B. *)
Lemma dbl_slope (T : F2 * F2) l : T.2 != 0 -> Steps.dbl_rel T l = 0 -> l = dbl_l T.
Proof.
  case: T => x y Hy Hr.
  have Hd : 2%:R * y != 0 by rewrite mulf_neq0 ?H2n.
  rewrite /dbl_l. apply: (mulIf Hd). rewrite (divfK Hd). cbn [fst snd].
  have E : 2%:R * (l * y) = 3%:R * (x * x) by apply/eqP; rewrite -subr_eq0; apply/eqP; exact: Hr.
  rewrite expr2 -E. ring.
Qed.

Lemma add_xneq (B T : F2 * F2) l : T <> B -> Steps.add_rel B T l = 0 -> T.1 != B.1.
Proof.
  case: T => x y; case: B => xb yb Hne Hr. cbn [fst snd].
  apply/eqP => Ex. apply: Hne. rewrite Ex. move: Hr. rewrite /Steps.add_rel. cbn [fst snd].
  rewrite Ex subrr mulr0 sub0r => /eqP. rewrite oppr_eq0 subr_eq0 => /eqP ->. by [].
Qed.

Lemma add_slope (B T : F2 * F2) l : T.1 != B.1 -> Steps.add_rel B T l = 0 -> l = add_l T B.
Proof. move=> Hx Hr. exact: (iffLR (@slope_add_iff F2 T B l Hx) Hr). Qed.

Lemma add_TT (T : F2 * F2) : T.2 != 0 -> add (Some T) (Some T) = Some (aff_dbl T).
Proof. move=> Hy. by rewrite /add eqxx [T.2 == - T.2]eq_sym (neg_neq H2n Hy). Qed.

Lemma add_TT12 (U : F12 * F12) : U.2 != 0 -> add (Some U) (Some U) = Some (aff_dbl U).
Proof. move=> Hy. by rewrite /add eqxx [U.2 == - U.2]eq_sym (neg_neq two12_neq0 Hy). Qed.

Lemma add_TB (K : fieldType) (T B : K * K) : T.1 != B.1 -> add (Some T) (Some B) = Some (aff_add T B).
Proof. move=> Hx. by rewrite /add (negbTE Hx). Qed.

(** ** The powers of w, in any commutative ring, with the symbolic powers as atoms for ring *)
Lemma wpow_dbl (R : comNzRingType) (fs l w : R) c :
  (fs * w ^+ (3 * c)) ^+ 2 * (l * w ^+ 3) = fs ^+ 2 * l * w ^+ (3 * c.*2.+1).
Proof.
  have -> : (3 * c.*2.+1 = (3 * c) * 2 + 3)%N by rewrite mulnSr -muln2 mulnA.
  rewrite exprD (exprM w (3 * c) 2).
  have R2 (a b : R) : (fs * a) ^+ 2 * (l * b) = fs ^+ 2 * l * (a ^+ 2 * b) by ring.
  exact: R2.
Qed.

Lemma wpow_add (R : comNzRingType) (fs l w : R) c : (fs * w ^+ (3 * c)) * (l * w ^+ 3) = fs * l * w ^+ (3 * c.+1).
Proof.
  rewrite mulnS addnC exprD.
  have R2 (a b : R) : (fs * a) * (l * b) = fs * l * (a * b) by ring.
  exact: R2.
Qed.

(** ** One step of each loop *)
Section Steps.
Variables (P : F * F) (B : F2 * F2).
Local Notation PE := (E P.1, E P.2).
Local Notation V := (Curves.untwist B).

Lemma spec_dbl (T : F2 * F2) l fs : T.2 != 0 -> Steps.dbl_rel T l = 0 ->
  mstep o12 PE V (fs, Some (Curves.untwist T)) Base.Params.KD =
  (fs ^+ 2 * line_at (Curves.untwist T) (dbl_l (Curves.untwist T)) PE, Some (Curves.untwist (Steps.dbl_next T l))).
Proof.
  move=> Hy Hr. rewrite /mstep. have Uy := untwist_y Hy.
  have Ea : add (Some T) (Some T) = Some (Steps.dbl_next T l) := Steps.step_dbl H2n Hy Hr.
  rewrite (add_TT Hy) in Ea.
  have Ea' : aff_dbl T = Steps.dbl_next T l := f_equal (fun o => if o is Some x then x else T) Ea.
  rewrite gadd_mc (add_TT12 Uy) -untwist_dbl Ea' gline_mc eqxx [_ == - _]eq_sym (neg_neq two12_neq0 Uy).
  by rewrite sq_mc.
Qed.

Lemma spec_add (T : F2 * F2) l fs : T <> B -> Steps.add_rel B T l = 0 ->
  mstep o12 PE V (fs, Some (Curves.untwist T)) Base.Params.KA =
  (fs * line_at (Curves.untwist T) (add_l (Curves.untwist T) V) PE, Some (Curves.untwist (Steps.add_next B T l))).
Proof.
  move=> HTB Hr. rewrite /mstep. have Hx := add_xneq HTB Hr. have Ux := untwist_x Hx.
  have Ea : add (Some T) (Some B) = Some (Steps.add_next B T l) := Steps.step_add HTB Hr.
  rewrite (add_TB Hx) in Ea.
  have Ea' : aff_add T B = Steps.add_next B T l := f_equal (fun o => if o is Some x then x else T) Ea.
  by rewrite gadd_mc (add_TB Ux) -untwist_add Ea' gline_mc (negbTE Ux).
Qed.
End Steps.

(** ** The loops agree *)
Theorem link P B : on_curve b2 B -> forall ss k T fs fp c,
  Some T = bmul k (Some B) -> Steps.steps_ok B T ss ->
  (forall j, List.In j (Math.GroupOrders.adds k (Steps.kinds ss)) -> bmul j (Some B) <> Some B) ->
  fp = fs * w12 ^+ (3 * c) ->
  (foldl (pstep P) (fp, T) ss).1 =
    (fold_left (mstep o12 (E P.1, E P.2) (Curves.untwist B)) (Steps.kinds ss) (fs, Some (Curves.untwist T))).1 *
    w12 ^+ (3 * wc (Steps.kinds ss) c) /\
  (fold_left (mstep o12 (E P.1, E P.2) (Curves.untwist B)) (Steps.kinds ss) (fs, Some (Curves.untwist T))).2 =
    Some (Curves.untwist (Steps.last_pt T ss)).
Proof.
  move=> HB. elim=> [|[[kd l] T'] ss IH] k T fs fp c ET Hss Hadd Ef; first by rewrite Ef.
  rewrite Steps.last_cons Steps.kinds_cons. cbn [fst snd fold_left foldl wc].
  move: Hss Hadd. cbn [fst snd]. case=> Hs Hss Hadd.
  have HT : on_curve b2 T by have := Steps.oc_bmul k (HB : oc b2 (Some B)); rewrite -ET.
  case: kd Hs Hss Hadd => [] [Hr ET'] Hss Hadd; rewrite ET' in Hss *.
  - (* doubling *)
    cbn [Math.GroupOrders.adds Math.GroupOrders.kend] in Hadd.
    have Hy : T.2 != 0.
    { case: T HT {ET Hr ET' Hss} => x y HT. apply/eqP => H0. apply: (Steps.no_2tors (x := x)).
      by rewrite -H0. }
    rewrite (spec_dbl P B fs Hy Hr). cbn [pstep fst snd wc].
    apply: (IH (xO k)) Hss Hadd _.
    + have -> : bmul (xO k) (Some B) = add (bmul k (Some B)) (bmul k (Some B)) by [].
      by rewrite -ET (Steps.step_dbl H2n Hy Hr).
    + rewrite Ef (dbl_slope Hy Hr).
      have -> : sline P T (dbl_l T) =
        line_at (Curves.untwist T) (dbl_l (Curves.untwist T)) (E P.1, E P.2) * w12 ^+ 3
        by rewrite /sline line_tangent.
      exact: wpow_dbl.
  - (* addition *)
    cbn [Math.GroupOrders.adds Math.GroupOrders.kend] in Hadd.
    have HTB : T <> B.
    { move=> E'. apply: (Hadd k (or_introl erefl)). by rewrite -ET E'. }
    have Hx := add_xneq HTB Hr.
    rewrite (spec_add P fs HTB Hr). cbn [pstep fst snd wc].
    apply: (IH (Pos.succ k)) Hss _ _.
    + by rewrite (Steps.bmul_succ k (HB : oc b2 (Some B))) -ET (Steps.step_add HTB Hr).
    + move=> j Hj. apply: Hadd. by right.
    + rewrite Ef (add_slope Hx Hr).
      have -> : sline P T (add_l T B) =
        line_at (Curves.untwist T) (add_l (Curves.untwist T) (Curves.untwist B)) (E P.1, E P.2) * w12 ^+ 3
        by rewrite /sline line_chord.
      exact: wpow_add.
Qed.

(** The program's product along a run of [STEPS] from B is the spec's Miller value times w^(3c), with the same
    c = [wc STEPS 0] for every pair, and the spec's loop ends at the untwisted end of the run. *)
Theorem miller_link P B ss : on_curve b2 B -> Steps.kinds ss = STEPS -> Steps.steps_ok B B ss ->
  pmiller P B ss = (mloop o12 (E P.1, E P.2) (Curves.untwist B)).1 * w12 ^+ (3 * wc STEPS 0) /\
  (mloop o12 (E P.1, E P.2) (Curves.untwist B)).2 = Some (Curves.untwist (Steps.last_pt B ss)).
Proof.
  move=> HB Hk Hs. rewrite /pmiller /mloop -Hk.
  have H := @link P B HB ss 1 B 1 1 0 erefl Hs.
  have Hadd : forall j, List.In j (Math.GroupOrders.adds 1 (Steps.kinds ss)) -> bmul j (Some B) <> Some B.
  { rewrite Hk Math.GroupOrders.ADD_KS_eq => j Hj. apply: Steps.bmul_neq HB _.
    exact: Math.GroupOrders.additions_avoid_q. }
  case: (H Hadd); first by rewrite mul1r.
  move=> H1 H2. by split.
Qed.

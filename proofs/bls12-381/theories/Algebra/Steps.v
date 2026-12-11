(** * The loop's steps are E''s group law; its end puts B in G2 (B8, the part that does not read Relations.v)

    New (BN254's M6b has no proof to copy).  [pairing.relations]: a doubling of T = (x, y) with slope l has the
    relation 2 l y - 3 x^2 = 0 ([dbl_rel]) and the next point (l^2 - 2x, (l x - y) - l x2) ([dbl_next]); an
    addition of B = (xq, yq) has l (xq - x) - (yq - y) = 0 ([add_rel]) and (l^2 - x - xq, (l x - y) - l x2)
    ([add_next]).  For any field: if y <> 0, the doubling's relation fixes l and the next point is T + T
    ([step_dbl]); if T <> B, the addition's relation forces x <> xq (x = xq would give y = yq), fixes l, and the
    next point is T + B ([step_add]).

    On E'(F_p2): no point has y = 0 ([no_2tors]: it would have order 2, and #E' = h2 r is odd), and [k] B <> B
    when gcd(k - 1, h2 r) = 1 ([bmul_neq]: B's order would divide k - 1 and #E').  So the loop's scalar k
    ([Math/GroupOrders.v]'s [adds], [kend]: 1, then 2k at a doubling, k + 1 at an addition) keeps T = [k] B
    ([loop_inv], with [bmul]'s binary form), and with [additions_avoid_q] a run of [STEPS] whose relations hold
    ends at [|x|] B ([loop_end]).  If that end is -psi(B) (the end relations), [r] B = O ([steps_g2], with
    [Math/G2.v]'s [g2_member]).  B8 links these relations to [Relations.v]'s once S1 is merged. *)

From Stdlib Require Import ZArith Lia PArith.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div prime ssralg.
From mathcomp Require Import fingroup cyclic poly qpoly qfpoly zmodp finalg ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Curves Math.Frobenius.
From BLS12381 Require Math.Constants Math.GroupOrders Math.G2.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.

(** ** One step, over any field *)
Section Step.
Variable K : fieldType.
Hypothesis H2 : (2%:R : K) != 0.

Definition dbl_rel (T : K * K) (l : K) : K := 2%:R * (l * T.2) - 3%:R * (T.1 * T.1).
Definition dbl_next (T : K * K) (l : K) : K * K :=
  (l * l - 2%:R * T.1, (l * T.1 - T.2) - l * (l * l - 2%:R * T.1)).
Definition add_rel (B T : K * K) (l : K) : K := l * (B.1 - T.1) - (B.2 - T.2).
Definition add_next (B T : K * K) (l : K) : K * K :=
  (l * l - T.1 - B.1, (l * T.1 - T.2) - l * (l * l - T.1 - B.1)).

Theorem step_dbl T l : T.2 != 0 -> dbl_rel T l = 0 -> add (Some T) (Some T) = Some (dbl_next T l).
Proof.
  case: T => x y Hy Hr.
  have Hd : 2%:R * y != 0 by rewrite mulf_neq0.
  have El : l = dbl_l (x, y).
  { rewrite /dbl_l. apply: (mulIf Hd). rewrite (divfK Hd).
    have E : 2%:R * (l * y) = 3%:R * (x * x) by apply/eqP; rewrite -subr_eq0; apply/eqP; exact: Hr.
    rewrite expr2 -E. ring. }
  rewrite /add. cbn [fst snd]. rewrite eqxx [y == - y]eq_sym (neg_neq H2 Hy).
  congr Some. rewrite /aff_dbl /dbl_next /dbl_x. cbn [fst snd]. rewrite -El.
  congr (_, _); ring.
Qed.

Theorem step_add B T l : T <> B -> add_rel B T l = 0 -> add (Some T) (Some B) = Some (add_next B T l).
Proof.
  case: T => x y; case: B => xb yb Hne Hr.
  have Hx : x != xb.
  { apply/eqP => Ex. apply: Hne. rewrite Ex. move: Hr. rewrite /add_rel. cbn [fst snd].
    rewrite Ex subrr mulr0 sub0r => /eqP. rewrite oppr_eq0 subr_eq0 => /eqP ->. by []. }
  rewrite /add. cbn [fst snd]. rewrite (negbTE Hx). congr Some.
  have El : l = add_l (x, y) (xb, yb) := iffLR (@slope_add_iff K (x, y) (xb, yb) l Hx) Hr.
  rewrite /aff_add /add_next /add_x. cbn [fst snd]. rewrite -El.
  congr (_, _); ring.
Qed.
End Step.

(** ** On E'(F_p2) *)
Local Notation H2n := Math.Constants.two2_neq0.
Local Notation H3n := Math.GroupOrders.three2_neq0.
Local Notation Hbn := Math.Constants.b2_neq0.

Lemma oc_mulp' n P : oc b2 P -> oc b2 (mulp n P).
Proof.
  move=> HP. elim: n => [|n IH]; first by [].
  have E : mulp n.+1 P = add P (mulp n P) by []. rewrite E. exact: (@oc_add _ b2 H2n _ _ HP IH).
Qed.

Lemma oc_bmul k P : oc b2 P -> oc b2 (bmul k P).
Proof. move=> HP. rewrite (bmul_mulp H2n H3n Hbn k HP). exact: oc_mulp'. Qed.

Lemma bmul_succ k P : oc b2 P -> bmul (Pos.succ k) P = add (bmul k P) P.
Proof.
  move=> HP.
  have Hm : oc b2 (mulp (Pos.to_nat k) P) by exact: oc_mulp'.
  have E : mulp (Pos.to_nat k).+1 P = add P (mulp (Pos.to_nat k) P) by [].
  rewrite (bmul_mulp H2n H3n Hbn (Pos.succ k) HP) (bmul_mulp H2n H3n Hbn k HP) Pos2Nat.inj_succ E.
  exact: (addC HP Hm).
Qed.

Lemma dvd_Z d n : (d %| n)%N -> (Z.of_nat d | Z.of_nat n)%Z.
Proof. move=> /dvdnP [m ->]. exists (Z.of_nat m). exact: Math.GroupOrders.Z_of_nat_muln. Qed.

(** No point of E' has y = 0: it would have order 2, and #E' is odd. *)
Lemma no_2tors x : ~ on_curve b2 (x, 0).
Proof.
  move=> Hc. pose P := Some (x, 0 : F2).
  have HPo : oc b2 P := Hc. have HP : ocb b2 P by apply/ocP.
  have H2P : mulp 2 P = None.
  { have -> : mulp 2 P = if x == x then (if (0 : F2) == - 0 then None else Some (aff_dbl (x, 0)))
      else Some (aff_add (x, 0) (x, 0)) by [].
    by rewrite eqxx oppr0 eqxx. }
  have Hord := order_prime H2n H3n Hbn HP (l := 2) isT ltac:(discriminate) H2P.
  have Hd := order_dvd_card H2n H3n Hbn (exist _ P HP). rewrite Hord in Hd.
  case/dvdnP: Hd => m Em.
  have := Math.GroupOrders.card_E'_odd. rewrite -Math.GroupOrders.card_E' Em.
  by rewrite Math.GroupOrders.Z_of_nat_muln Z.odd_mul andbF.
Qed.

(** [k] B = B makes B's order divide k - 1 and #E' = h2 r; so if they are coprime, B = O. *)
Lemma bmul_neq B k : on_curve b2 B -> Z.gcd (Zpos k - 1) (Math.GroupOrders.H2 * r) = 1%Z ->
  bmul k (Some B) <> Some B.
Proof.
  move=> HB Hg E. pose P := Some B. have HPo : oc b2 P := HB. have HP : ocb b2 P by apply/ocP.
  rewrite (bmul_mulp H2n H3n Hbn k HPo) in E.
  case: (Pos2Nat.is_succ k) => n En. rewrite En in E.
  have E' : add P (mulp n P) = P := E.
  have Hm : oc b2 (mulp n P) by exact: oc_mulp'.
  have Hn : mulp n P = None := add_idr H2n H3n Hbn HPo Hm E'.
  have Hdc := order_dvd_card H2n H3n Hbn (exist _ P HP).
  set d := (X in (X %| _)%N) in Hdc.
  have Hdn : (d %| n)%N.
  { rewrite /d order_dvdn (exp1P H2n H3n Hbn HP). by apply/eqP. }
  have Zn : Z.of_nat n = (Zpos k - 1)%Z.
  { have := f_equal Z.of_nat En. rewrite positive_nat_Z Nat2Z.inj_succ. lia. }
  have D1 := dvd_Z Hdn. rewrite Zn in D1.
  have D2 := dvd_Z Hdc. rewrite Math.GroupOrders.card_E' in D2.
  have D := Z.gcd_greatest _ _ _ D1 D2. rewrite Hg in D.
  have Hd1 := Z.divide_1_r_nonneg _ (Nat2Z.is_nonneg _) D.
  have d1 : d = 1%N by apply: Nat2Z.inj; rewrite Hd1.
  have : mulp 1 P = None.
  { apply/eqP. rewrite -(exp1P H2n H3n Hbn HP) -order_dvdn. by rewrite -/d d1. }
  by [].
Qed.

(** ** The loop *)
Definition step : Type := (Base.Params.kind * F2 * (F2 * F2))%type.

Definition step_ok (B T : F2 * F2) (s : step) : Prop :=
  let: (kd, l, T') := s in
  match kd with
  | Base.Params.KD => dbl_rel T l = 0 /\ T' = dbl_next T l
  | Base.Params.KA => add_rel B T l = 0 /\ T' = add_next B T l
  end.

Fixpoint steps_ok (B T : F2 * F2) (ss : seq step) : Prop :=
  match ss with
  | [::] => True
  | s :: ss' => step_ok B T s /\ steps_ok B s.2 ss'
  end.

Definition kinds (ss : seq step) : list Base.Params.kind := map (fun s : step => s.1.1) ss.
Definition last_pt (T : F2 * F2) (ss : seq step) : F2 * F2 := last T (map (fun s : step => s.2) ss).

Lemma last_cons T s ss : last_pt T (s :: ss) = last_pt s.2 ss. Proof. by []. Qed.
Lemma kinds_cons s ss : kinds (s :: ss) = s.1.1 :: kinds ss. Proof. by []. Qed.

Theorem loop_inv B : on_curve b2 B -> forall ss k T, Some T = bmul k (Some B) -> steps_ok B T ss ->
  (forall j, List.In j (Math.GroupOrders.adds k (kinds ss)) -> bmul j (Some B) <> Some B) ->
  Some (last_pt T ss) = bmul (Math.GroupOrders.kend k (kinds ss)) (Some B).
Proof.
  move=> HB. elim=> [|[[kd l] T'] ss IH] k T ET; first by [].
  rewrite last_cons kinds_cons. cbn [fst snd]. case=> Hs Hss Hadd.
  have HT : on_curve b2 T by have := oc_bmul k (HB : oc b2 (Some B)); rewrite -ET.
  case: kd Hs Hss Hadd => [] [Hr ET'] Hss Hadd.
  - (* doubling *)
    cbn [fst snd Math.GroupOrders.adds Math.GroupOrders.kend] in Hss. cbn [fst snd Math.GroupOrders.adds Math.GroupOrders.kend] in Hadd. cbn [fst snd Math.GroupOrders.adds Math.GroupOrders.kend].
    rewrite ET' in Hss. rewrite ET'.
    have Hy : T.2 != 0.
    { case: T HT {ET Hr ET' Hss} => x y HT. apply/eqP => H0. apply: (no_2tors (x := x)).
      by rewrite -H0. }
    apply: IH Hss Hadd. have -> : bmul (xO k) (Some B) = add (bmul k (Some B)) (bmul k (Some B)) by [].
    by rewrite -ET (step_dbl H2n Hy Hr).
  - (* addition *)
    cbn [fst snd Math.GroupOrders.adds Math.GroupOrders.kend] in Hss. cbn [fst snd Math.GroupOrders.adds Math.GroupOrders.kend] in Hadd. cbn [fst snd Math.GroupOrders.adds Math.GroupOrders.kend].
    rewrite ET' in Hss. rewrite ET'.
    have HTB : T <> B.
    { move=> E. apply: (Hadd k (or_introl erefl)). by rewrite -ET E. }
    apply: IH Hss _.
    + by rewrite (bmul_succ k (HB : oc b2 (Some B))) -ET (step_add HTB Hr).
    + move=> j Hj. apply: Hadd. by right.
Qed.

(** A run of [STEPS] whose relations hold ends at [|x|] B. *)
Theorem loop_end B ss : on_curve b2 B -> kinds ss = STEPS -> steps_ok B B ss ->
  Some (last_pt B ss) = mulp (Pos.to_nat Math.G2.XP) (Some B).
Proof.
  move=> HB Hk Hs.
  have H := @loop_inv B HB ss 1 B erefl Hs.
  rewrite Hk Math.GroupOrders.ADD_KS_eq in H.
  have Ek : Math.GroupOrders.kend 1 STEPS = Math.G2.XP by vm_compute; reflexivity.
  rewrite Ek (bmul_mulp H2n H3n Hbn _ (HB : oc b2 (Some B))) in H. apply: H.
  move=> j Hj. apply: bmul_neq HB _. exact: Math.GroupOrders.additions_avoid_q.
Qed.

(** If the end is -psi(B), B is in G2. *)
Theorem steps_g2 B ss : on_curve b2 B -> kinds ss = STEPS -> steps_ok B B ss ->
  Some (last_pt B ss) = neg (Math.G2.psio (Some B)) -> mulp (Pos.to_nat Math.G2.RP') (Some B) = None.
Proof.
  move=> HB Hk Hs He. apply: (Math.G2.g2_member (HB : oc b2 (Some B))).
  by rewrite -(loop_end HB Hk Hs).
Qed.

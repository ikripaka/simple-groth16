(** * The degree of the program's combination S: at most 158 (B8-rc2)

    New.  [Relations.deg_ring] computes degrees (of the even and of the odd part) the way the generator does
    ([pairing.DegRing], [_shape]).  [dbound q d]: q's even coefficients vanish above d.1, its odd ones above d.2.
    [degB] is [deg_ring] with [rconj_sub] read as a subtraction (over [poly_ring] it is one; [deg_ring]'s
    (NEG, odd) also uses that the last relation's two sides are conjugate, which the bound does not need).

    1. Polynomials against degrees ([deg_relations], by [ParamRel.relations_rel]): if the witness's lists have at
       most 6 coefficients (a_c, a_tau, the windows' a) and 12 (the committed f), each polynomial relation is
       bounded by its [degB] relation.
    2. Degrees against degrees ([degB_shape]): the [degB] relations depend on the values only through the number
       of window factors at each step (and a_c's length), so they are those of [vshape], computed.
    3. With the generator's window plan for this key ([WIN_PLAN]: [pairing.window_plan(1)]) their largest degree
       is 158 ([dmax_plan]), so S has at most 159 coefficients ([deg_S_prog]) and S - Q M at most
       max(159, size Q + 12) ([deg_SQM]). *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq div choice fintype bigop ssralg poly zmodp.
From BLS12381 Require Import Base.Params Math.Fields Algebra.Param Algebra.ParamRel Algebra.RootCount2 Algebra.RootProg.
From BLS12381 Require Math.Flat Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rfull, rconj_full, rconj_sub, values, vP, vB,
  vC, vac, vlam, vf, vwin, vtau).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation NEG := Relations.NEG.

(** ** Degree bounds on polynomials *)

Definition dbound (q : {poly F}) (d : Z * Z) : Prop :=
  forall i, q`_i != 0 -> (Z.of_nat i <= (if odd i then d.2 else d.1))%Z.

Lemma coef_size (q : {poly F}) i : q`_i != 0 -> (i < size q)%N.
Proof. move=> Hq. rewrite ltnNge. apply/negP => /leq_sizeP H. by rewrite (H i) ?eqxx in Hq. Qed.

Lemma db_add p q d e : dbound p d -> dbound q e -> dbound (p + q) (Z.max d.1 e.1, Z.max d.2 e.2).
Proof.
  move=> Hp Hq i. rewrite coefD. case: (boolP (p`_i == 0)) => [/eqP -> | /Hp Hi]; rewrite ?add0r.
  - move=> /Hq. case: (odd i) => /=; lia.
  - move=> _. move: Hi. case: (odd i) => /=; lia.
Qed.

Lemma db_opp p d : dbound p d -> dbound (- p) d.
Proof. move=> Hp i. rewrite coefN oppr_eq0. exact: Hp. Qed.

Lemma db_sub p q d e : dbound p d -> dbound q e -> dbound (p - q) (Z.max d.1 e.1, Z.max d.2 e.2).
Proof. move=> Hp Hq. apply: db_add => //. exact: db_opp. Qed.

Lemma db_mul p q d e : dbound p d -> dbound q e ->
  dbound (p * q) (Z.max (d.1 + e.1) (d.2 + e.2), Z.max (d.1 + e.2) (d.2 + e.1)).
Proof.
  move=> Hp Hq i. rewrite coefM /= => Hne.
  case: (Z_le_gt_dec (Z.of_nat i)
          (if odd i then Z.max (d.1 + e.2) (d.2 + e.1) else Z.max (d.1 + e.1) (d.2 + e.2))) => // Hgt. exfalso.
  move/negP: Hne; apply. apply/eqP. apply: big1 => j _.
  case: (boolP (p`_j == 0)) => [/eqP -> | /Hp Hj]; first by rewrite mul0r.
  case: (boolP (q`_(i - j) == 0)) => [/eqP -> | /Hq Hk]; first by rewrite mulr0.
  exfalso. have Hji : (j <= i)%N by rewrite -ltnS ltn_ord.
  have Ei : i = (j + (i - j))%N by rewrite subnKC.
  have Hodd : odd i = odd j (+) odd (i - j) by rewrite {1}Ei oddD.
  have EZ : Z.of_nat i = (Z.of_nat j + Z.of_nat (i - j))%Z by rewrite {1}Ei Nat2Z.inj_add.
  move: Hj Hk Hgt. rewrite Hodd EZ. case: (odd j); case: (odd (i - j)) => /=; lia.
Qed.

Lemma db_C c : dbound c%:P (0%Z, NEG).
Proof. move=> i. rewrite coefC. case: (i =P 0%N) => [-> | _] /=; first by move=> _; lia. by rewrite ?eqxx. Qed.

Lemma db_X : dbound 'X (NEG, 1%Z).
Proof. move=> i. rewrite coefX. case: (i =P 1%N) => [-> | _] /=; first by move=> _; lia. by rewrite ?eqxx. Qed.

(** At most 12 coefficients: even ones up to 10, odd ones up to 11. *)
Lemma db_size12 (q : {poly F}) : (size q <= 12)%N -> dbound q (10%Z, 11%Z).
Proof.
  move=> Hs i /coef_size Hi. have /leP Hi12 : (i <= 11)%N by rewrite -ltnS; apply: leq_trans Hi Hs.
  case Ho : (odd i) => /=; first by lia.
  have : i <> 11%N by move=> E; rewrite E in Ho. lia.
Qed.

Lemma db_even (a : list Z) : (size a <= 6)%N -> dbound (pphi a \Po 'X^2) (10%Z, NEG).
Proof.
  move=> Ha i. rewrite coef_comp_poly_Xn //. case: ifP => [H2 | _]; last by rewrite eqxx.
  move=> /coef_size Hi. have Hs : (size (pphi a) <= 6)%N by apply: leq_trans (size_Poly _) _; rewrite size_map.
  have Hodd : odd i = false by apply/negbTE; rewrite -dvdn2.
  rewrite Hodd /=. have Hi2 : (i %/ 2 <= 5)%N by rewrite -ltnS; apply: leq_trans Hi Hs.
  have Ei : i = (2 * (i %/ 2))%N by rewrite mulnC divnK.
  have /leP : (i <= 10)%N by rewrite Ei; rewrite -(leq_pmul2l (isT : (0 < 2)%N)) in Hi2.
  lia.
Qed.

Lemma db_full (a : list Z) : (size a <= 12)%N -> dbound (pphi a) (10%Z, 11%Z).
Proof. move=> Ha. apply: db_size12. apply: leq_trans (size_Poly _) _. by rewrite size_map. Qed.

Lemma db_conj_full (a : list Z) : (size a <= 12)%N -> dbound (pphi a \Po - 'X) (10%Z, 11%Z).
Proof.
  move=> Ha. apply: db_size12. rewrite size_comp_poly2 ?size_polyN ?size_polyX //.
  apply: leq_trans (size_Poly _) _. by rewrite size_map.
Qed.

(** ** [deg_ring], with [rconj_sub] a subtraction *)

Definition degB : ring_ops := {|
  carrier := Z * Z;
  radd a b := (Z.max a.1 b.1, Z.max a.2 b.2);
  rsub a b := (Z.max a.1 b.1, Z.max a.2 b.2);
  rmul a b := (Z.max (a.1 + b.1) (a.2 + b.2), Z.max (a.1 + b.2) (a.2 + b.1));
  rk _ := (0%Z, NEG); rX := (NEG, 1%Z);
  reven _ := (10%Z, NEG); rfull _ := (10%Z, 11%Z); rconj_full _ := (10%Z, 11%Z);
  rconj_sub a b := (Z.max a.1 b.1, Z.max a.2 b.2) |}.

Definition Ktrue (_ _ : Z) : Prop := True.
Definition Le6 (a _ : list Z) : Prop := (size a <= 6)%N.
Definition Lf12 (a _ : list Z) : Prop := (size a <= 12)%N.

Lemma poly_deg_rrel : @rrel poly_ring degB dbound Ktrue Le6 Lf12.
Proof.
  split=> /=.
  - by move=> a b a' b'; apply: db_add.
  - by move=> a b a' b'; apply: db_sub.
  - by move=> a b a' b'; apply: db_mul.
  - by move=> c c' _; apply: db_C.
  - exact: db_X.
  - by move=> a a'; apply: db_even.
  - by move=> a a'; apply: db_full.
  - by move=> a a'; apply: db_conj_full.
  - by move=> a b a' b'; apply: db_sub.
Qed.

Lemma F2_diag (P : list Z -> list Z -> Prop) (l : list (list Z)) :
  (forall a, In a l -> P a a) -> Forall2 P l l.
Proof.
  elim: l => [|a l IH] H; first by constructor.
  constructor; first by apply: H; left. apply: IH => b Hb. apply: H. by right.
Qed.

Lemma F2_true (A B : Type) (l1 : list A) (l2 : list B) : length l1 = length l2 -> Forall2 (fun _ _ => True) l1 l2.
Proof. elim: l1 l2 => [|a l1 IH] [|b l2] //= [E]; constructor => //. exact: IH. Qed.

(** The witness's lists: a_c and a_tau of at most 6 coefficients, the windows' a too, the committed f's of 12. *)
Record sizes_ok (v : values) : Prop := SizesOk {
  sz_ac : (size (vac v) <= 6)%N;
  sz_tau : (size (vtau v) <= 6)%N;
  sz_f i : (size (List.nth i (vf v) nil) <= 12)%N;
  sz_win i a : In a (List.nth i (vwin v) nil) -> (size a <= 6)%N }.

Theorem deg_relations v lines commit : sizes_ok v ->
  Forall2 dbound (Relations.relations poly_ring v lines commit) (Relations.relations degB v lines commit).
Proof.
  move=> S. apply: (relations_rel poly_deg_rrel) => //.
  split=> //; try exact: (sz_ac S); try exact: (sz_tau S); try exact: (sz_f S).
  - move=> i. apply: F2_diag => a. exact: sz_win S i a.
  - exact: F2_true.
Qed.

(** ** The degrees depend only on the windows' counts *)

Lemma degB_eq_rrel : @rrel degB degB eq Ktrue (fun _ _ => True) (fun _ _ => True).
Proof. by split=> /= *; subst. Qed.

Lemma F2_eq (A : Type) (l1 l2 : list A) : Forall2 eq l1 l2 -> l1 = l2.
Proof. by elim=> // a b l1' l2' -> _ ->. Qed.

(** Values of the right shape, all numbers 0: [ws] gives the number of window factors at each step. *)
Definition vshape (ws : list nat) : values := {|
  Relations.vP := (0, 0)%Z; Relations.vB := ((0, 0), (0, 0))%Z; Relations.vC := (0, 0)%Z;
  Relations.vac := repeat 0%Z 6; Relations.vlam := nil; Relations.vf := nil;
  Relations.vwin := map (fun n => repeat nil n) ws; Relations.vtau := nil |}.

Lemma nth_shape (l : list (list (list Z))) i :
  List.nth i (map (fun n => repeat (@nil Z) n) (map (@length _) l)) nil = repeat nil (length (List.nth i l nil)).
Proof. elim: l i => [|w l IH] [|i] //=. Qed.

Theorem degB_shape v lines commit : length (vac v) = 6%N ->
  Relations.relations degB v lines commit = Relations.relations degB (vshape (map (@length _) (vwin v))) nil commit.
Proof.
  move=> Hac. apply: F2_eq. apply: (relations_rel degB_eq_rrel) => //.
  split=> //=; try by [].
  - move=> i. rewrite nth_shape. apply: F2_true. by rewrite repeat_length.
  - apply: F2_true. by rewrite Hac.
Qed.

(** ** The generator's window plan, and the largest degree *)

(** [pairing.window_plan(1)]: step -> its number of window factors (1: 8, 8: 7, 18: 7, 63: 3, 65: 3, 67: 3). *)
Definition WIN_PLAN : list nat :=
  map (fun i => match i with 1 => 8 | 8 => 7 | 18 => 7 | 63 => 3 | 65 => 3 | 67 => 3 | _ => 0 end)%nat
      (List.seq 0 68).

Definition dmax (ds : list (Z * Z)) : Z := fold_left (fun m d => Z.max m (Z.max d.1 d.2)) ds NEG.

Lemma dmax_plan : dmax (Relations.relations degB (vshape WIN_PLAN) nil Relations.COMMIT) = 158%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dmax_mono (ds : list (Z * Z)) m : (m <= fold_left (fun m d => Z.max m (Z.max d.1 d.2)) ds m)%Z.
Proof. elim: ds m => [|d' ds IH] m /=; first lia. apply: Z.le_trans (IH _). lia. Qed.

Lemma dmax_ge (ds : list (Z * Z)) d : In d ds -> (Z.max d.1 d.2 <= dmax ds)%Z.
Proof.
  rewrite /dmax. elim: ds NEG => [|d' ds IH] m //= [-> | Hin]; last exact: IH.
  have := @dmax_mono ds (Z.max m (Z.max d.1 d.2)). lia.
Qed.

(** ** The size of S, and of S - Q M *)

Lemma F2_nth (A B : Type) (P : A -> B -> Prop) l1 l2 da db j :
  Forall2 P l1 l2 -> (j < size l1)%N -> P (nth da l1 j) (nth db l2 j) /\ In (nth db l2 j) l2.
Proof.
  move=> F. elim: F j => // a b l1' l2' Hab _ IH [|j] /= Hj; first by split=> //; left.
  have [H1 H2] := IH j Hj. split=> //. by right.
Qed.

Lemma size_combine2_le (Rs : seq {poly F}) es r r2 (m : nat) :
  (forall j, (j < size Rs)%N -> forall i, (m < i)%N -> Rs`_j`_i = 0) -> (size (combine2 Rs es r r2) <= m.+1)%N.
Proof.
  move=> H. apply/leq_sizeP => i Hi. rewrite /combine2 coef_sum big1 // => j _.
  by rewrite coefZ (H j (ltn_ord j) i Hi) mulr0.
Qed.

Theorem deg_S_prog v lines r r2 : sizes_ok v -> length (vac v) = 6%N -> map (@length _) (vwin v) = WIN_PLAN ->
  (size (combine2 (Relations.relations poly_ring v lines Relations.COMMIT)
                  (exps (Relations.parities Relations.COMMIT)) (phi r) (phi r2)) <= 159)%N.
Proof.
  move=> S Hac Hw. apply: size_combine2_le => j Hj i Hi. apply/eqP; apply: contraTT Hi => Hc.
  have F := deg_relations lines Relations.COMMIT S.
  have [Hb Hin] := F2_nth 0 (0%Z, 0%Z) F Hj.
  (* no [//] or [by] from here: [done] would compare the goal with Hd by conversion, and run [dmax] on open
     values (it hangs) *)
  have Hd := dmax_ge Hin. rewrite (degB_shape lines Relations.COMMIT Hac) Hw dmax_plan in Hd.
  have Hle := Hb i Hc. rewrite (degB_shape lines Relations.COMMIT Hac) Hw in Hle.
  rewrite -leqNgt. apply/leP. move: Hle Hd. case: (nth _ _ _) => d1 d2 /=. case: (odd i) => /=; lia.
Qed.

Theorem deg_SQM v lines r r2 (Q : {poly F}) : sizes_ok v -> length (vac v) = 6%N -> map (@length _) (vwin v) = WIN_PLAN ->
  (size (combine2 (Relations.relations poly_ring v lines Relations.COMMIT)
                  (exps (Relations.parities Relations.COMMIT)) (phi r) (phi r2) - Q * Flat.M)%R
     <= maxn 159 (size Q + 12))%N.
Proof.
  move=> Hs Hac Hw. apply: leq_trans (size_polyD _ _) _. rewrite size_polyN geq_max. apply/andP; split.
  - apply: leq_trans (deg_S_prog lines r r2 Hs Hac Hw) _. exact: leq_maxl.
  - apply: leq_trans (size_polyMleq _ _) _. rewrite Flat.size_M (addnS (size Q) 12) succnK. exact: leq_maxr.
Qed.

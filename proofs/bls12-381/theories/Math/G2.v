(** * G2 membership: psi(Q) = [x] Q gives [r] Q = O on E'(F_p2) (B6, D-B-09)

    No BN254 file: BN254's E' was cyclic, and its membership went through a generator and psi's eigenvalues
    ([Math/GroupOrders.v]'s [psi_eigen] there).  BLS12-381's E' is not cyclic (D-B-08), but needs no group order
    at all here.  rho (x, y) = (omega x, y) is an automorphism of E' ([rho] = [scale] by omega^2), with P + rho P
    + rho^2 P = O ([three_rho]: the three points lie on y = const), and psi^2 = -rho ([Math/Frobenius.v]'s
    [psi_psi]).  So if [|x|] Q = -psi(Q), that is psi(Q) = [x] Q: rho Q = -[x^2] Q, rho^2 Q = [x^4] Q, and
    O = Q + rho Q + rho^2 Q = [x^4 - x^2 + 1] Q = [r] Q ([g2_member]).  [endo_order] is the argument for any f, g
    with f f = -g and P + g P + g g P = O. *)

From Stdlib Require Import ZArith Lia PArith.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly qpoly qfpoly.
From mathcomp Require Import zmodp finalg ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Curves Math.Frobenius.
From BLS12381 Require Math.Constants.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** The argument, for any two endomorphisms *)
Section Endo.
Variables (K : fieldType) (b : K).
Hypotheses (H2 : (2%:R : K) != 0) (H3 : (3%:R : K) != 0) (Hb : b != 0).
Local Notation pt := (option (K * K)).
Variables (f g : pt -> pt).
Hypotheses (f0 : f None = None) (f_add : forall P Q, f (add P Q) = add (f P) (f Q))
  (f_neg : forall P, f (neg P) = neg (f P)).
Hypotheses (g0 : g None = None) (g_add : forall P Q, g (add P Q) = add (g P) (g Q))
  (g_neg : forall P, g (neg P) = neg (g P)).
Hypotheses (ffg : forall P, f (f P) = neg (g P)) (three : forall P, oc b P -> add (add P (g P)) (g (g P)) = None).

Lemma mulpS' n (P : pt) : mulp n.+1 P = add P (mulp n P). Proof. by []. Qed.

Lemma oc_mulp n P : oc b P -> oc b (mulp n P).
Proof. move=> HP. elim: n => [|n IH] //. rewrite mulpS'. exact: oc_add. Qed.

Lemma mulp_addn m n P : oc b P -> mulp (m + n) P = add (mulp m P) (mulp n P).
Proof.
  move=> HP. elim: m => [|m IH] //. rewrite addSn !mulpS' IH.
  exact: (addA H2 H3 Hb HP (oc_mulp m HP) (oc_mulp n HP)).
Qed.

Lemma mulp_muln m n P : oc b P -> mulp (m * n) P = mulp m (mulp n P).
Proof.
  move=> HP. elim: m => [|m IH] //. rewrite mulSn mulp_addn // IH. by rewrite mulpS'.
Qed.

Lemma mulp_neg n P : oc b P -> mulp n (neg P) = neg (mulp n P).
Proof.
  move=> HP. elim: n => [|n IH] //. rewrite !mulpS' IH.
  exact: (esym (neg_add H2 HP (oc_mulp n HP))).
Qed.

Lemma morph_mulp (h : pt -> pt) : h None = None -> (forall P Q, h (add P Q) = add (h P) (h Q)) ->
  forall n P, h (mulp n P) = mulp n (h P).
Proof. move=> h0 hA n P. elim: n => [|n IH] //. by rewrite !mulpS' hA IH. Qed.

Theorem endo_order (n m : nat) : (m + n * n)%N = (n * n * (n * n) + 1)%N ->
  forall P, oc b P -> mulp n P = neg (f P) -> mulp m P = None.
Proof.
  move=> Hnm P HP Hf.
  have fP : f P = neg (mulp n P) by rewrite Hf negK.
  have HA := oc_mulp (n * n) HP.
  (* g P = -[n^2] P *)
  have gP : g P = neg (mulp (n * n) P).
  { have := ffg P. rewrite fP f_neg (morph_mulp f0 f_add) fP (mulp_neg n (oc_mulp n HP)).
    rewrite negK -mulp_muln // => E. by rewrite E negK. }
  (* g (g P) = [n^4] P *)
  have ggP : g (g P) = mulp (n * n * (n * n)) P.
  { by rewrite gP g_neg (morph_mulp g0 g_add) gP (mulp_neg (n * n) HA) negK -mulp_muln. }
  have E := three HP. rewrite ggP gP in E.
  (* P + [n^4] P = [n^2] P *)
  have HB := oc_mulp (n * n * (n * n)) HP.
  have E2 : add P (mulp (n * n * (n * n)) P) = mulp (n * n) P.
  { have HN := oc_neg HA.
    rewrite -(addA H2 H3 Hb HP HN HB) (addC (oc_neg HA) HB) (addA H2 H3 Hb HP HB HN) in E.
    have := add_eq0 H2 H3 Hb (oc_add H2 HP HB) HN E. move=> /(congr1 (@neg K)). by rewrite !negK => <-. }
  have E3 : mulp (m + n * n) P = mulp (n * n) P.
  { by rewrite Hnm mulp_addn // (addC (oc_mulp _ HP) (oc_mulp 1 HP)) /mulp /= addp0. }
  rewrite mulp_addn // in E3. exact: (add_idl H2 H3 Hb (oc_mulp m HP) HA E3).
Qed.
End Endo.

(** ** omega in F_p2.  [ring] runs on variables only: with the constant [om2] as an atom it does not end. *)
Local Notation om := om2.

Lemma cube_id (R : comNzRingType) (w : R) : (w - 1) * (1 + w + w ^+ 2) = w ^+ 3 - 1. Proof. ring. Qed.
Lemma sq_id (R : comNzRingType) (w : R) : 1 + w + w ^+ 2 = 0 -> w ^+ 2 = - 1 - w.
Proof.
  move=> H. apply/eqP. rewrite -subr_eq0.
  have -> : w ^+ 2 - (- 1 - w) = 1 + w + w ^+ 2 by ring.
  by rewrite H.
Qed.
Lemma chord_flat (K : fieldType) (x y w : K) : 1 + w + w ^+ 2 = 0 -> aff_add (x, y) (x * w, y) = (x * w ^+ 2, - y).
Proof.
  move=> H. rewrite /aff_add /add_x /add_l /= subrr mul0r (sq_id H). congr pair; ring.
Qed.
Lemma dbl0_id (K : fieldType) (y : K) : aff_dbl (0, y) = (0, - y).
Proof. rewrite /aff_dbl /dbl_x /dbl_l /=. congr pair; ring. Qed.

Lemma om_cube : om ^+ 3 = 1.
Proof. by rewrite Math.Constants.om2_phi -rmorphXn Math.Constants.omega_cube rmorph1. Qed.

Lemma om_neq1 : om != 1.
Proof.
  rewrite Math.Constants.om2_phi -(rmorph1 (qpolyC h2 : {rmorphism F -> F2})).
  apply/eqP => /fmorph_inj E. by move: Math.Constants.omega_neq1; rewrite E eqxx.
Qed.

Lemma three2_neq0 : (3%:R : F2) != 0. Proof. by apply: Math.Constants.nat2_neq0. Qed.

Lemma om_neq0 : om != 0.
Proof. apply/eqP => E. move: om_cube. rewrite E expr0n /= => /eqP. by rewrite eq_sym oner_eq0. Qed.

Lemma om_sum : 1 + om + om ^+ 2 = 0.
Proof.
  have : (om - 1) * (1 + om + om ^+ 2) = 0.
  { rewrite cube_id.
    by rewrite om_cube subrr. }
  move/eqP. rewrite mulf_eq0 subr_eq0 (negbTE om_neq1) /=. by move/eqP.
Qed.

(** ** rho (x, y) = (omega x, y) = scale omega^2 *)
Definition rho (P : F2 * F2) : F2 * F2 := (P.1 * om, P.2).
Definition rhoo (P : option (F2 * F2)) : option (F2 * F2) := omap rho P.

Lemma rho_scale P : rho P = scale (om ^+ 2) P.
Proof.
  rewrite /rho /scale -!exprM.
  have -> : om ^+ (2 * 2) = om by rewrite (_ : (2 * 2 = 3 + 1)%N) // exprD om_cube mul1r expr1.
  have -> : om ^+ (2 * 3) = 1 by rewrite (_ : (2 * 3 = 3 * 2)%N) // exprM om_cube expr1n.
  by rewrite mulr1.
Qed.

Lemma om2_neq0 : om ^+ 2 != 0. Proof. exact: expf_neq0 om_neq0. Qed.

(** [add] commutes with a map that keeps the two tests and the two formulas (f abstract: nothing unfolds).
    Copied from groth16-bn254/theories/Math/GroupOrders.v (commit a0290b7). *)
Lemma add_morph (K : fieldType) (f : K * K -> K * K) p q :
  ((f p).1 == (f q).1) = (p.1 == q.1) -> ((f p).2 == - (f q).2) = (p.2 == - q.2) ->
  f (aff_dbl p) = aff_dbl (f p) -> f (aff_add p q) = aff_add (f p) (f q) ->
  omap f (add (Some p) (Some q)) = add (Some (f p)) (Some (f q)).
Proof. move=> E1 E2 D A. rewrite /add /= E1 E2. by case: (p.1 == q.1); case: (p.2 == - q.2); rewrite /= ?D ?A. Qed.

Lemma rhoo_add P Q : rhoo (add P Q) = add (rhoo P) (rhoo Q).
Proof.
  case: P Q => [p1|] [q1|] //.
  have E1 : ((rho p1).1 == (rho q1).1) = (p1.1 == q1.1).
  { rewrite /rho /=. apply/eqP/eqP => [E|->] //. exact: (mulIf om_neq0 E). }
  have E2 : ((rho p1).2 == - (rho q1).2) = (p1.2 == - q1.2) by [].
  apply: (add_morph (f:=rho) E1 E2).
  - by rewrite !rho_scale scale_dbl // om2_neq0.
  - by rewrite !rho_scale scale_add // om2_neq0.
Qed.

Lemma rhoo_neg P : rhoo (neg P) = neg (rhoo P). Proof. by case: P. Qed.

Lemma rhoo_oc P : oc b2 P -> oc b2 (rhoo P).
Proof.
  case: P => [[x y]|] //. rewrite /= /on_curve /= => ->. by rewrite exprMn om_cube mulr1.
Qed.

(** P + rho P + rho^2 P = O: the three points lie on the line y = y_P. *)
Lemma three_rho P : oc b2 P -> add (add P (rhoo P)) (rhoo (rhoo P)) = None.
Proof.
  case: P => [[x y]|] // HP.
  change (add (add (Some (x, y)) (Some (x * om, y))) (Some (x * om * om, y)) = None). rewrite -mulrA -expr2.
  case: (x =P 0) => [Hx0|Hx].
  - (* x = 0: rho P = P, and P has order 3 *)
    subst x. rewrite !mul0r.
    have Hy : y != 0.
    { apply/eqP => Hy0. move: HP. rewrite /= /on_curve /= Hy0 !expr0n /= add0r => /esym/eqP.
      by rewrite (negbTE Math.Constants.b2_neq0). }
    have Hyy : (y == - y) = false by rewrite eq_sym (neg_neq Math.Constants.two2_neq0).
    have D := dbl0_id y.
    have S1 : add (Some (0, y)) (Some (0, y)) = Some (0, - y) by rewrite /add /= eqxx Hyy D.
    by rewrite S1 /add /= !eqxx.
  - (* x <> 0: P + rho P = (omega^2 x, -y) = - rho^2 P *)
    have Hxo : (x == x * om) = false.
    { apply/eqP => E. move: om_neq1. by rewrite -(mulfI (introN eqP Hx) (etrans (mulr1 x) E)) eqxx. }
    have A : aff_add (x, y) (x * om, y) = (x * om ^+ 2, - y).
    { exact: chord_flat om_sum. }
    have S1 : add (Some (x, y)) (Some (x * om, y)) = Some (x * om ^+ 2, - y) by rewrite /add /= Hxo A.
    by rewrite S1 /add /= !eqxx.
Qed.

(** ** psi on points.  Copied from groth16-bn254/theories/Math/GroupOrders.v (commit a0290b7), plus [psio_neg]. *)
Definition psio (P : option (F2 * F2)) : option (F2 * F2) := omap psi P.

Lemma frobN (x : F2) : (- x) ^+ pn = - x ^+ pn.
Proof. by rewrite -!(pFrobenius_autE pchar_F2) rmorphN. Qed.

Lemma frob_inj : injective (fun x : F2 => x ^+ pn).
Proof. move=> x y /(congr1 (fun z => z ^+ pn)). by rewrite !exp_pn2. Qed.

Lemma fr3_neq0 : fr3 != 0.
Proof. apply/eqP => E. have := conj_fr3. rewrite E mulr0 => /eqP. by rewrite eq_sym oppr_eq0 oner_eq0. Qed.

Lemma fr2_neq0 : fr2 != 0.
Proof.
  have : gam ^+ 3 != 0.
  { apply/eqP => E. have := fr3_gam. rewrite E mulr0 => /eqP. by rewrite eq_sym oner_eq0. }
  rewrite expf_eq0 /= => Hg. apply/eqP => E. have := fr2_gam. rewrite E mul0r => /eqP. by rewrite eq_sym oner_eq0.
Qed.

Lemma psi_eq1 (a c : F2) : (a ^+ pn * fr2 == c ^+ pn * fr2) = (a == c).
Proof. apply/eqP/eqP => [E|->] //. apply: frob_inj. exact: (mulIf fr2_neq0 E). Qed.

Lemma psi_eq2 (a c : F2) : (a ^+ pn * fr3 == - (c ^+ pn * fr3)) = (a == - c).
Proof. rewrite -mulNr -frobN. apply/eqP/eqP => [E|->] //. apply: frob_inj. exact: (mulIf fr3_neq0 E). Qed.

Lemma psio_add P Q : psio (add P Q) = add (psio P) (psio Q).
Proof.
  case: P Q => [p1|] [q1|] //.
  have E1 : ((psi p1).1 == (psi q1).1) = (p1.1 == q1.1) by exact: psi_eq1.
  have E2 : ((psi p1).2 == - (psi q1).2) = (p1.2 == - q1.2) by exact: psi_eq2.
  exact: (add_morph (f:=psi) E1 E2 (psi_dbl p1) (psi_add p1 q1)).
Qed.

Lemma psio_neg P : psio (neg P) = neg (psio P).
Proof. case: P => [[x y]|] //=. by rewrite /psi /= frobN mulNr. Qed.

Lemma psio_psio P : psio (psio P) = neg (rhoo P).
Proof. case: P => [p1|] //=. by rewrite psi_psi. Qed.

(** ** G2 membership *)
Definition XP : positive := Eval vm_compute in Z.to_pos X_ABS.
Lemma XP_eq : Zpos XP = X_ABS. Proof. by vm_compute. Qed.
Definition RP' : positive := Eval vm_compute in Z.to_pos r.
Lemma RP'_eq : Zpos RP' = r. Proof. by vm_compute. Qed.

(** On variables only (no unary nats): the Z identity r + x^2 = x^4 + 1 as one in nat. *)
Lemma nat_id (a c : positive) :
  (Zpos c + Zpos a * Zpos a = Zpos a * Zpos a * (Zpos a * Zpos a) + 1)%Z ->
  (Pos.to_nat c + Pos.to_nat a * Pos.to_nat a = Pos.to_nat a * Pos.to_nat a * (Pos.to_nat a * Pos.to_nat a) + 1)%N.
Proof. move=> H. apply: Nat2Z.inj. rewrite -!plusE -!multE !Nat2Z.inj_add !Nat2Z.inj_mul !positive_nat_Z. exact: H. Qed.

Lemma r_x : (Pos.to_nat RP' + Pos.to_nat XP * Pos.to_nat XP =
  Pos.to_nat XP * Pos.to_nat XP * (Pos.to_nat XP * Pos.to_nat XP) + 1)%N.
Proof. apply: nat_id. vm_compute. reflexivity. Qed.

(** [|x|] Q = -psi(Q) (psi(Q) = [x] Q, the loop's end check) gives [r] Q = O: Q is in G2. *)
Theorem g2_member Q : oc b2 Q -> mulp (Pos.to_nat XP) Q = neg (psio Q) -> mulp (Pos.to_nat RP') Q = None.
Proof.
  exact: (endo_order Math.Constants.two2_neq0 three2_neq0 Math.Constants.b2_neq0 (f:=psio) (g:=rhoo) erefl
    psio_add psio_neg erefl rhoo_add rhoo_neg psio_psio three_rho r_x).
Qed.

(** The same with double-and-add ([bmul]), as a loop computes [|x|] Q. *)
Corollary g2_member_bmul Q : oc b2 Q -> bmul XP Q = neg (psio Q) -> bmul RP' Q = None.
Proof.
  move=> HQ. have Hm := bmul_mulp Math.Constants.two2_neq0 three2_neq0 Math.Constants.b2_neq0.
  rewrite !Hm //. exact: g2_member.
Qed.

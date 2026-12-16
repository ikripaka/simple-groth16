(** * The Z tower is F_p, F_p2, F_p6, F_p12 (B9)

    New.  [Spec/ZInst.v]'s operations on Z, pairs, triples and pairs of triples are the operations of
    [Math/Fields.v]'s fields, through [phi], [psi2] (on reduced representatives, where they are injective), [psi6]
    and [psi12] ([opZ_mor], [o2Z_mor], [o12Z_mor]); so [tower_Z] maps to [tower_mc] ([tower_Z_mor]) and a [verify]
    computed on Z is the MathComp spec's ([verify_Z]), by [Spec/Morph.v].

    The identities (Karatsuba, the norm formulas) are proven once over any extension f : A -> R with v^3 = f x or
    v^2 = f x, so that [ring] never sees the concrete fields.  The norms are not 0 because xi is not a cube, v not
    a square and -1 not a square ([Math/Fields.v]). *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From mathcomp Require Import ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.Instance Spec.ZInst Spec.Morph.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C2 := (qpolyC h2).
Local Notation C6 := (qpolyC h6).
Local Notation C12 := (qpolyC h12).

(** ** F_p *)
Definition okZ (a : Z) : Prop := (0 <= a < p)%Z.

Lemma phi_mulp k : phi (k * p) = 0.
Proof. by rewrite -phi_mod Z.mod_mul ?phi0 //; have := p_pos; lia. Qed.

Lemma phi_p : phi p = 0. Proof. by rewrite -[p in phi p]Z.mul_1_l phi_mulp. Qed.

Lemma phi_zsubp x : phi (zsubp x) = phi x.
Proof. rewrite /zsubp. case: (x <? p)%Z => //. by rewrite phiB phi_p subr0. Qed.

Lemma phi_bred x : phi (bred x) = phi x.
Proof. rewrite /bred. move: (Z.shiftr _ 389) => q. by rewrite !phi_zsubp phiB phi_mulp subr0. Qed.

Lemma phi_zred1 a : phi (zred1 a) = phi a.
Proof.
  rewrite /zred1. case: (a <? 0)%Z; last exact: phi_bred.
  have H : phi (bred (- a)) = - phi a by rewrite phi_bred phiN.
  move: (bred (- a)) H => b H. cbv zeta. case: Z.eqb_spec => [E|_].
  - rewrite E phi0 in H. by rewrite phi0 -[RHS]opprK -H oppr0.
  - by rewrite phiB phi_p sub0r H opprK.
Qed.

Lemma ok_mod a : okZ (a mod p). Proof. exact: Z.mod_pos_bound p_pos. Qed.

Lemma ok_zred a : okZ (zred a).
Proof.
  rewrite /zred. move: (zred1 a) => b. cbv zeta.
  case: Z.leb_spec => H1; case: Z.ltb_spec => H2; rewrite /= /okZ; [by split | exact: ok_mod ..].
Qed.

Lemma phi_zred a : phi (zred a) = phi a.
Proof.
  rewrite /zred. have H := phi_zred1 a. move: (zred1 a) H => b H. cbv zeta.
  by case: (_ && _) => //; rewrite phi_mod.
Qed.

Lemma ok_zadd a b : okZ a -> okZ b -> okZ (zadd a b).
Proof. rewrite /okZ /zadd. cbv zeta. case: Z.ltb_spec; lia. Qed.
Lemma ok_zsub a b : okZ a -> okZ b -> okZ (zsub a b).
Proof. rewrite /okZ /zsub. cbv zeta. case: Z.ltb_spec; lia. Qed.
Lemma ok_zneg a : okZ a -> okZ (zneg a).
Proof. rewrite /okZ /zneg. have := p_pos. case: Z.eqb_spec; lia. Qed.

Lemma phi_zadd a b : phi (zadd a b) = phi a + phi b.
Proof. rewrite /zadd. cbv zeta. case: (_ <? _)%Z; [exact: phiD | by rewrite phiB phiD phi_p subr0]. Qed.
Lemma phi_zsub a b : phi (zsub a b) = phi a - phi b.
Proof. rewrite /zsub. cbv zeta. case: (_ <? _)%Z; [by rewrite phiD phiB phi_p addr0 | exact: phiB]. Qed.
Lemma phi_zneg a : phi (zneg a) = - phi a.
Proof.
  rewrite /zneg. case: Z.eqb_spec => [->|_]; first by rewrite phi0 oppr0.
  by rewrite phiB phi_p sub0r.
Qed.

Lemma zpowP a k : okZ (zpow a k) /\ phi (zpow a k) = phi a ^+ Pos.to_nat k.
Proof.
  elim: k => [k [_ IH]|k [_ IH]|].
  - have -> : zpow a k~1 = zred (a * zred (zpow a k * zpow a k)) by [].
    split; first exact: ok_zred.
    rewrite phi_zred phiM phi_zred phiM IH Pos2Nat.inj_xI exprS -exprD. congr (_ * _ ^+ _).
    rewrite /addn /addn_rec. lia.
  - have -> : zpow a k~0 = zred (zpow a k * zpow a k) by [].
    split; first exact: ok_zred.
    rewrite phi_zred phiM IH Pos2Nat.inj_xO -exprD. congr (_ ^+ _). rewrite /addn /addn_rec. lia.
  - split; first exact: ok_zred. by rewrite phi_zred expr1.
Qed.

Lemma PM2_nat : (Pos.to_nat PM2).+1 = (pn - 1)%N.
Proof.
  have H : (1 <= pn)%coq_nat by have := ltP pn_gt2; lia.
  apply: Nat2Z.inj. rewrite Nat2Z.inj_succ positive_nat_Z -minusE (Nat2Z.inj_sub _ _ H) pn_eq. by vm_compute.
Qed.

Lemma zinvP a : okZ (zinv a) /\ phi (zinv a) = (phi a)^-1.
Proof.
  rewrite /zinv. have Ho := ok_zred (snd (egcd 800 (zred a) p 1 0)). move: (zred (snd _)) Ho => n Ho. cbv zeta.
  case: Z.eqb_spec => [E|_].
  - split=> //. have H : phi n * phi a = 1 by rewrite -phiM -phi_zred E phi1.
    exact: (esym (mulr1_eq (etrans (mulrC _ _) H))).
  - have [Ho' ->] := zpowP a PM2. split=> //.
    have [->|H0] := eqVneq (phi a) 0.
    { rewrite expr0n pos_nat_neq0 invr0. by []. }
    apply: (mulIf H0). by rewrite (mulVf H0) -exprSr PM2_nat fermatF.
Qed.

Lemma zeqb_phi a b : okZ a -> okZ b -> (a =? b)%Z = (phi a == phi b).
Proof.
  move=> Ha Hb. case: Z.eqb_spec => [->|H]; first by rewrite eqxx.
  apply/esym/eqP => E. exact: H (phi_inj Ha Hb E).
Qed.

Lemma ok0 : okZ 0. Proof. rewrite /okZ. have := p_pos. lia. Qed.
Lemma ok1 : okZ 1. Proof. rewrite /okZ /p. lia. Qed.

Theorem opZ_mor : fmor opZ (mc_ops F) okZ phi.
Proof.
  split; cbn [f0 f1 fadd fsub fmul fopp finv feqb opZ mc_ops].
  - exact: ok0.
  - exact: ok1.
  - exact: ok_zadd.
  - exact: ok_zsub.
  - move=> a b _ _. exact: ok_zred.
  - exact: ok_zneg.
  - move=> a _. exact: (proj1 (zinvP a)).
  - exact: phi0.
  - exact: phi1.
  - move=> a b _ _. exact: phi_zadd.
  - move=> a b _ _. exact: phi_zsub.
  - move=> a b _ _. by rewrite phi_zred phiM.
  - move=> a _. exact: phi_zneg.
  - move=> a _. exact: (proj2 (zinvP a)).
  - exact: zeqb_phi.
Qed.

(** ** F_p2 *)
Notation ok2 := reduced2.

(** [psi2] on any pair of integers, reduced or not: its operations coordinate by coordinate. *)
Lemma psi2_ext x y : phi x.1 = phi y.1 -> phi x.2 = phi y.2 -> psi2 x = psi2 y.
Proof. by rewrite /psi2 => -> ->. Qed.

Lemma psi2N x : psi2 (- x.1, - x.2)%Z = - psi2 x.
Proof.
  apply/eqP. rewrite -subr_eq0 opprK -(psi2_addp (- x.1, - x.2)%Z x) -psi2_zero. apply/eqP.
  apply: psi2_ext; cbn [fst snd]; by rewrite Z.add_opp_diag_l.
Qed.

Lemma psi2_u2add a b : psi2 (u2add a b) = psi2 a + psi2 b. Proof. exact: (psi2_addp a b). Qed.

Lemma psi2_u2sub a b : psi2 (u2sub a b) = psi2 a - psi2 b.
Proof. by rewrite -(psi2N b) -(psi2_addp a (- b.1, - b.2)%Z). Qed.

Lemma karR (R : comNzRingType) (a b c d : R) : (a + b) * (c + d) - a * c - b * d = a * d + b * c.
Proof. ring. Qed.

Lemma psi2_u2mul a b : psi2 (u2mul a b) = psi2 a * psi2 b.
Proof.
  rewrite -psi2_mul. apply: psi2_ext; rewrite /u2mul /f2mul; cbv zeta; cbn [fst snd]; rewrite phi_mod.
  - by [].
  - by rewrite !phiB !phiM !phi_zadd phiD !phiM karR.
Qed.

Lemma psi2_f2mulk a b : psi2 (f2mulk a b) = psi2 a * psi2 b.
Proof.
  rewrite -psi2_mul. apply: psi2_ext; rewrite /f2mulk /f2mul; cbv zeta; cbn [fst snd]; rewrite phi_mod phi_zred.
  - by [].
  - by rewrite !phiB !phiM !phiD !phiM karR.
Qed.

Lemma psi2_u2xi a : psi2 (u2xi a) = xi2 * psi2 a.
Proof.
  rewrite /xi2 -psi2_mul. apply: psi2_ext; rewrite /u2xi /f2mul /XI; cbn [fst snd];
    rewrite phi_mod ?phiB ?phiD !phiM phi1 !mul1r; by rewrite // addrC.
Qed.

Lemma psi2_u2red a : psi2 (u2red a) = psi2 a.
Proof. apply: psi2_ext; exact: phi_zred. Qed.

Lemma psi2_f2add a b : psi2 (f2add a b) = psi2 a + psi2 b.
Proof. rewrite -psi2_u2add. apply: psi2_ext; cbn [fst snd f2add u2add]; by rewrite phi_zadd phiD. Qed.
Lemma psi2_f2sub a b : psi2 (f2sub a b) = psi2 a - psi2 b.
Proof. rewrite -psi2_u2sub. apply: psi2_ext; cbn [fst snd f2sub u2sub]; by rewrite phi_zsub phiB. Qed.
Lemma psi2_f2negz a : psi2 (f2negz a) = - psi2 a.
Proof. rewrite -psi2N. apply: psi2_ext; cbn [fst snd f2negz]; by rewrite phi_zneg phiN. Qed.
Lemma psi2_f2xi a : psi2 (f2xi a) = xi2 * psi2 a.
Proof.
  rewrite -psi2_u2xi. apply: psi2_ext; cbn [fst snd f2xi u2xi]; by rewrite ?phi_zsub ?phi_zadd ?phiB ?phiD.
Qed.

Lemma ok2_add a b : ok2 a -> ok2 b -> ok2 (f2add a b).
Proof. move=> [? ?] [? ?]. split; exact: ok_zadd. Qed.
Lemma ok2_sub a b : ok2 a -> ok2 b -> ok2 (f2sub a b).
Proof. move=> [? ?] [? ?]. split; exact: ok_zsub. Qed.
Lemma ok2_neg a : ok2 a -> ok2 (f2negz a).
Proof. move=> [? ?]. split; exact: ok_zneg. Qed.
Lemma ok2_xi a : ok2 a -> ok2 (f2xi a).
Proof. move=> [? ?]. split; [exact: ok_zsub | exact: ok_zadd]. Qed.
Lemma ok2_mul a b : ok2 (f2mulk a b). Proof. split; exact: ok_zred. Qed.
Lemma ok2_red a : ok2 (u2red a). Proof. split; exact: ok_zred. Qed.
Lemma ok2_0 : ok2 f2zero. Proof. split; exact: ok0. Qed.
Lemma ok2_1 : ok2 f2one. Proof. split; [exact: ok1 | exact: ok0]. Qed.

(** a^2 + b^2 = 0 only for a = b = 0: -1 is not a square. *)
Lemma norm2_eq0 (a b : F) : a * a + b * b = 0 -> a = 0 /\ b = 0.
Proof.
  move=> H. have [Eb|Hb] := eqVneq b 0.
  { split=> //. move: H. rewrite Eb mulr0 addr0 => /eqP. by rewrite mulf_eq0 orbb => /eqP. }
  have E : (a / b) * (a / b) = -1.
  { rewrite mulrACA -invfM. apply: (mulIf (mulf_neq0 Hb Hb)). rewrite (divfK (mulf_neq0 Hb Hb)) mulN1r.
    apply/eqP. by rewrite -addr_eq0 H. }
  by move: (neg1_not_square (a / b)); rewrite E eqxx.
Qed.

Lemma inv2R (R : comNzRingType) (a b n : R) :
  a * (a * n) - b * (- b * n) = (a * a + b * b) * n /\ a * (- b * n) + b * (a * n) = 0.
Proof. split; ring. Qed.

Lemma psi2_f2inv a : ok2 (f2inv a) /\ psi2 (f2inv a) = (psi2 a)^-1.
Proof.
  split; first by split; exact: ok_zred.
  rewrite /f2inv. have [_] := zinvP (fst a * fst a + snd a * snd a)%Z.
  move: (zinv _) => n. cbv zeta. rewrite phiD !phiM => Hn.
  have [E0|H0] := eqVneq (phi a.1 * phi a.1 + phi a.2 * phi a.2) 0.
  - have [E1 E2] := norm2_eq0 E0.
    have -> : psi2 a = 0 by rewrite -psi2_zero; apply: psi2_ext; rewrite ?E1 ?E2 phi0.
    rewrite invr0 -psi2_zero. apply: psi2_ext; cbn [fst snd]; rewrite phi_zred phiM ?phiN ?E1 ?E2 ?oppr0 mul0r;
      exact: (esym phi0).
  - apply: esym. apply: mulr1_eq. rewrite -psi2_mul -psi2_one. have [I1 I2] := inv2R (phi a.1) (phi a.2) (phi n).
    apply: psi2_ext; rewrite /f2mul; cbn [fst snd]; rewrite phi_mod ?phiB ?phiD !phiM !phi_zred !phiM phiN.
    + by rewrite I1 Hn (mulfV H0) phi1.
    + by rewrite I2 phi0.
Qed.

Lemma psi2_C a : psi2 (a, 0%Z) = C2 (phi a).
Proof. rewrite /psi2. cbn [fst snd]. by rewrite phi0 mul0r addr0 in_qpolyC. Qed.

Lemma f2eqb_psi2 a b : ok2 a -> ok2 b -> f2eqb a b = (psi2 a == psi2 b).
Proof.
  move=> Ha Hb. rewrite /f2eqb (zeqb_phi (proj1 Ha) (proj1 Hb)) (zeqb_phi (proj2 Ha) (proj2 Hb)).
  apply/andP/eqP => [[/eqP E1 /eqP E2]|E]; first exact: psi2_ext.
  by rewrite (psi2_inj Ha Hb E) !eqxx.
Qed.

Theorem o2Z_mor : fmor o2Z (mc_ops F2) ok2 psi2.
Proof.
  split; cbn [f0 f1 fadd fsub fmul fopp finv feqb o2Z mc_ops].
  - exact: ok2_0.
  - exact: ok2_1.
  - exact: ok2_add.
  - exact: ok2_sub.
  - move=> a b _ _. exact: ok2_mul.
  - exact: ok2_neg.
  - move=> a _. exact: (proj1 (psi2_f2inv a)).
  - exact: psi2_zero.
  - exact: psi2_one.
  - move=> a b _ _. exact: psi2_f2add.
  - move=> a b _ _. exact: psi2_f2sub.
  - move=> a b _ _. exact: psi2_f2mulk.
  - move=> a _. exact: psi2_f2negz.
  - move=> a _. exact: (proj2 (psi2_f2inv a)).
  - exact: f2eqb_psi2.
Qed.

(** ** Extensions of degree 3 and 2, over variables *)
Section Ext3.
Variables (A R : comNzRingType) (f : {rmorphism A -> R}) (v : R) (x : A).
Hypothesis Hv : v ^+ 3 = f x.
Definition ser3 (a b c : A) : R := f a + f b * v + f c * v ^+ 2.

Lemma ser3D a b c a' b' c' : ser3 (a + a') (b + b') (c + c') = ser3 a b c + ser3 a' b' c'.
Proof. rewrite /ser3 !rmorphD. move: (f a) (f b) (f c) (f a') (f b') (f c') => *. ring. Qed.
Lemma ser3N a b c : ser3 (- a) (- b) (- c) = - ser3 a b c.
Proof. rewrite /ser3 !rmorphN. move: (f a) (f b) (f c) => *. ring. Qed.
Lemma ser3B a b c a' b' c' : ser3 (a - a') (b - b') (c - c') = ser3 a b c - ser3 a' b' c'.
Proof. by rewrite ser3D ser3N. Qed.

Lemma ser3M a0 a1 a2 b0 b1 b2 :
  ser3 (a0 * b0 + x * ((a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2))
       ((a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1 + x * (a2 * b2))
       ((a0 + a2) * (b0 + b2) - a0 * b0 - a2 * b2 + a1 * b1) = ser3 a0 a1 a2 * ser3 b0 b1 b2.
Proof.
  rewrite /ser3 !(rmorphD, rmorphN, rmorphM) -Hv.
  move: (f a0) (f a1) (f a2) (f b0) (f b1) (f b2) => *. ring.
Qed.

Lemma ser3v a b c : ser3 (x * c) a b = v * ser3 a b c.
Proof. rewrite /ser3 rmorphM -Hv. move: (f a) (f b) (f c) => *. ring. Qed.

Lemma ser3_adj c0 c1 c2 n :
  let P := c0 * c0 - x * (c1 * c2) in let Q := x * (c2 * c2) - c0 * c1 in let S := c1 * c1 - c0 * c2 in
  ser3 c0 c1 c2 * ser3 (P * n) (Q * n) (S * n) = f ((c0 * P + x * (c2 * Q + c1 * S)) * n).
Proof.
  move=> P Q S. rewrite /ser3 /P /Q /S !(rmorphD, rmorphN, rmorphM) -Hv.
  move: (f c0) (f c1) (f c2) (f n) => *. ring.
Qed.
End Ext3.

Section Ext2.
Variables (A R : comNzRingType) (f : {rmorphism A -> R}) (w : R) (y : A).
Hypothesis Hw : w ^+ 2 = f y.
Definition ser2 (a b : A) : R := f a + f b * w.

Lemma ser2D a b a' b' : ser2 (a + a') (b + b') = ser2 a b + ser2 a' b'.
Proof. rewrite /ser2 !rmorphD. move: (f a) (f b) (f a') (f b') => *. ring. Qed.
Lemma ser2N a b : ser2 (- a) (- b) = - ser2 a b.
Proof. rewrite /ser2 !rmorphN. move: (f a) (f b) => *. ring. Qed.
Lemma ser2B a b a' b' : ser2 (a - a') (b - b') = ser2 a b - ser2 a' b'.
Proof. by rewrite ser2D ser2N. Qed.
Lemma ser2M a0 a1 b0 b1 :
  ser2 (a0 * b0 + y * (a1 * b1)) ((a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1) = ser2 a0 a1 * ser2 b0 b1.
Proof.
  rewrite /ser2 !(rmorphD, rmorphN, rmorphM) -Hw. move: (f a0) (f a1) (f b0) (f b1) => *. ring.
Qed.
Lemma ser2_adj a0 a1 n :
  ser2 a0 a1 * ser2 (a0 * n) (- (a1 * n)) = f ((a0 * a0 - y * (a1 * a1)) * n).
Proof.
  rewrite /ser2 !(rmorphD, rmorphN, rmorphM) -Hw. move: (f a0) (f a1) (f n) => *. ring.
Qed.
End Ext2.

(** The norms vanish only at 0: x not a cube, y not a square. *)
Lemma norm3_neq0 (K : fieldType) (x c0 c1 c2 : K) : (forall c, c ^+ 3 != x) ->
  c0 * c0 - x * (c1 * c2) = 0 -> x * (c2 * c2) - c0 * c1 = 0 -> c1 * c1 - c0 * c2 = 0 ->
  [/\ c0 = 0, c1 = 0 & c2 = 0].
Proof.
  move=> Hx /subr0_eq H1 /subr0_eq H2 /subr0_eq H3.
  have sq0 (a : K) : a * a = 0 -> a = 0 by move/eqP; rewrite mulf_eq0 orbb => /eqP.
  have [E2|N2] := eqVneq c2 0.
  { have E1 : c1 = 0 by apply: sq0; rewrite H3 E2 mulr0.
    split=> //. apply: sq0. by rewrite H1 E1 mul0r mulr0. }
  have E : (c1 / c2) ^+ 3 = x.
  { apply: (mulIf (expf_neq0 3 N2)). rewrite -exprMn (divfK N2) !exprS expr0 !mulr1.
    have R : x * (c2 * (c2 * c2)) = x * (c2 * c2) * c2 by ring.
    rewrite R H2 H3. ring. }
  by move: (Hx (c1 / c2)); rewrite E eqxx.
Qed.

Lemma norm2_neq0 (K : fieldType) (y a0 a1 : K) : (forall c, c * c != y) ->
  a0 * a0 - y * (a1 * a1) = 0 -> a0 = 0 /\ a1 = 0.
Proof.
  move=> Hy /subr0_eq H. have [E1|N1] := eqVneq a1 0.
  { split=> //. move: H. rewrite E1 mul0r mulr0 => /eqP. by rewrite mulf_eq0 orbb => /eqP. }
  have E : (a0 / a1) * (a0 / a1) = y.
  { rewrite mulrACA -invfM. apply: (mulIf (mulf_neq0 N1 N1)). by rewrite (divfK (mulf_neq0 N1 N1)). }
  by move: (Hy (a0 / a1)); rewrite E eqxx.
Qed.

(** Coefficients and sizes of polynomials of degree 1 and 2, over any ring (on F_p2 and F_p6 they take a minute). *)
Lemma poly3_inj (A : nzRingType) (a b c a' b' c' : A) :
  a%:P + b%:P * 'X + c%:P * 'X^2 = a'%:P + b'%:P * 'X + c'%:P * 'X^2 -> [/\ a = a', b = b' & c = c'].
Proof.
  move=> Hv. have H k := congr1 (fun q : {poly A} => q`_k) Hv.
  split; [move: (H 0%N) | move: (H 1%N) | move: (H 2%N)]; rewrite !coefD !coefCM !coefC !coefX !coefXn /=;
    by rewrite ?mulr0n ?mulr1n ?mulr0 ?mulr1 ?addr0 ?add0r.
Qed.
Lemma poly2_inj (A : nzRingType) (a b a' b' : A) : a%:P + b%:P * 'X = a'%:P + b'%:P * 'X -> a = a' /\ b = b'.
Proof.
  move=> Hv. have H k := congr1 (fun q : {poly A} => q`_k) Hv.
  split; [move: (H 0%N) | move: (H 1%N)]; rewrite !coefD !coefCM !coefC !coefX /=;
    by rewrite ?mulr0n ?mulr1n ?mulr0 ?mulr1 ?addr0 ?add0r.
Qed.
Lemma size2 (A : nzRingType) (a b : A) : (size ((a%:P + b%:P * 'X)%R : {poly A}) <= 2)%N.
Proof.
  apply: leq_trans (size_polyD _ _) _. rewrite geq_max (leq_trans (size_polyC_leq1 a)) //= mul_polyC.
  by apply: leq_trans (size_scale_leq _ _) _; rewrite size_polyX.
Qed.
Lemma size3 (A : nzRingType) (a b c : A) : (size ((a%:P + b%:P * 'X + c%:P * 'X^2)%R : {poly A}) <= 3)%N.
Proof.
  apply: leq_trans (size_polyD _ _) _. rewrite geq_max (leq_trans (size2 a b)) //= mul_polyC.
  by apply: leq_trans (size_scale_leq _ _) _; rewrite size_polyXn.
Qed.
Lemma mul_eq0_r (K : fieldType) (x y : K) : x != 0 -> x * y = 0 -> y = 0.
Proof. move=> Hx /eqP. by rewrite mulf_eq0 (negbTE Hx) => /eqP. Qed.

(* Unification must not unfold the operations of F_p2 while it looks for one of them. *)
Local Opaque f2add f2sub f2mulk f2xi f2inv f2negz f2eqb u2mul u2add u2sub u2xi u2red psi2.

(** ** F_p6 *)
Definition ser6 (a b c : F2) : F6 := ser3 C6 v6 a b c.
Definition psi6 (x : fp6) : F6 := ser6 (psi2 (f6c0 x)) (psi2 (f6c1 x)) (psi2 (f6c2 x)).
Definition ok6 (x : fp6) : Prop := [/\ ok2 (f6c0 x), ok2 (f6c1 x) & ok2 (f6c2 x)].

Lemma v6_3 : v6 ^+ 3 = C6 xi2. Proof. by rewrite v6_cube in_qpolyC. Qed.

Lemma ser6_poly a b c : ser6 a b c = in_qpoly h6 (a%:P + b%:P * 'X + c%:P * 'X^2).
Proof.
  rewrite in_qpolyD in_qpolyD [in_qpoly h6 (b%:P * _)]in_qpolyM [in_qpoly h6 (c%:P * _)]in_qpolyM in_qpolyX.
  by rewrite !in_qpolyC.
Qed.

Lemma ser6_val a b c : ser6 a b c = a%:P + b%:P * 'X + c%:P * 'X^2 :> {poly F2}.
Proof.
  have Hm : mk_monic h6 = h6 by rewrite mk_monic_id ?size_h6 ?monicXnsubC.
  rewrite ser6_poly in_qpoly_small // Hm size_h6. exact: size3.
Qed.

Lemma ser6_inj a b c a' b' c' : ser6 a b c = ser6 a' b' c' -> [/\ a = a', b = b' & c = c'].
Proof.
  move=> H. apply: poly3_inj.
  exact: (etrans (esym (ser6_val a b c)) (etrans (congr1 (fun z : F6 => (z : {poly F2})) H) (ser6_val a' b' c'))).
Qed.

Lemma ser6_0 : ser6 0 0 0 = 0.
Proof. by rewrite /ser6 /ser3 !rmorph0 !mul0r !addr0. Qed.

Lemma ser6_inv (c0 c1 c2 : F2) :
  let P := c0 * c0 - xi2 * (c1 * c2) in let Q := xi2 * (c2 * c2) - c0 * c1 in let S := c1 * c1 - c0 * c2 in
  let n := (c0 * P + xi2 * (c2 * Q + c1 * S))^-1 in
  ser6 (P * n) (Q * n) (S * n) = (ser6 c0 c1 c2)^-1.
Proof.
  move=> P Q S n. have H k := ser3_adj v6_3 c0 c1 c2 k. cbv zeta in H. rewrite -/P -/Q -/S in H.
  move: (c0 * P + xi2 * (c2 * Q + c1 * S)) @n H => N n H.
  have [E|NN] := eqVneq N 0; last first.
  { apply: esym. apply: mulr1_eq. rewrite /ser6 H /n (mulfV NN). exact: rmorph1. }
  rewrite /n E invr0 !mulr0 ser6_0. have [->|Nx] := eqVneq (ser6 c0 c1 c2) 0; first by rewrite invr0.
  have H1 : ser6 c0 c1 c2 * ser6 P Q S = 0.
  { have := H 1. rewrite !mulr1 E => H1. rewrite /ser6 H1. exact: rmorph0. }
  have [HP HQ HS] := ser6_inj (etrans (mul_eq0_r Nx H1) (esym ser6_0)). have [Z0 Z1 Z2] := norm3_neq0 xi2_not_cube HP HQ HS.
  by move: Nx; rewrite Z0 Z1 Z2 ser6_0 eqxx.
Qed.

Lemma psi6_mul x y : psi6 (f6mul x y) = psi6 x * psi6 y.
Proof.
  case: x => [[a0 a1] a2]; case: y => [[b0 b1] b2]. rewrite /psi6 /ser6 -(ser3M v6_3).
  rewrite /f6mul /f6 /f6c0 /f6c1 /f6c2. cbv zeta. cbn [fst snd].
  by rewrite !psi2_u2red !(psi2_u2add, psi2_u2sub, psi2_u2xi, psi2_u2mul, psi2_f2add).
Qed.
Lemma psi6_add x y : psi6 (f6add x y) = psi6 x + psi6 y.
Proof. rewrite /psi6 /ser6 -ser3D. by rewrite /f6add /f6 /f6c0 /f6c1 /f6c2; cbn [fst snd]; rewrite !psi2_f2add. Qed.
Lemma psi6_sub x y : psi6 (f6sub x y) = psi6 x - psi6 y.
Proof. rewrite /psi6 /ser6 -ser3B. by rewrite /f6sub /f6 /f6c0 /f6c1 /f6c2; cbn [fst snd]; rewrite !psi2_f2sub. Qed.
Lemma psi6_neg x : psi6 (f6neg x) = - psi6 x.
Proof. rewrite /psi6 /ser6 -ser3N. by rewrite /f6neg /f6 /f6c0 /f6c1 /f6c2; cbn [fst snd]; rewrite !psi2_f2negz. Qed.
Lemma psi6_v x : psi6 (f6v x) = v6 * psi6 x.
Proof. rewrite /psi6 /ser6 -(ser3v v6_3). by rewrite /f6v /f6 /f6c0 /f6c1 /f6c2; cbn [fst snd]; rewrite psi2_f2xi. Qed.
Lemma psi2_sx a b c d : psi2 (f2sub (f2mulk a b) (f2xi (f2mulk c d))) = psi2 a * psi2 b - xi2 * (psi2 c * psi2 d).
Proof. by rewrite psi2_f2sub psi2_f2xi !psi2_f2mulk. Qed.
Lemma psi2_xs a b c d : psi2 (f2sub (f2xi (f2mulk a b)) (f2mulk c d)) = xi2 * (psi2 a * psi2 b) - psi2 c * psi2 d.
Proof. by rewrite psi2_f2sub psi2_f2xi !psi2_f2mulk. Qed.
Lemma psi2_s a b c d : psi2 (f2sub (f2mulk a b) (f2mulk c d)) = psi2 a * psi2 b - psi2 c * psi2 d.
Proof. by rewrite psi2_f2sub !psi2_f2mulk. Qed.
Lemma psi2_n a b c d e f : psi2 (f2add (f2mulk a b) (f2xi (f2add (f2mulk c d) (f2mulk e f)))) =
  psi2 a * psi2 b + xi2 * (psi2 c * psi2 d + psi2 e * psi2 f).
Proof. by rewrite psi2_f2add psi2_f2xi psi2_f2add !psi2_f2mulk. Qed.

Lemma psi6_inv x : psi6 (f6inv x) = (psi6 x)^-1.
Proof.
  case: x => [[c0 c1] c2]. rewrite /psi6 /f6inv /f6 /f6c0 /f6c1 /f6c2. cbv zeta. cbn [fst snd].
  rewrite -ser6_inv. cbv zeta.
  have HA := psi2_sx c0 c0 c1 c2. have HB := psi2_xs c2 c2 c0 c1. have HC := psi2_s c1 c1 c0 c2.
  move: (f2sub (f2mulk c0 c0) _) (f2sub (f2xi _) _) (f2sub (f2mulk c1 c1) _) HA HB HC => A B C HA HB HC.
  have HN := psi2_n c0 A c2 B c1 C. rewrite HA HB HC in HN. move: (f2add _ _) HN => N HN.
  rewrite (psi2_f2mulk A) (psi2_f2mulk B) (psi2_f2mulk C).
  rewrite (proj2 (psi2_f2inv N)).
  rewrite HN.
  rewrite HA HB HC.
  reflexivity.
Qed.
Lemma psi6_0 : psi6 f6zero = 0. Proof. by rewrite /psi6 /= psi2_zero ser6_0. Qed.
Lemma psi6_1 : psi6 f6one = 1.
Proof. by rewrite /psi6 /= psi2_zero psi2_one /ser6 /ser3 rmorph1 !rmorph0 !mul0r !addr0. Qed.

Lemma f6eqb_psi6 x y : ok6 x -> ok6 y -> f6eqb x y = (psi6 x == psi6 y).
Proof.
  move=> [X0 X1 X2] [Y0 Y1 Y2]. rewrite /f6eqb (f2eqb_psi2 X0 Y0) (f2eqb_psi2 X1 Y1) (f2eqb_psi2 X2 Y2).
  apply/andP/eqP => [[/andP [/eqP E0 /eqP E1] /eqP E2]|E]; first by rewrite /psi6 E0 E1 E2.
  have [E0 E1 E2] := ser6_inj E. split; [apply/andP; split|]; apply/eqP; [exact: E0 | exact: E1 | exact: E2].
Qed.

Lemma ok6_mul x y : ok6 (f6mul x y).
Proof. case: x => [[? ?] ?]; case: y => [[? ?] ?]. split; exact: ok2_red. Qed.
Lemma ok6_add x y : ok6 x -> ok6 y -> ok6 (f6add x y).
Proof. move=> [? ? ?] [? ? ?]. split; exact: ok2_add. Qed.
Lemma ok6_sub x y : ok6 x -> ok6 y -> ok6 (f6sub x y).
Proof. move=> [? ? ?] [? ? ?]. split; exact: ok2_sub. Qed.
Lemma ok6_neg x : ok6 x -> ok6 (f6neg x).
Proof. move=> [? ? ?]. split; exact: ok2_neg. Qed.
Lemma ok6_v x : ok6 x -> ok6 (f6v x).
Proof. move=> [? ? ?]. split=> //. exact: ok2_xi. Qed.
Lemma ok6_0 : ok6 f6zero. Proof. split; exact: ok2_0. Qed.
Lemma ok6_1 : ok6 f6one. Proof. split; [exact: ok2_1 | exact: ok2_0 ..]. Qed.

Local Opaque f6add f6sub f6mul f6neg f6v f6inv f6eqb psi6.

(** ** F_p12 *)
Definition ser12 (a b : F6) : F12 := ser2 C12 w12 a b.
Definition psi12 (x : fp12) : F12 := ser12 (psi6 (fst x)) (psi6 (snd x)).
Definition ok12 (x : fp12) : Prop := ok6 (fst x) /\ ok6 (snd x).

Lemma ser12_0 : ser12 0 0 = 0. Proof. by rewrite /ser12 /ser2 !rmorph0 mul0r addr0. Qed.

Lemma ser12_val a b : ser12 a b = a%:P + b%:P * 'X :> {poly F6}.
Proof.
  have Hm : mk_monic h12 = h12 by rewrite mk_monic_id ?size_h12 ?monicXnsubC.
  have -> : ser12 a b = in_qpoly h12 (a%:P + b%:P * 'X) by rewrite in_qpolyD in_qpolyM !in_qpolyC.
  rewrite in_qpoly_small // Hm size_h12. exact: size2.
Qed.

Lemma ser12_inj a b a' b' : ser12 a b = ser12 a' b' -> a = a' /\ b = b'.
Proof.
  move=> H. apply: poly2_inj.
  exact: (etrans (esym (ser12_val a b)) (etrans (congr1 (fun z : F12 => (z : {poly F6})) H) (ser12_val a' b'))).
Qed.

Lemma ser12_inv (a0 a1 : F6) :
  let n := (a0 * a0 - v6 * (a1 * a1))^-1 in ser12 (a0 * n) (- (a1 * n)) = (ser12 a0 a1)^-1.
Proof.
  move=> n. have H k := ser2_adj w12_sq a0 a1 k.
  have Z0 := @norm2_neq0 _ v6 a0 a1 v6_not_square.
  move: (a0 * a0 - v6 * (a1 * a1)) @n H Z0 => N n H Z0.
  have [E|NN] := eqVneq N 0; last first.
  { apply: esym. apply: mulr1_eq. rewrite /ser12 H /n (mulfV NN). exact: rmorph1. }
  have [-> ->] := Z0 E. by rewrite !mul0r oppr0 ser12_0 invr0.
Qed.

Lemma psi12_mul x y : psi12 (f12mul x y) = psi12 x * psi12 y.
Proof.
  case: x => [a0 a1]; case: y => [b0 b1]. rewrite /psi12 /ser12 -(ser2M w12_sq) /f12mul. cbv zeta. cbn [fst snd].
  by rewrite !(psi6_add, psi6_sub, psi6_v, psi6_mul).
Qed.
Lemma psi12_add x y : psi12 (f12add x y) = psi12 x + psi12 y.
Proof. by rewrite /psi12 /ser12 -ser2D /f12add; cbn [fst snd]; rewrite !psi6_add. Qed.
Lemma psi12_sub x y : psi12 (f12sub x y) = psi12 x - psi12 y.
Proof. by rewrite /psi12 /ser12 -ser2B /f12sub; cbn [fst snd]; rewrite !psi6_sub. Qed.
Lemma psi12_neg x : psi12 (f12neg x) = - psi12 x.
Proof. by rewrite /psi12 /ser12 -ser2N /f12neg; cbn [fst snd]; rewrite !psi6_neg. Qed.
Lemma psi12_inv x : psi12 (f12inv x) = (psi12 x)^-1.
Proof.
  case: x => [a0 a1]. rewrite /psi12 -ser12_inv /f12inv. cbv zeta. cbn [fst snd].
  by rewrite psi6_neg !psi6_mul psi6_inv psi6_sub psi6_v !psi6_mul.
Qed.
Lemma psi12_0 : psi12 f12zero = 0. Proof. by rewrite /psi12 /= psi6_0 ser12_0. Qed.
Lemma psi12_1 : psi12 f12one = 1.
Proof. by rewrite /psi12 /= psi6_0 psi6_1 /ser12 /ser2 rmorph1 rmorph0 mul0r addr0. Qed.

Lemma f12eqb_psi12 x y : ok12 x -> ok12 y -> f12eqb x y = (psi12 x == psi12 y).
Proof.
  move=> [X0 X1] [Y0 Y1]. rewrite /f12eqb (f6eqb_psi6 X0 Y0) (f6eqb_psi6 X1 Y1).
  apply/andP/eqP => [[/eqP E0 /eqP E1]|E]; first by rewrite /psi12 E0 E1.
  have [E0 E1] := ser12_inj E. split; apply/eqP; [exact: E0 | exact: E1].
Qed.

Lemma ok12_mul x y : ok12 (f12mul x y).
Proof.
  case: x => [? ?]; case: y => [? ?].
  split; [apply: ok6_add; [|apply: ok6_v] | apply: ok6_sub; [apply: ok6_sub|]]; exact: ok6_mul.
Qed.
Lemma ok12_inv x : ok12 (f12inv x).
Proof. case: x => [? ?]. split; [|apply: ok6_neg]; exact: ok6_mul. Qed.

Theorem o12Z_mor : fmor o12Z (mc_ops F12) ok12 psi12.
Proof.
  split; cbn [f0 f1 fadd fsub fmul fopp finv feqb o12Z mc_ops].
  - split; exact: ok6_0.
  - split; [exact: ok6_1 | exact: ok6_0].
  - move=> a b [? ?] [? ?]. split; exact: ok6_add.
  - move=> a b [? ?] [? ?]. split; exact: ok6_sub.
  - move=> a b _ _. exact: ok12_mul.
  - move=> a [? ?]. split; exact: ok6_neg.
  - move=> a _. exact: ok12_inv.
  - exact: psi12_0.
  - exact: psi12_1.
  - move=> a b _ _. exact: psi12_add.
  - move=> a b _ _. exact: psi12_sub.
  - move=> a b _ _. exact: psi12_mul.
  - move=> a _. exact: psi12_neg.
  - move=> a _. exact: psi12_inv.
  - exact: f12eqb_psi12.
Qed.

(** ** The towers *)
Lemma psi12_e1 a : psi12 (e1Z a) = E (phi a).
Proof.
  have E1 : psi6 (f6 (a, 0%Z) f2zero f2zero) = C6 (psi2 (a, 0%Z)).
  { have -> : psi6 (f6 (a, 0%Z) f2zero f2zero) = ser6 (psi2 (a, 0%Z)) (psi2 f2zero) (psi2 f2zero) by [].
    by rewrite psi2_zero /ser6 /ser3 !rmorph0 !mul0r !addr0. }
  have -> : psi12 (e1Z a) = ser12 (psi6 (f6 (a, 0%Z) f2zero f2zero)) (psi6 f6zero) by [].
  by rewrite E1 psi2_C psi6_0 /ser12 /ser2 rmorph0 mul0r addr0.
Qed.

Lemma psi12_e2 a : psi12 (e2Z a) = emb (psi2 a).
Proof.
  have E1 : psi6 (f6 a f2zero f2zero) = C6 (psi2 a).
  { have -> : psi6 (f6 a f2zero f2zero) = ser6 (psi2 a) (psi2 f2zero) (psi2 f2zero) by [].
    by rewrite psi2_zero /ser6 /ser3 !rmorph0 !mul0r !addr0. }
  have -> : psi12 (e2Z a) = ser12 (psi6 (f6 a f2zero f2zero)) (psi6 f6zero) by [].
  by rewrite E1 psi6_0 /ser12 /ser2 rmorph0 mul0r addr0.
Qed.

Lemma psi12_wZ : psi12 wZ = w12.
Proof.
  have -> : psi12 wZ = ser12 (psi6 f6zero) (psi6 f6one) by [].
  by rewrite psi6_0 psi6_1 /ser12 /ser2 rmorph0 rmorph1 mul1r add0r.
Qed.

Lemma psi12_winv : psi12 winvZ = w12^-1.
Proof.
  apply: esym. apply: mulr1_eq. rewrite mulrC -psi12_wZ -psi12_mul winvZ_ok. exact: psi12_1.
Qed.

Lemma ok12_winv : ok12 winvZ.
Proof. split; split; try exact: ok2_0. exact: (proj1 (psi2_f2inv XI)). Qed.

Theorem tower_Z_mor : tmor tower_Z tower_mc okZ ok2 ok12 phi psi2 psi12.
Proof.
  split.
  - exact: opZ_mor.
  - exact: o2Z_mor.
  - exact: o12Z_mor.
  - move=> z. split; [exact: ok_zred | exact: phi_zred].
  - move=> z. split; [split; exact: ok_zred | exact: psi2_u2red].
  - move=> a _ [Ha <-]. split; last exact: psi12_e1.
    split; split; try exact: ok2_0. split; [exact: Ha | exact: ok0].
  - move=> a _ [Ha <-]. split; last exact: psi12_e2.
    split; split; try exact: ok2_0. exact: Ha.
  - split; [exact: ok12_winv | exact: psi12_winv].
Qed.

(** A [verify] computed on Z is the MathComp spec's. *)
Theorem verify_Z vk pf xs : verify tower_Z vk pf xs = verify tower_mc vk pf xs.
Proof. exact: (verify_mor tower_Z_mor). Qed.

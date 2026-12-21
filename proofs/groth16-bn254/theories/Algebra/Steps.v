(** * The loop's steps are E''s group law; its end puts B in G2 (M6b)

    From BLS12-381's [Algebra/Steps.v] (its [Step] section); the rest is new: BN254's loop adds ±B, then ψ(B) (F1)
    and −ψ²(B) (F2), and its end check is T = −ψ³(B).  [pairing.relations]: a doubling of T = (x, y) with slope l
    has the relation l y − (3/2) x² = 0 ([dbl_rel]) and the next point (l² − 2x, (l x − y) − l x2) ([dbl_next]); an
    addition of Q has l (xq − x) − (yq − y) = 0 ([add_rel]) and (l² − x − xq, (l x − y) − l x2) ([add_next]).  Over
    any field: if y ≠ 0 the doubling is T + T ([step_dbl]); if T ≠ Q the addition is T + Q ([step_add]).

    On E'(F_p2) (#E' = r(2p − r) = L0⋯L4, odd: [Counts.twist_odd]): no point has y = 0 ([no_2tors]).  A point of
    order d: [a] P = [c] P gives d | a − c ([scal_eq]).  Along the 86 doublings and ±B additions, T = [k] B for
    [Counts.kend]'s k, as T ≠ ±B there ([Counts.additions_avoid_q]: gcd(k ∓ 1, #E') = 1), so T = [6x + 2] B before
    F1 ([loop86]).  On a prime component of B (order l, ψ = [μ] there: [GroupOrders.psi_eigen]), F1's T = ψ(B)
    would give l | 6x + 2 − μ, F2's T = −ψ²(B) l | 6x + 2 + μ + μ² ([Counts.frob_avoid]), and the end check
    l | 6x + 2 + μ − μ² + μ³, which only l = r can ([Counts.end_avoid]).  So a run of [STEPS] whose relations hold
    is the group law at every step ([steps_good]), and if it ends at −ψ³(B), [r] B = O ([steps_g2]). *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div prime ssralg.
From mathcomp Require Import fingroup poly qpoly qfpoly zmodp finalg ring_tactic.
From BN254 Require Import Arith.Constants Math.BN254 Math.Fields Math.Curves Math.Frobenius Math.GroupData.
From BN254 Require Math.Constants Math.GroupOrders Algebra.Counts Pairing.Relations.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (kind, KD, KAp, KAm, KF1, KF2, STEPS).
Local Open Scope ring_scope.

(** ** One step, over any field *)
Section Step.
Variable K : fieldType.
Hypothesis H2 : (2%:R : K) != 0.

Definition dbl_rel (T : K * K) (l : K) : K := l * T.2 - 3%:R / 2%:R * T.1 ^+ 2.
Definition dbl_next (T : K * K) (l : K) : K * K :=
  (l * l - 2%:R * T.1, (l * T.1 - T.2) - l * (l * l - 2%:R * T.1)).
Definition add_rel (Q T : K * K) (l : K) : K := l * (Q.1 - T.1) - (Q.2 - T.2).
Definition add_next (Q T : K * K) (l : K) : K * K :=
  (l * l - T.1 - Q.1, (l * T.1 - T.2) - l * (l * l - T.1 - Q.1)).

Theorem step_dbl T l : T.2 != 0 -> dbl_rel T l = 0 -> add (Some T) (Some T) = Some (dbl_next T l).
Proof.
  case: T => x y Hy Hr.
  have El : l = dbl_l (x, y) := iffLR (@slope_dbl_iff K (x, y) l Hy) Hr.
  rewrite /add. cbn [fst snd]. rewrite eqxx [y == - y]eq_sym (neg_neq H2 Hy).
  congr Some. rewrite /aff_dbl /dbl_next /dbl_x. cbn [fst snd]. rewrite -El.
  congr (_, _); ring.
Qed.

Theorem add_xneq Q T l : T <> Q -> add_rel Q T l = 0 -> T.1 != Q.1.
Proof.
  case: T => x y; case: Q => xb yb Hne Hr. cbn [fst snd].
  apply/eqP => Ex. apply: Hne. rewrite Ex. move: Hr. rewrite /add_rel. cbn [fst snd].
  rewrite Ex subrr mulr0 sub0r => /eqP. rewrite oppr_eq0 subr_eq0 => /eqP ->. by [].
Qed.

Theorem step_add Q T l : T <> Q -> add_rel Q T l = 0 -> add (Some T) (Some Q) = Some (add_next Q T l).
Proof.
  move=> Hne Hr. have Hx := add_xneq Hne Hr. move: Hx Hr.
  case: T {Hne} => x y; case: Q => xb yb /= Hx Hr.
  rewrite /add. cbn [fst snd]. rewrite (negbTE Hx). congr Some.
  have El : l = add_l (x, y) (xb, yb) := iffLR (@slope_add_iff K (x, y) (xb, yb) l Hx) Hr.
  rewrite /aff_add /add_next /add_x. cbn [fst snd]. rewrite -El.
  congr (_, _); ring.
Qed.
End Step.

(** ** Points of E'(F_p2) *)
Local Notation H2n := Math.GroupOrders.two2_neq0.
Local Notation H3n := Math.Constants.three2_neq0.
Local Notation Hbn := Math.GroupOrders.b2_neq0.
Local Notation oc2 := (oc b2).
Local Notation psio := Math.GroupOrders.psio.
Local Notation NN := Math.GroupOrders.NN.

Lemma oc_mulp n P : oc2 P -> oc2 (mulp n P).
Proof.
  move=> HP. elim: n => [|n IH]; first by [].
  rewrite Math.GroupOrders.mulpS. exact: (@oc_add _ b2 H2n _ _ HP IH).
Qed.

Lemma mulp_add m n P : oc2 P -> mulp (m + n) P = add (mulp m P) (mulp n P).
Proof.
  move=> HP. elim: m => [|m IH]; first by rewrite add0n.
  rewrite addSn !Math.GroupOrders.mulpS IH. by rewrite (addA H2n H3n Hbn HP (oc_mulp m HP) (oc_mulp n HP)).
Qed.

Lemma mulp_mul m n P : oc2 P -> mulp (m * n) P = mulp n (mulp m P).
Proof.
  move=> HP. elim: n => [|n IH]; first by rewrite muln0.
  by rewrite mulnS mulp_add // IH Math.GroupOrders.mulpS.
Qed.

Lemma add4 P Q R S : oc2 P -> oc2 Q -> oc2 R -> oc2 S -> add (add P Q) (add R S) = add (add P R) (add Q S).
Proof.
  move=> HP HQ HR HS. have A := addA H2n H3n Hbn. have Ad := @oc_add _ b2 H2n.
  rewrite -(A _ _ _ HP HQ (Ad _ _ HR HS)) (A _ _ _ HQ HR HS) (addC HQ HR) -(A _ _ _ HR HQ HS).
  by rewrite (A _ _ _ HP HR (Ad _ _ HQ HS)).
Qed.

Lemma mulp_addp n P Q : oc2 P -> oc2 Q -> mulp n (add P Q) = add (mulp n P) (mulp n Q).
Proof.
  move=> HP HQ. elim: n => [|n IH]; first by [].
  rewrite !Math.GroupOrders.mulpS IH. exact: (add4 HP HQ (oc_mulp n HP) (oc_mulp n HQ)).
Qed.

Lemma mulp_neg n P : oc2 P -> mulp n (neg P) = neg (mulp n P).
Proof.
  move=> HP. elim: n => [|n IH]; first by [].
  by rewrite !Math.GroupOrders.mulpS IH (neg_add H2n HP (oc_mulp n HP)).
Qed.

Lemma oc_psio P : oc2 P -> oc2 (psio P).
Proof. case: P => [p|] //=. exact: psi_on. Qed.

Lemma psio_neg P : psio (neg P) = neg (psio P).
Proof.
  case: P => [[x y]|] //=. rewrite /psi /=. by rewrite Math.GroupOrders.frobN mulNr.
Qed.

Lemma add_negr P Q : oc2 P -> oc2 Q -> P = neg Q -> add P Q = None.
Proof. move=> HP HQ ->. by rewrite (addC (oc_neg HQ) HQ) addN. Qed.

(** ** Orders *)
Lemma card_NN : #|[set P : option (F2 * F2) | ocb b2 P]| = NN.
Proof. exact: Math.GroupOrders.card_E'_NN. Qed.

Lemma ord_ex P : oc2 P -> exists d, is_order P d /\ (d %| NN)%N.
Proof.
  move=> HP. have HP' : ocb b2 P by apply/ocP.
  have Hdc := order_dvd_card H2n H3n Hbn (exist _ P HP').
  set d := (X in (X %| _)%N) in Hdc. exists d. split.
  - exact/(is_orderP H2n H3n Hbn HP').
  - by rewrite -card_NN.
Qed.

Lemma mulp_none n : mulp n (None : option (F2 * F2)) = None.
Proof. by elim: n => [|n IH] //; rewrite Math.GroupOrders.mulpS IH. Qed.

Lemma mulp_NN P : oc2 P -> mulp NN P = None.
Proof.
  move=> HP. case: (ord_ex HP) => d [Hd /dvdnP [m ->]]. rewrite mulnC mulp_mul //.
  have -> : mulp d P = None by apply/Hd; exact: dvdnn.
  exact: mulp_none.
Qed.

Lemma ord_one (P : option (F2 * F2)) d : is_order P d -> d = 1%N -> P = None.
Proof. move=> Hd E. have H1 : mulp 1 P = None by apply/Hd; rewrite E. by move: H1; rewrite /mulp /= addp0. Qed.

Lemma scal_le P d a c : oc2 P -> is_order P d -> (c <= a)%N -> mulp a P = mulp c P ->
  (Z.of_nat d | Z.of_nat a - Z.of_nat c)%Z.
Proof.
  move=> HP Hd Hca E. have Ea : a = (a - c + c)%N by rewrite subnK.
  rewrite Ea mulp_add // in E.
  have Hz : mulp (a - c) P = None := add_idl H2n H3n Hbn (oc_mulp _ HP) (oc_mulp _ HP) E.
  have /dvdnP [m Em] := proj1 (Hd _) Hz. exists (Z.of_nat m).
  rewrite -Math.GroupOrders.Z_of_nat_muln -Em -minusE Nat2Z.inj_sub //. exact/leP.
Qed.

Lemma scal_eq P d a c : oc2 P -> is_order P d -> mulp a P = mulp c P -> (Z.of_nat d | Z.of_nat a - Z.of_nat c)%Z.
Proof.
  move=> HP Hd E. case: (leqP c a) => H; first exact: (scal_le HP Hd H E).
  have := scal_le HP Hd (ltnW H) (esym E). move=> [m Em]. exists (- m)%Z. lia.
Qed.

(** #E' = TW, as integers. *)
Lemma tw_NN : Z.of_nat NN = Counts.TW.
Proof. by rewrite Counts.tw_primes /Math.GroupOrders.NN Math.GroupOrders.Z_of_nat_mul5. Qed.

(** No point of E' has y = 0: it would have order 2, and #E' is odd. *)
Lemma no_2tors x : ~ on_curve b2 (x, 0).
Proof.
  move=> Hc. pose P := Some (x, 0 : F2). have HPo : oc2 P := Hc. have HP : ocb b2 P by apply/ocP.
  have H2P : mulp 2 P = None.
  { have -> : mulp 2 P = if x == x then (if (0 : F2) == - 0 then None else Some (aff_dbl (x, 0)))
      else Some (aff_add (x, 0) (x, 0)) by [].
    by rewrite eqxx oppr0 eqxx. }
  have Hord := order_prime H2n H3n Hbn HP (l := 2) isT ltac:(discriminate) H2P.
  have Hd := order_dvd_card H2n H3n Hbn (exist _ P HP). rewrite Hord card_NN in Hd.
  case/dvdnP: Hd => m Em. have := Counts.twist_odd. rewrite -tw_NN Em Math.GroupOrders.Z_of_nat_muln Z.odd_mul.
  by rewrite andbF.
Qed.

(** [k] B = [q] B, with gcd(k − q, #E') = 1, puts B at O. *)
Lemma coprime_zero P (z : Z) : oc2 P -> Z.gcd z Counts.TW = 1%Z ->
  (forall d, is_order P d -> (Z.of_nat d | z)%Z) -> P = None.
Proof.
  move=> HP Hg Hz. case: (ord_ex HP) => d [Hd HdN]. apply: (ord_one Hd).
  have D1 := Hz d Hd.
  have D2 : (Z.of_nat d | Counts.TW)%Z by rewrite -tw_NN; case/dvdnP: HdN => m ->;
    exists (Z.of_nat m); exact: Math.GroupOrders.Z_of_nat_muln.
  have D := Z.gcd_greatest _ _ _ D1 D2. rewrite Hg in D.
  have := Z.divide_1_r_nonneg _ (Nat2Z.is_nonneg _) D. move=> E. apply: Nat2Z.inj. by rewrite E.
Qed.

(** ** Prime components *)
Lemma eigen_EIGEN L MU : List.In (L, MU) Math.GroupOrders.psi_eigen_table -> List.In (Zpos L, Zpos MU) Counts.EIGEN.
Proof.
  rewrite /Math.GroupOrders.psi_eigen_table /Counts.EIGEN /=.
  by case=> [[<- <-]|[[<- <-]|[[<- <-]|[[<- <-]|[[<- <-]|[]]]]]]; auto 6.
Qed.

Lemma eigen_prime L MU : List.In (L, MU) Math.GroupOrders.psi_eigen_table -> prime (Pos.to_nat L).
Proof.
  case: Math.GroupOrders.lps => l1 [l2 [l3 l4]]. have l0 := Math.GroupOrders.lp0.
  rewrite /Math.GroupOrders.psi_eigen_table /=.
  case=> [[<- _]|[[<- _]|[[<- _]|[[<- _]|[[<- _]|[]]]]]]; exact: Math.GroupOrders.prime_pos.
Qed.

(** Over variables: [Euclid_dvdM] next to [Pos.to_nat] of a constant segfaults. *)
Lemma dvd_prod5 l (a c d e f : nat) : prime l -> (l %| a * c * d * e * f)%N ->
  [|| [|| [|| [|| l %| a | l %| c] | l %| d] | l %| e] | l %| f]%N.
Proof. move=> lp. by rewrite !Euclid_dvdM. Qed.

Lemma NN_def : NN = (Pos.to_nat L0 * Pos.to_nat L1 * Pos.to_nat L2 * Pos.to_nat L3 * Pos.to_nat L4)%N.
Proof. reflexivity. Qed.

(** A prime factor of #E' is one of the table's. *)
Lemma prime_NN l : prime l -> (l %| NN)%N -> exists MU, List.In (Z.to_pos (Z.of_nat l), MU) Math.GroupOrders.psi_eigen_table /\
  l = Pos.to_nat (Z.to_pos (Z.of_nat l)).
Proof.
  case: Math.GroupOrders.lps => l1 [l2 [l3 l4]]. have l0 := Math.GroupOrders.lp0.
  move=> lp. rewrite NN_def => /(dvd_prod5 lp).
  have Hc (L : positive) : Znumtheory.prime (Zpos L) -> (l %| Pos.to_nat L)%N -> l = Pos.to_nat L.
  { move=> HL. rewrite (dvdn_prime2 lp (Math.GroupOrders.prime_pos HL)). by move/eqP. }
  have Ez (L : positive) : l = Pos.to_nat L -> Z.to_pos (Z.of_nat l) = L by move=> ->; rewrite positive_nat_Z.
  case/orP => [/orP [/orP [/orP [H|H]|H]|H]|H].
  - move: (Hc _ l0 H) => E. exists MU0. rewrite (Ez _ E) -E. by split; [left|].
  - move: (Hc _ l1 H) => E. exists MU1. rewrite (Ez _ E) -E. by split; [right; left|].
  - move: (Hc _ l2 H) => E. exists MU2. rewrite (Ez _ E) -E. by split; [do 2 right; left|].
  - move: (Hc _ l3 H) => E. exists MU3. rewrite (Ez _ E) -E. by split; [do 3 right; left|].
  - move: (Hc _ l4 H) => E. exists MU4. rewrite (Ez _ E) -E. by split; [do 4 right; left|].
Qed.

Lemma NN_gt0 : (0 < NN)%N.
Proof.
  have G (a c d e f : positive) : (0 < Pos.to_nat a * Pos.to_nat c * Pos.to_nat d * Pos.to_nat e * Pos.to_nat f)%N.
  { by rewrite !muln_gt0 !(introT ltP (Pos2Nat.is_pos _)). }
  rewrite NN_def. exact: G.
Qed.

Section Component.
Variables (B : option (F2 * F2)) (d : nat).
Hypotheses (HB : oc2 B) (Hd : is_order B d) (HdN : (d %| NN)%N).

(** For a prime l of B's order: Y = [d/l] B has order l and ψ(Y) = [μ] Y. *)
Lemma component l : prime l -> (l %| d)%N -> exists L MU, List.In (L, MU) Math.GroupOrders.psi_eigen_table /\
  l = Pos.to_nat L /\ is_order (mulp (d %/ l) B) l /\ psio (mulp (d %/ l) B) = mulp (Pos.to_nat MU) (mulp (d %/ l) B).
Proof.
  move=> lp ld. have [MU [HT El]] := prime_NN lp (dvdn_trans ld HdN).
  set L := Z.to_pos (Z.of_nat l) in HT El. exists L, MU. split; first exact: HT. split; first exact: El.
  have HY : oc2 (mulp (d %/ l) B) := oc_mulp _ HB.
  have HlY : mulp l (mulp (d %/ l) B) = None.
  { rewrite -mulp_mul // divnK //. apply/Hd. exact: dvdnn. }
  have Hd0 : (0 < d)%N.
  { rewrite lt0n. apply/eqP => E. move: HdN. rewrite E dvd0n => /eqP E0. move: NN_gt0. by rewrite E0. }
  have Y0 : mulp (d %/ l) B <> None.
  { move=> /(proj1 (Hd _)) H.
    have Hq : (0 < d %/ l)%N by rewrite divn_gt0 ?prime_gt0 // dvdn_leq.
    have := dvdn_leq Hq H. by rewrite leqNgt (ltn_Pdiv (prime_gt1 lp) Hd0). }
  split; first exact: (is_order_prime H2n H3n Hbn (iffLR (ocP _ _) HY) lp Y0 HlY).
  have HlY' : mulp (Pos.to_nat L) (mulp (d %/ l) B) = None by rewrite -El.
  exact: (Math.GroupOrders.psi_eigen HT HY HlY').
Qed.
End Component.

(** ** Killing the components *)
Lemma no_prime_one d : (0 < d)%N -> (forall l, prime l -> (l %| d)%N -> False) -> d = 1%N.
Proof.
  move=> d0 H. case: (ltngtP d 1) => // [Hlt|Hgt]; first by move: d0; rewrite ltnNge -ltnS Hlt.
  case: (H _ (pdiv_prime Hgt) (pdiv_dvd d)).
Qed.

Lemma coprime_of_primes d M : (0 < M)%N -> (forall q, prime q -> (q %| d)%N -> (q %| M)%N -> False) -> coprime d M.
Proof.
  move=> M0 H. rewrite /coprime. apply/eqP. apply: no_prime_one; first by rewrite gcdn_gt0 M0 orbT.
  move=> q qp qg. apply: (H q qp); [exact: dvdn_trans qg (dvdn_gcdl d M) | exact: dvdn_trans qg (dvdn_gcdr d M)].
Qed.

Lemma mulp_comm c k P : oc2 P -> mulp c (mulp k P) = mulp k (mulp c P).
Proof. move=> HP. by rewrite -!mulp_mul // mulnC. Qed.

Lemma Zdiv_mod (l : positive) (z : Z) : (Z.of_nat (Pos.to_nat l) | z)%Z -> (z mod Zpos l = 0)%Z.
Proof. rewrite positive_nat_Z. move=> H. exact: (proj2 (Z.mod_divide z (Zpos l) ltac:(discriminate)) H). Qed.

Lemma mu_Z (m : positive) : Z.of_nat (Pos.to_nat m) = Zpos m. Proof. exact: positive_nat_Z. Qed.

Section Kill.
Variable k : nat.
Hypothesis Hk : Z.of_nat k = (6 * Relations.BN_X + 2)%Z.
Variable B : option (F2 * F2).
Hypotheses (HB : oc2 B) (B0 : B <> None).

Lemma kill_all (R : option (F2 * F2) -> Prop) :
  (forall c, R B -> R (mulp c B)) ->
  (forall L MU Y, List.In (L, MU) Math.GroupOrders.psi_eigen_table -> oc2 Y -> is_order Y (Pos.to_nat L) ->
     psio Y = mulp (Pos.to_nat MU) Y -> R Y -> False) ->
  ~ R B.
Proof.
  move=> Hc Hk' HR. case: (ord_ex HB) => d [Hd HdN]. apply: B0. apply: (ord_one Hd).
  apply: no_prime_one.
  - rewrite lt0n. apply/eqP => E. move: HdN. rewrite E dvd0n => /eqP E0. move: NN_gt0. by rewrite E0.
  - move=> l lp ld. have [L [MU [HT [El [HY HP]]]]] := component HB Hd HdN lp ld.
    have HY' : is_order (mulp (d %/ l) B) (Pos.to_nat L) by rewrite -El.
    exact: (Hk' L MU _ HT (oc_mulp _ HB) HY' HP (Hc _ HR)).
Qed.

(** F1: T = [6x + 2] B is not psi(B). *)
Theorem f1_neq : mulp k B <> psio B.
Proof.
  apply: (kill_all (R := fun Y => mulp k Y = psio Y)).
  - move=> c E. by rewrite -mulp_comm // E Math.GroupOrders.psio_mulp.
  - move=> L MU Y HT HY Ho HP E. rewrite HP in E.
    have D := scal_eq HY Ho E. rewrite Hk (mu_Z MU) in D.
    exact: (proj1 (Counts.frob_avoid _ _ (eigen_EIGEN HT)) (Zdiv_mod D)).
Qed.

Lemma psio2 MU Y : oc2 Y -> psio Y = mulp (Pos.to_nat MU) Y ->
  psio (psio Y) = mulp (Pos.to_nat MU * Pos.to_nat MU) Y.
Proof. move=> HY HP. by rewrite HP Math.GroupOrders.psio_mulp HP -mulp_mul. Qed.

Lemma psio3 MU Y : oc2 Y -> psio Y = mulp (Pos.to_nat MU) Y ->
  psio (psio (psio Y)) = mulp (Pos.to_nat MU * Pos.to_nat MU * Pos.to_nat MU) Y.
Proof.
  move=> HY HP. rewrite (psio2 HY HP) Math.GroupOrders.psio_mulp HP -mulp_mul //.
  by rewrite mulnA.
Qed.

Lemma Z_mu2 (m : positive) : Z.of_nat (Pos.to_nat m * Pos.to_nat m)%N = (Zpos m * Zpos m)%Z.
Proof. by rewrite Math.GroupOrders.Z_of_nat_muln mu_Z. Qed.

Lemma Z_mu3 (m : positive) : Z.of_nat (Pos.to_nat m * Pos.to_nat m * Pos.to_nat m)%N = (Zpos m * Zpos m * Zpos m)%Z.
Proof. by rewrite !Math.GroupOrders.Z_of_nat_muln mu_Z. Qed.

Lemma oc_psio2 Y : oc2 Y -> oc2 (psio (psio Y)). Proof. by move=> HY; do 2 apply: oc_psio. Qed.

(** F2: T + psi(B) is not -psi^2(B). *)
Theorem f2_neq : add (mulp k B) (psio B) <> neg (psio (psio B)).
Proof.
  move=> E0. have RB : add (add (mulp k B) (psio B)) (psio (psio B)) = None.
  { apply: (add_negr (@oc_add _ b2 H2n _ _ (oc_mulp k HB) (oc_psio HB)) (oc_psio2 HB)). exact: E0. }
  apply: (kill_all (R := fun Y => add (add (mulp k Y) (psio Y)) (psio (psio Y)) = None)) RB.
  - move=> c E. have Hm := oc_mulp k HB. have Hp := oc_psio HB. have Hq := oc_psio2 HB.
    have Hs := @oc_add _ b2 H2n.
    rewrite -mulp_comm // !Math.GroupOrders.psio_mulp -(mulp_addp c Hm Hp) -(mulp_addp c (Hs _ _ Hm Hp) Hq) E.
    exact: mulp_none.
  - move=> L MU Y HT HY Ho HP E. rewrite (psio2 HY HP) HP -!mulp_add // in E.
    have D := proj1 (Ho _) E. have /dvdnP [m Em] := D.
    have Dz : (Z.of_nat (Pos.to_nat L) | Z.of_nat (k + Pos.to_nat MU + Pos.to_nat MU * Pos.to_nat MU))%Z.
    { rewrite Em. exists (Z.of_nat m). exact: Math.GroupOrders.Z_of_nat_muln. }
    rewrite !Nat2Z.inj_add Hk (mu_Z MU) Z_mu2 in Dz.
    exact: (proj2 (Counts.frob_avoid _ _ (eigen_EIGEN HT)) (Zdiv_mod Dz)).
Qed.
End Kill.

Lemma dvd_prod4 q (a c e f : nat) : prime q -> (q %| a * c * e * f)%N -> [|| [|| [|| q %| a | q %| c] | q %| e] | q %| f]%N.
Proof. move=> qp. by rewrite !Euclid_dvdM. Qed.

Lemma prod5_split (a c d e f : nat) : (a * c * d * e * f = a * (c * d * e * f))%N.
Proof. by rewrite !mulnA. Qed.

Lemma gauss5 d (a c e f g : nat) : coprime d (c * e * f * g) -> (d %| a * c * e * f * g)%N -> (d %| a)%N.
Proof. move=> Hc. by rewrite prod5_split Gauss_dvdl. Qed.

Lemma L0_not_dvd : ~~ (Pos.to_nat L0 %| Pos.to_nat L1 * Pos.to_nat L2 * Pos.to_nat L3 * Pos.to_nat L4)%N.
Proof.
  case: Math.GroupOrders.lps => l1 [l2 [l3 l4]]. have l0 := Math.GroupOrders.prime_pos Math.GroupOrders.lp0.
  apply/negP => /(dvd_prod4 l0).
  have Ne (L : positive) : Znumtheory.prime (Zpos L) -> L0 <> L -> ~~ (Pos.to_nat L0 %| Pos.to_nat L)%N.
  { move=> HL Hne. rewrite (dvdn_prime2 l0 (Math.GroupOrders.prime_pos HL)). apply/eqP => /Pos2Nat.inj. exact: Hne. }
  (* no [rewrite]: matching one divisibility against another unfolds the primes to unary *)
  move=> /orP [/orP [/orP [H|H]|H]|H].
  - exact: (elimN idP (Ne _ l1 ltac:(discriminate)) H).
  - exact: (elimN idP (Ne _ l2 ltac:(discriminate)) H).
  - exact: (elimN idP (Ne _ l3 ltac:(discriminate)) H).
  - exact: (elimN idP (Ne _ l4 ltac:(discriminate)) H).
Qed.

(** The end check: T + psi(B) - psi^2(B) = -psi^3(B) leaves only B's r-component: [r] B = O. *)
Section End.
Variable k : nat.
Hypothesis Hk : Z.of_nat k = (6 * Relations.BN_X + 2)%Z.

Definition end_rel (Y : option (F2 * F2)) : Prop :=
  add (add (mulp k Y) (psio Y)) (neg (psio (psio Y))) = neg (psio (psio (psio Y))).

Lemma end_rel_mulp c Y : oc2 Y -> end_rel Y -> end_rel (mulp c Y).
Proof.
  rewrite /end_rel => HY E. have Hm := oc_mulp k HY. have Hp := oc_psio HY. have Hq := oc_psio2 HY.
  have Hs := @oc_add _ b2 H2n.
  rewrite -mulp_comm // !Math.GroupOrders.psio_mulp -mulp_neg // -(mulp_addp c Hm Hp).
  rewrite -(mulp_addp c (Hs _ _ Hm Hp) (oc_neg Hq)) E mulp_neg //. do 3 apply: oc_psio. exact: HY.
Qed.

Lemma end_comp L MU Y : List.In (L, MU) Math.GroupOrders.psi_eigen_table -> oc2 Y -> is_order Y (Pos.to_nat L) ->
  psio Y = mulp (Pos.to_nat MU) Y -> end_rel Y -> Y <> None -> L = L0.
Proof.
  move=> HT HY Ho HP E Y0. case: (Pos.eq_dec L L0) => // Hne. exfalso.
  rewrite /end_rel (psio3 HY HP) (psio2 HY HP) HP -mulp_add // in E.
  set m1 := (k + Pos.to_nat MU)%N in E. set m2 := (Pos.to_nat MU * Pos.to_nat MU)%N in E.
  set m3 := (Pos.to_nat MU * Pos.to_nat MU * Pos.to_nat MU)%N in E.
  have H1 := oc_mulp m1 HY. have H2 := oc_mulp m2 HY. have H3 := oc_mulp m3 HY.
  have A := addA H2n H3n Hbn.
  have E1 : add (add (mulp m1 Y) (mulp m3 Y)) (neg (mulp m2 Y)) = None.
  { rewrite -(A _ _ _ H1 H3 (oc_neg H2)) (addC H3 (oc_neg H2)) (A _ _ _ H1 (oc_neg H2) H3).
    apply: (add_negr (@oc_add _ b2 H2n _ _ H1 (oc_neg H2)) H3). exact: E. }
  have E2 := add_eq0 H2n H3n Hbn (@oc_add _ b2 H2n _ _ H1 H3) (oc_neg H2) E1.
  have E3 : mulp (m1 + m3) Y = mulp m2 Y.
  { rewrite mulp_add //. by rewrite -[mulp m2 Y]negK E2 negK. }
  have D := scal_eq HY Ho E3.
  rewrite /m1 /m2 /m3 !Nat2Z.inj_add Hk (mu_Z MU) Z_mu2 Z_mu3 in D.
  have D' : (Z.of_nat (Pos.to_nat L) | 6 * Relations.BN_X + 2 + Zpos MU - Zpos MU * Zpos MU +
                                        Zpos MU * Zpos MU * Zpos MU)%Z.
  { move: D. by have -> : (6 * Relations.BN_X + 2 + Zpos MU + Zpos MU * Zpos MU * Zpos MU - Zpos MU * Zpos MU =
                         6 * Relations.BN_X + 2 + Zpos MU - Zpos MU * Zpos MU + Zpos MU * Zpos MU * Zpos MU)%Z by lia. }
  apply: (Counts.end_avoid _ _ (eigen_EIGEN HT) _ (Zdiv_mod D')). by move=> [].
Qed.

Theorem end_g2 B : oc2 B -> end_rel B -> mulp (Pos.to_nat L0) B = None.
Proof.
  move=> HB E. case: (ord_ex HB) => d [Hd HdN]. apply/Hd.
  have Hp q : prime q -> (q %| d)%N -> q = Pos.to_nat L0.
  { move=> qp qd. have [L [MU [HT [El [HY HP]]]]] := component HB Hd HdN qp qd.
    have HY' : is_order (mulp (d %/ q) B) (Pos.to_nat L) by rewrite -El.
    have Y0 : mulp (d %/ q) B <> None.
    { move=> Y0. have := proj1 (HY' 1%N). rewrite Y0 /mulp /= => /(_ erefl).
      rewrite dvdn1 -El => /eqP E1. by move: qp; rewrite E1. }
    rewrite El. congr Pos.to_nat. exact: (end_comp HT (oc_mulp _ HB) HY' HP (end_rel_mulp _ HB E) Y0). }
  have Hc : coprime d (Pos.to_nat L1 * Pos.to_nat L2 * Pos.to_nat L3 * Pos.to_nat L4).
  { apply: coprime_of_primes.
    - have G (a c e f : positive) : (0 < Pos.to_nat a * Pos.to_nat c * Pos.to_nat e * Pos.to_nat f)%N.
      { by rewrite !muln_gt0 !(introT ltP (Pos2Nat.is_pos _)). }
      exact: G.
    - move=> q qp qd qM. move: qM. rewrite (Hp q qp qd). by move: L0_not_dvd => /negbTE ->. }
  move: HdN. rewrite NN_def => HdN'. exact: (gauss5 Hc HdN').
Qed.
End End.

(** ** The loop *)
Definition qpt (B : F2 * F2) (kd : kind) : F2 * F2 :=
  match kd with
  | KD | KAp => B
  | KAm => (B.1, - B.2)
  | KF1 => psi B
  | KF2 => ((psi (psi B)).1, - (psi (psi B)).2)
  end.

Definition step : Type := (kind * F2 * (F2 * F2))%type.

Definition step_ok (B T : F2 * F2) (s : step) : Prop :=
  let: (kd, l, T') := s in
  match kd with
  | KD => dbl_rel T l = 0 /\ T' = dbl_next T l
  | _ => add_rel (qpt B kd) T l = 0 /\ T' = add_next (qpt B kd) T l
  end.

(** Each step is the group law: a doubling at y <> 0, an addition at x <> xq. *)
Definition step_good (B T : F2 * F2) (s : step) : bool :=
  match s.1.1 with KD => T.2 != 0 | kd => T.1 != (qpt B kd).1 end.

Fixpoint steps_ok (B T : F2 * F2) (ss : seq step) : Prop :=
  match ss with [::] => True | s :: ss' => step_ok B T s /\ steps_ok B s.2 ss' end.

Fixpoint steps_good (B T : F2 * F2) (ss : seq step) : Prop :=
  match ss with [::] => True | s :: ss' => step_good B T s /\ steps_good B s.2 ss' end.

Definition kinds (ss : seq step) : seq kind := map (fun s : step => s.1.1) ss.
Definition last_pt (T : F2 * F2) (ss : seq step) : F2 * F2 := last T (map (fun s : step => s.2) ss).

Lemma last_cons T s ss : last_pt T (s :: ss) = last_pt s.2 ss. Proof. by []. Qed.
Lemma kinds_cons s ss : kinds (s :: ss) = s.1.1 :: kinds ss. Proof. by []. Qed.

Lemma last_pt_cat T s1 s2 : last_pt T (s1 ++ s2) = last_pt (last_pt T s1) s2.
Proof. by rewrite /last_pt map_cat last_cat. Qed.

Lemma steps_ok_cat B T s1 s2 : steps_ok B T (s1 ++ s2) -> steps_ok B T s1 /\ steps_ok B (last_pt T s1) s2.
Proof. elim: s1 T => [|s s1 IH] T //= [H1 /IH [H2 H3]]. by split. Qed.

Lemma steps_good_cat B T s1 s2 : steps_good B T s1 -> steps_good B (last_pt T s1) s2 -> steps_good B T (s1 ++ s2).
Proof. elim: s1 T => [|s s1 IH] T //= [H1 H2] H3. split => //. exact: IH. Qed.

Lemma app_cat (A : Type) (l1 l2 : list A) : (l1 ++ l2)%list = l1 ++ l2.
Proof. by elim: l1 => //= x l1 ->. Qed.

Lemma split_last (ss : seq step) l1 a b : kinds ss = l1 ++ [:: a; b] ->
  exists ss1 s1 s2, [/\ ss = ss1 ++ [:: s1; s2], kinds ss1 = l1, s1.1.1 = a & s2.1.1 = b].
Proof.
  elim: l1 ss => [|x l1 IH] [|s ss] //=.
  - case: ss => [|s2 [|s3 ss]] //= [E1 E2]. by exists [::], s, s2.
  - case=> Ex /IH [ss1 [s1 [s2 [-> E1 E2 E3]]]]. exists (s :: ss1), s1, s2. by rewrite /= Ex E1.
Qed.

Lemma mulp1 (P : option (F2 * F2)) : mulp 1 P = P. Proof. by rewrite /mulp /= addp0. Qed.

Lemma Z_to_nat_add (a c : Z) : (0 <= a)%Z -> (0 <= c)%Z -> Z.to_nat (a + c) = (Z.to_nat a + Z.to_nat c)%N.
Proof. move=> Ha Hc. by rewrite Z2Nat.inj_add // plusE. Qed.

Section Loop.
Variable B : F2 * F2.
Hypothesis HB : on_curve b2 B.
Let HBo : oc2 (Some B) := HB.

Lemma oc_T k T : Some T = mulp k (Some B) -> on_curve b2 T.
Proof. move=> E. have := oc_mulp k HBo. by rewrite -E. Qed.

Lemma y_neq0 T : on_curve b2 T -> T.2 != 0.
Proof. case: T => x y HT. apply/eqP => /= H0. apply: (no_2tors (x := x)). by rewrite -H0. Qed.

(** [k] B = [q] B with gcd(k - q, #E') = 1 is impossible. *)
Lemma not_eq_scal (z : Z) : Z.gcd z Counts.TW = 1%Z -> (forall d, is_order (Some B) d -> (Z.of_nat d | z)%Z) -> False.
Proof. move=> Hg H. by have := coprime_zero HBo Hg H. Qed.

Theorem loop86 : forall ss (k : Z) T, (1 <= k)%Z -> Some T = mulp (Z.to_nat k) (Some B) -> steps_ok B T ss ->
  forallb (fun kd => match kd with KF1 | KF2 => false | _ => true end) (kinds ss) ->
  (forall kq, List.In kq (Counts.kadds k (kinds ss)) -> Z.gcd (kq.1 - kq.2) Counts.TW = 1%Z /\ (1 <= kq.1 + kq.2)%Z) ->
  steps_good B T ss /\ Some (last_pt T ss) = mulp (Z.to_nat (Counts.kend k (kinds ss))) (Some B).
Proof.
  elim=> [|[[kd l] T'] ss IH] k T Hk ET; first by [].
  rewrite last_cons kinds_cons. cbn [fst snd steps_ok steps_good]. move=> [Hs Hss] Hall Hq.
  have HT := oc_T ET. have HTo : oc2 (Some T) := HT.
  case: kd Hs Hall Hq => [] [Hr ET'] Hall Hq //; cbn [Counts.kadds Counts.kend] in Hq |- *;
    rewrite ET' in Hss *; cbn [fst snd].
  - (* doubling *)
    have Hy := y_neq0 HT.
    have ET2 : Some (dbl_next T l) = mulp (Z.to_nat (2 * k)) (Some B).
    { rewrite -(step_dbl H2n Hy Hr) ET -mulp_add //. congr mulp.
      have -> : (2 * k = k + k)%Z by lia. rewrite Z_to_nat_add //; lia. }
    have [G E] := IH (2 * k)%Z _ ltac:(lia) ET2 Hss Hall Hq.
    by split; first split.
  - (* A+ *)
    have [Hg Hpos] := Hq _ (or_introl erefl). cbn [fst snd] in Hg; cbn [fst snd] in Hpos.
    have HTB : T <> B.
    { move=> E. apply: (not_eq_scal Hg) => d Hd. have := scal_eq HBo Hd (a := Z.to_nat k) (c := 1).
      rewrite -ET mulp1 E => /(_ erefl). rewrite Z2Nat.id; [lia | exact: id]. }
    have ET2 : Some (add_next B T l) = mulp (Z.to_nat (k + 1)) (Some B).
    { rewrite -(step_add HTB Hr) ET Z_to_nat_add //; try lia. by rewrite mulp_add // mulp1. }
    have [G E] := IH (k + 1)%Z _ ltac:(lia) ET2 Hss Hall (fun kq H => Hq kq (or_intror H)).
    have Hx := add_xneq HTB Hr. by split; first split.
  - (* A- *)
    have [Hg Hpos] := Hq _ (or_introl erefl). cbn [fst snd] in Hg; cbn [fst snd] in Hpos.
    have HTB : T <> (B.1, - B.2).
    { move=> E. apply: (not_eq_scal Hg) => d Hd.
      have E0 : mulp (Z.to_nat k + 1) (Some B) = None.
      { rewrite mulp_add // mulp1 -ET E. exact: (add_negr (oc_neg HBo) HBo erefl). }
      have := proj1 (Hd _) E0. case/dvdnP => m Em. exists (Z.of_nat m).
      rewrite -Math.GroupOrders.Z_of_nat_muln -Em Nat2Z.inj_add Z2Nat.id; lia. }
    have ET2 : Some (add_next (B.1, - B.2) T l) = mulp (Z.to_nat (k - 1)) (Some B).
    { have Hn : Z.to_nat k = (Z.to_nat (k - 1)).+1.
      { apply: Nat2Z.inj. rewrite Nat2Z.inj_succ !Z2Nat.id; lia. }
      have HM := oc_mulp (Z.to_nat (k - 1)) HBo.
      rewrite -(step_add HTB Hr) ET Hn Math.GroupOrders.mulpS (addC HBo HM).
      exact: (cancel H2n H3n Hbn HM HBo). }
    have [G E] := IH (k - 1)%Z _ ltac:(lia) ET2 Hss Hall (fun kq H => Hq kq (or_intror H)).
    have Hx := add_xneq HTB Hr. by split; first split.
Qed.
End Loop.

(** ** The whole run *)
Theorem steps_run B ss : on_curve b2 B -> kinds ss = STEPS -> steps_ok B B ss ->
  steps_good B B ss /\ exists k : nat, Z.of_nat k = (6 * Relations.BN_X + 2)%Z /\
    Some (last_pt B ss) = add (add (mulp k (Some B)) (psio (Some B))) (neg (psio (psio (Some B)))).
Proof.
  move=> HB Hk Hs. have HBo : oc2 (Some B) := HB. have B0 : Some B <> None by [].
  have [Hsh Hall] := Counts.steps_shape.
  rewrite Hsh app_cat in Hk.
  have [ss1 [s1 [s2 [Ess Hk1 K1 K2]]]] := split_last Hk.
  subst ss. have [Hs1 Hs2] := steps_ok_cat Hs. clear Hk Hs.
  have Hq kq : List.In kq (Counts.kadds 1 (kinds ss1)) ->
      Z.gcd (kq.1 - kq.2) Counts.TW = 1%Z /\ (1 <= kq.1 + kq.2)%Z.
  { case: kq => kk q. rewrite Hk1 Counts.kadds86 => H.
    split; [exact: Counts.additions_avoid_q _ _ H | exact: Counts.kadds_pos _ _ H]. }
  have Hall1 : forallb (fun kd => match kd with KF1 | KF2 => false | _ => true end) (kinds ss1) by rewrite Hk1.
  have [G1 E1] := loop86 HB (k := 1%Z) ltac:(lia) (esym (mulp1 _)) Hs1 Hall1 Hq.
  rewrite Hk1 in E1.
  have Hkn : Z.of_nat (Z.to_nat (Counts.kend 1 Counts.STEPS86)) = (6 * Relations.BN_X + 2)%Z.
  { rewrite Z2Nat.id; last exact: Counts.kend86. rewrite Counts.kend86. vm_compute. discriminate. }
  move: (Z.to_nat (Counts.kend 1 Counts.STEPS86)) Hkn E1 => kn Hkn E1.
  set T86 := last_pt B ss1 in Hs2 E1 *.
  case: s1 K1 Hs2 => [[kd1 l1] T1] /= -> . case: s2 K2 => [[kd2 l2] T2] /= -> .
  move=> [[Hr1 ET1] [[Hr2 ET2] _]].
  have HQ1 : T86 <> psi B.
  { move=> E. apply: (f1_neq Hkn HBo B0). by rewrite -E1 E. }
  have ES1 : Some T1 = add (mulp kn (Some B)) (psio (Some B)).
  { by rewrite ET1 -(step_add HQ1 Hr1) -E1. }
  have HQ2 : T1 <> qpt B KF2.
  { move=> E. apply: (f2_neq Hkn HBo B0). by rewrite -ES1 E. }
  have ES2 : Some T2 = add (Some T1) (neg (psio (psio (Some B)))).
  { by rewrite ET2 -(step_add HQ2 Hr2). }
  split.
  - apply: (steps_good_cat G1). rewrite -/T86 /=. split; first exact: (add_xneq HQ1 Hr1).
    (* no [//]: [done] would compute psi's [^+ pn] *)
    split; [exact: (add_xneq HQ2 Hr2) | exact: I].
  - exists kn. split; first exact: Hkn. rewrite last_pt_cat -/T86.
    have -> : last_pt T86 [:: (KF1, l1, T1); (KF2, l2, T2)] = T2 by [].
    rewrite ES2 ES1. reflexivity.
Qed.

(** If the run ends at -psi^3(B), B is in G2: [r] B = O. *)
Theorem steps_g2 B ss : on_curve b2 B -> kinds ss = STEPS -> steps_ok B B ss ->
  Some (last_pt B ss) = neg (psio (psio (psio (Some B)))) -> mulp (Pos.to_nat L0) (Some B) = None.
Proof.
  move=> HB Hk Hs He. have [_ [k [Hkn E]]] := steps_run HB Hk Hs.
  apply: (end_g2 Hkn (HB : oc2 (Some B))). rewrite /end_rel -E. exact: He.
Qed.

Lemma L0_r : Zpos L0 = BN_R. Proof. by vm_compute. Qed.

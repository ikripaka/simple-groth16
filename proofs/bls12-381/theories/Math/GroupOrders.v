(** * Group orders, from Hasse's bound only (B6)

    Copied from groth16-bn254/theories/Math/GroupOrders.v (commit a0290b7).  What changed: BLS12-381's orders have
    cofactors.  E: y^2 = x^3 + 4 over F_p.  G1 has prime order r ([Math/GroupCerts.v]), so r divides #E(F_p); r > 4
    sqrt(p), so only one multiple of r lies in Hasse's interval, and h1 r is one ([card_E]: #E(F_p) = h1 r).  E':
    y^2 = x^3 + 4 xi over F_p2.  [T0] (order r) and [T1] (order q403, [Math/CofactorPrimes.v]) give a point of order
    r q403; r q403 > 4p, so again one multiple lies in Hasse's interval, h2 r ([card_E']: #E'(F_p2) = h2 r, h2 =
    13^2 23^2 2713 11953 262069 q403).  E' is not cyclic (D-B-08), so unlike BN254 there is no generator and no
    eigenvalue table; G2 membership is [Math/G2.v] (D-B-09).  #E'(F_p2) is odd ([card_E'_odd]).  Axiom:
    [Math/Hasse.v]. *)

From HB Require Import structures.
From Stdlib Require Import ZArith Lia PArith.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div prime ssralg.
From mathcomp Require Import poly qpoly qfpoly zmodp finalg.
From BLS12381 Require Import Base.Params Math.Fields Math.Curves Math.Flat Math.Frobenius.
From Common Require Import Math.GroupLaw.
From BLS12381 Require Import Math.BLS12381.
From BLS12381 Require Base.OnCurve Math.Primes Math.CofactorPrimes Math.Constants.
From Common Require Import Math.PointGroup.
From BLS12381 Require Import Math.GroupData.
From Common Require Import Math.Hasse.
From BLS12381 Require Import Math.GroupCerts.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

Lemma prime_pos (k : positive) : Znumtheory.prime (Zpos k) -> prime (Pos.to_nat k).
Proof. move=> H. apply: prime_bridge. by rewrite positive_nat_Z. Qed.

Lemma coprime_pos (a c : positive) : prime (Pos.to_nat a) -> prime (Pos.to_nat c) -> a <> c ->
  coprime (Pos.to_nat a) (Pos.to_nat c).
Proof. move=> pa pc ac. rewrite prime_coprime // dvdn_prime2 //. apply/eqP => /Pos2Nat.inj E. exact: ac E. Qed.

(** On variables only: rewriting [muln] near [Pos.to_nat] of a constant unfolds it to unary. *)
Lemma Z_of_nat_muln m n : Z.of_nat (m * n)%N = (Z.of_nat m * Z.of_nat n)%Z.
Proof. by rewrite -multE Nat2Z.inj_mul. Qed.

Lemma Z_of_nat_mul2 (a c : positive) : Z.of_nat (Pos.to_nat a * Pos.to_nat c)%N = (Zpos a * Zpos c)%Z.
Proof. by rewrite !Z_of_nat_muln !positive_nat_Z. Qed.

(** Two multiples z n, z0 n in Hasse's interval of q, with n > 4 sqrt(q): z = z0 (they differ by less than n).
    By hand: [nia] takes minutes here. *)
Local Open Scope Z_scope.
Lemma hasse_unique (q n z z0 : Z) : 0 < n -> (z * n - q - 1) ^ 2 <= 4 * q ->
  (z0 * n - q - 1) ^ 2 <= 4 * q -> 16 * q < n ^ 2 -> z = z0.
Proof.
  move=> Hn Ha Hb Hq.
  set a := z * n - q - 1 in Ha. set b := z0 * n - q - 1 in Hb.
  have E : a - b = (z - z0) * n by rewrite /a /b; ring.
  have Hs : 0 <= (a + b) ^ 2 by apply: Z.pow_even_nonneg; exists 1.
  have H2 : (a - b) ^ 2 < n ^ 2.
  { have -> : (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 by ring. lia. }
  rewrite E Z.pow_mul_l in H2.
  case: (Z.eq_dec z z0) => // Hne.
  have Hd : 1 <= (z - z0) ^ 2.
  { have : z - z0 <> 0 by lia. move: (z - z0) => d Hd0. rewrite Z.pow_2_r.
    case: (Z.lt_total d 0) => [Hl|[Hl|Hl]]; [| lia |].
    - have := Z.mul_le_mono_nonneg 1 (- d) 1 (- d) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia).
      rewrite Z.mul_opp_opp. lia.
    - have := Z.mul_le_mono_nonneg 1 d 1 d ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia). lia. }
  have Hn2 : 0 <= n ^ 2 by apply: Z.pow_nonneg; lia.
  have := Z.mul_le_mono_nonneg_r 1 ((z - z0) ^ 2) (n ^ 2) Hn2 Hd. lia.
Qed.
Local Open Scope ring_scope.

(** ** #E(F_p) = h1 r *)
Definition G1 : option (F * F) := mo phi G1z.
Lemma G1_oc : oc (4%:R : F) G1.
Proof.
  (* explicit coordinates: unifying [phi ?x] with a constant unfolds [phi] to unary nats *)
  have H : Base.OnCurve.on_g1 G1x G1y by vm_compute; reflexivity.
  change (on_curve (4%:R : F) (phi G1x, phi G1y)). exact: (iffLR (on_g1_E G1x G1y) H).
Qed.
Lemma G1_mul : mulp (Pos.to_nat RP) G1 = None.
Proof. rewrite -(bmul_mulp two_F three_F four_F RP G1_oc). exact: (esym (mz_tbm G1_cert)). Qed.

Theorem card_E : Z.of_nat #|[set P : option (F * F) | ocb (4%:R : F) P]| = (H1 * r)%Z.
Proof.
  have lp : prime (Pos.to_nat RP) by apply: prime_pos; rewrite RP_eq; exact: Math.Primes.r_prime.
  have G1b := iffLR (ocP _ _) G1_oc.
  have Ho := is_order_prime two_F three_F four_F G1b lp (fun E => ltac:(discriminate E)) G1_mul.
  have /dvdnP [k Ek] := is_order_dvd two_F three_F four_F G1b Ho.
  have H := @hasse F 4%:R two_F three_F four_F.
  rewrite Ek (card_Fp pn_prime) pn_eq Z_of_nat_muln positive_nat_Z RP_eq in H.
  rewrite Ek Z_of_nat_muln positive_nat_Z RP_eq.
  have Hk : Z.of_nat k = H1.
  { apply: (hasse_unique _ H); first [apply/Z.ltb_lt | apply/Z.leb_le]; vm_compute; reflexivity. }
  by rewrite Hk.
Qed.

(** ** #E'(F_p2) = h2 r *)
Definition H2 : Z := 13 ^ 2 * 23 ^ 2 * 2713 * 11953 * 262069 * Math.CofactorPrimes.Q403.
(** The cofactor without q403: #E'(F_p2) = H2' (r q403). *)
Definition H2' : Z := 13 ^ 2 * 23 ^ 2 * 2713 * 11953 * 262069.

Lemma three2_neq0 : (3%:R : F2) != 0.
Proof. by apply: Math.Constants.nat2_neq0. Qed.

Local Notation H2n := Math.Constants.two2_neq0.
Local Notation H3n := three2_neq0.
Local Notation Hbn := Math.Constants.b2_neq0.

Definition tp (T : g2pt) : option (F2 * F2) := Some (psi2 T.1, psi2 T.2).

Lemma tp_mul (L : positive) T ss : oc b2 (tp T) -> tbm fops L (Some T) ss = Some (None, [::]) ->
  mulp (Pos.to_nat L) (tp T) = None.
Proof. move=> HT H. rewrite -(bmul_mulp H2n H3n Hbn L HT). exact: (esym (mf_tbm H)). Qed.

Lemma tp_order (L : positive) T ss : oc b2 (tp T) -> Znumtheory.prime (Zpos L) ->
  tbm fops L (Some T) ss = Some (None, [::]) -> is_order (tp T) (Pos.to_nat L).
Proof.
  move=> HT lp H. apply: (is_order_prime H2n H3n Hbn (iffLR (ocP _ _) HT)).
  - exact: prime_pos.
  - by [].
  - exact: tp_mul HT H.
Qed.

Lemma T0_oc : oc b2 (tp T0). Proof. apply/on_g2_E'. split; vm_compute; reflexivity. Qed.
Lemma T1_oc : oc b2 (tp T1). Proof. apply/on_g2_E'. split; vm_compute; reflexivity. Qed.

Lemma lp0 : Znumtheory.prime (Zpos RP). Proof. rewrite RP_eq. exact: Math.Primes.r_prime. Qed.
Lemma lp1 : Znumtheory.prime (Zpos QP). Proof. rewrite QP_eq. exact: Math.CofactorPrimes.q403_prime. Qed.

Definition G2s : option (F2 * F2) := add (tp T0) (tp T1).
Definition NN : nat := (Pos.to_nat RP * Pos.to_nat QP)%N.

Lemma NN_eq : Z.of_nat NN = (r * Math.CofactorPrimes.Q403)%Z.
Proof. by rewrite /NN Z_of_nat_mul2 RP_eq QP_eq. Qed.

Lemma G2s_order : ocb b2 G2s /\ is_order G2s NN.
Proof.
  have p0 := prime_pos lp0. have p1 := prime_pos lp1.
  have c01 := coprime_pos p0 p1 ltac:(discriminate).
  have q0 := iffLR (ocP _ _) T0_oc. have q1 := iffLR (ocP _ _) T1_oc.
  have o0 := tp_order T0_oc lp0 T0_order. have o1 := tp_order T1_oc lp1 T1_order.
  have q01 := ocb_add H2n q0 q1. have o01 := is_order_add H2n H3n Hbn q0 q1 o0 o1 c01.
  split; [exact: q01 | exact: o01].
Qed.

Theorem card_E' : Z.of_nat #|[set P : option (F2 * F2) | ocb b2 P]| = (H2 * r)%Z.
Proof.
  case: G2s_order => Hg Ho.
  have /dvdnP [k Ek] := is_order_dvd H2n H3n Hbn Hg Ho.
  have H := @hasse F2 b2 H2n H3n Hbn.
  rewrite Ek card_F2 pn2_eq Z_of_nat_muln NN_eq in H.
  rewrite Ek Z_of_nat_muln NN_eq.
  have Hk : Z.of_nat k = H2'.
  { apply: (hasse_unique _ H); first [apply/Z.ltb_lt | apply/Z.leb_le]; vm_compute; reflexivity. }
  rewrite Hk. vm_compute. reflexivity.
Qed.

Lemma card_E'_odd : Z.odd (H2 * r) = true. Proof. by vm_compute. Qed.

(** ** The loop's additions avoid T = B (B8 needs it)

    The loop's scalar starts at 1; a doubling maps k to 2k, an addition of B maps k to k + 1 ([adds] lists the k
    before each addition, [kend] is the last one, = |x|: [kend_x]).  At each addition gcd(k - 1, h2 r) = 1
    ([additions_avoid_q]), so [k] B = B would make B's order divide k - 1 and #E' = h2 r: B = O. *)
Local Open Scope Z_scope.

Fixpoint adds (k : positive) (ss : list Base.Params.kind) : list positive :=
  match ss with
  | nil => nil
  | Base.Params.KD :: s => adds (xO k) s
  | Base.Params.KA :: s => k :: adds (Pos.succ k) s
  end.

Fixpoint kend (k : positive) (ss : list Base.Params.kind) : positive :=
  match ss with
  | nil => k
  | Base.Params.KD :: s => kend (xO k) s
  | Base.Params.KA :: s => kend (Pos.succ k) s
  end.

Definition ADD_KS : list positive := Eval vm_compute in adds 1 STEPS.

Lemma ADD_KS_eq : adds 1 STEPS = ADD_KS. Proof. vm_compute. reflexivity. Qed.

Lemma ADD_KS_val : ADD_KS = (2 :: 12 :: 104 :: 53760 :: 230901736800256 :: nil)%positive.
Proof. reflexivity. Qed.

Lemma kend_x : Zpos (kend 1 STEPS) = X_ABS. Proof. vm_compute. reflexivity. Qed.

Theorem additions_avoid_q k : List.In k ADD_KS -> Z.gcd (Zpos k - 1) (H2 * r) = 1.
Proof.
  rewrite ADD_KS_val => H. cbn in H.
  repeat (case: H => [<-|H]; first by vm_compute).
  by case: H.
Qed.

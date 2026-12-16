(** * How many hash words give a bad challenge (B8-rc3)

    New.  [RootProg.root_count_prog] leaves two bad cases: (r, r2) in [bad2_set], or z a root of the nonzero
    S - Q M.  Here, how many challenge words give them.  The program takes both r and r2 from one word w < 2^256
    ([pairing.combine]: r = from_mont(w mod p), r2 = from_mont(w mod 2^128)), so r = c phi(w), r2 = c phi(l) with
    c = R^-1 nonzero and l the word's low half: write w = 2^128 h + l with h, l halves ([half], injective into
    [0, 2^128)).

    Each P_k has degree at most 1 in Y1 (a_j <= 1) and every coefficient degree below d in Y2 (b_j < d).  For a
    fixed low half l, P_k(Y1, r2) is either a nonzero affine polynomial, with one root, so one h, or 0, which makes
    r2 a root of a nonzero coefficient: fewer than d such l ([card_affine]).  So #bad words <= size M (#halves + d
    #halves) ([card_bad2]); for the program, size M = 13 and d = [DB] ([bad_words]).  And a nonzero G has fewer
    than size G roots, so fewer than size G words make z = c phi(w) bad ([bad_z_words]; size G from
    [Degree.deg_SQM]).  The probability over the hash is outside Rocq (labelled item 5 in roadmap.md, D-B-26). *)

From Stdlib Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset bigop ssralg.
From mathcomp Require Import poly polydiv finalg zmodp.
From BLS12381 Require Import Base.Params Math.Fields Algebra.RootCount Algebra.RootCount2 Algebra.Param
  Algebra.RootProg.
From BLS12381 Require Math.Flat Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.

(** ** One polynomial, affine in Y1 *)

Section Affine.
Variable F : finFieldType.
Variables H L : finType.
Variable rho : H -> L -> F.
Hypothesis rho_inj : forall l, injective (rho^~ l).
Variable s : L -> F.
Hypothesis s_inj : injective s.

Lemma card_inj_roots (T : finType) (f : T -> F) (G : {poly F}) : injective f -> G != 0 ->
  (#|[set t | root G (f t)]| < size G)%N.
Proof.
  move=> Hf HG. apply: leq_ltn_trans (card_roots HG). rewrite -(card_imset _ Hf).
  apply: subset_leq_card. apply/subsetP => x /imsetP [t]. rewrite inE => Ht ->. by rewrite inE.
Qed.

Theorem card_affine (P : {poly {poly F}}) d : P != 0 -> (size P <= 2)%N -> (forall i, size P`_i <= d)%N ->
  (#|[set hl : H * L | ev2 P (rho hl.1 hl.2) (s hl.2) == 0%R]| <= #|L| + d * #|H|)%N.
Proof.
  move=> HP H2 Hd. pose i0 := (size P).-1.
  have Hi0 : P`_i0 != 0 by rewrite -lead_coefE lead_coef_eq0.
  pose D := [set l | root P`_i0 (s l)].
  have HD : (#|D| <= d)%N by apply: ltnW; apply: leq_trans (card_inj_roots s_inj Hi0) _.
  pose B l := [set h | ev2 P (rho h l) (s l) == 0].
  have HB : forall l, (#|B l| <= 1 + (l \in D) * #|H|)%N.
  { move=> l. case: (boolP (l \in D)) => Hl; first by rewrite mul1n; apply: leq_trans (max_card _) (leq_addl _ _).
    rewrite mul0n addn0.
    pose A := map_poly (horner_eval (s l)) P.
    have HA : A != 0.
    { apply/eqP => H0. move: Hl. rewrite inE /root. move: (congr1 (fun q : {poly F} => q`_i0) H0).
      by rewrite coef_map /= horner_evalE coef0 => ->; rewrite eqxx. }
    have := card_inj_roots (@rho_inj l) HA.
    have HsA : (size A <= 2)%N.
    { apply: leq_trans _ H2. apply/leq_sizeP => j Hj.
      by rewrite coef_map /= nth_default // horner_evalE horner0. }
    move=> Hc. rewrite -ltnS. apply: leq_trans HsA. apply: leq_trans Hc.
    by apply: subset_leq_card; apply/subsetP => h; rewrite !inE /ev2 /root. }
  have Hsub : [set hl : H * L | ev2 P (rho hl.1 hl.2) (s hl.2) == 0] \subset
              \bigcup_(l : L) ((fun h => (h, l)) @: B l).
  { apply/subsetP => [[h l]]; rewrite inE /= => Hhl. apply/bigcupP; exists l => //.
    apply/imsetP; exists h => //. by rewrite inE. }
  apply: leq_trans (subset_leq_card Hsub) _. apply: leq_trans (card_bigcup _ _) _.
  apply: (@leq_trans (\sum_(l : L) (1 + (l \in D) * #|H|))%N).
  { apply: leq_sum => l _. apply: leq_trans (leq_imset_card _ _) (HB l). }
  rewrite big_split /=.
  have -> : (\sum_(l : L) ((l \in D) * #|H|) = #|D| * #|H|)%N.
  { rewrite -sum_nat_const [RHS]big_mkcond /=. apply: eq_bigr => l _. by case: (l \in D); rewrite ?mul1n ?mul0n. }
  rewrite sum1_card leq_add2l leq_mul2r HD orbT. done.
Qed.
End Affine.

(** ** The bad pairs: P_k for k < size M *)

Section Bad2.
Variable F : finFieldType.
Variables (M : {poly F}) (Rs : seq {poly F}) (es : seq (nat * nat)) (d : nat).
Hypothesis es_a : forall j, (j < size Rs)%N -> ((nth (0%N, 0%N) es j).1 <= 1)%N.
Hypothesis es_b : forall j, (j < size Rs)%N -> ((nth (0%N, 0%N) es j).2 < d)%N.

Lemma size_coefp2 k : (size (coefp2 M Rs es k) <= 2)%N.
Proof.
  apply/leq_sizeP => i Hi. apply/polyP => l. rewrite coef0 /coefp2 coef_sum coef_sum.
  apply: big1 => j _. rewrite mono2_coef. case: ifP => // /andP [/eqP Hia _]. exfalso.
  move: (es_a (ltn_ord j)). rewrite -Hia => H1. by have := leq_trans Hi H1.
Qed.

Lemma size_coefp2_coef k i : (size (coefp2 M Rs es k)`_i <= d)%N.
Proof.
  apply/leq_sizeP => l Hl. rewrite /coefp2 coef_sum coef_sum.
  apply: big1 => j _. rewrite mono2_coef. case: ifP => // /andP [_ /eqP Hlb]. exfalso.
  move: (es_b (ltn_ord j)). rewrite -Hlb => H1. by have := leq_trans H1 Hl; rewrite ltnn.
Qed.

Theorem card_bad2 (H L : finType) (rho : H -> L -> F) (s : L -> F) :
  (forall l, injective (rho^~ l)) -> injective s ->
  (#|[set hl : H * L | (rho hl.1 hl.2, s hl.2) \in bad2_set M Rs es]| <= size M * (#|L| + d * #|H|))%N.
Proof.
  move=> Hrho Hs.
  have Hsub : [set hl : H * L | (rho hl.1 hl.2, s hl.2) \in bad2_set M Rs es] \subset
    \bigcup_(k : 'I_(size M) | coefp2 M Rs es k != 0)
      [set hl : H * L | ev2 (coefp2 M Rs es k) (rho hl.1 hl.2) (s hl.2) == 0].
  { apply/subsetP => hl. rewrite inE => /bigcupP [k Hk]. rewrite inE /= => Hev.
    apply/bigcupP; exists k => //. by rewrite inE. }
  apply: leq_trans (subset_leq_card Hsub) _. apply: leq_trans (card_bigcup _ _) _.
  apply: (@leq_trans (\sum_(k < size M | coefp2 M Rs es k != 0%R) (#|L| + d * #|H|))%N).
  { apply: leq_sum => k Hk. apply: (card_affine Hrho Hs Hk); [exact: size_coefp2 | exact: size_coefp2_coef]. }
  rewrite big_mkcond /=. apply: (@leq_trans (\sum_(k < size M) (#|L| + d * #|H|))%N).
  { apply: leq_sum => k _. by case: ifP. }
  by rewrite sum_nat_const card_ord.
Qed.
End Bad2.

(** ** The program: words w = 2^128 h + l *)

(** The monomials' exponents: a_j <= 1, b_j below the larger parity count. *)
Definition DB : nat :=
  maxn (count_mem true (Relations.parities Relations.COMMIT)) (count_mem false (Relations.parities Relations.COMMIT)).

(** 70 even relations, 34 odd ones. *)
Lemma DB_eq : DB = 70%N.
Proof. by vm_compute. Qed.

Lemma exps_bounds os e : e \in exps os ->
  (e.1 <= 1)%N /\ (e.2 < maxn (count_mem true os) (count_mem false os))%N.
Proof.
  move=> He. split.
  - move: He. elim: os => [|o os IH] //=. rewrite inE => /orP [/eqP -> | /IH //]. by case: o.
  - apply: leq_trans (exps_lt He) _. case: (e.1 == 0%N); [exact: leq_maxl | exact: leq_maxr].
Qed.

Section Program.
Local Notation F := 'F_pn.
Variable T : finType.
Variable half : T -> Z.
Hypothesis half_inj : injective half.
Hypothesis half_range : forall t, (0 <= half t < 2 ^ 128)%Z.
Variable c : F.
Hypothesis c_nz : c != 0.

(** The word with high half h and low half l; r = c phi(w), r2 = c phi(l), z = c phi(w). *)
Definition wordz (hl : T * T) : Z := (2 ^ 128 * half hl.1 + half hl.2)%Z.
Definition rch (h l : T) : F := c * phi (wordz (h, l)).
Definition r2ch (l : T) : F := c * phi (half l).

Lemma two128 : (2 ^ 128 = 340282366920938463463374607431768211456)%Z.
Proof. reflexivity. Qed.

Lemma wordz_range hl : (0 <= wordz hl < p)%Z.
Proof. rewrite /wordz two128. move: (half_range hl.1) (half_range hl.2). rewrite two128. unfold p. lia. Qed.

Lemma half_lt_p t : (0 <= half t < p)%Z.
Proof. move: (half_range t). rewrite two128. unfold p. lia. Qed.

Lemma wordz_inj : injective wordz.
Proof.
  move=> [h l] [h' l'] E. move: E (half_range h) (half_range l) (half_range h') (half_range l').
  rewrite /wordz. cbn [fst snd]. rewrite two128 => E Hh Hl Hh' Hl'.
  have Eh : half h = half h' by lia.
  have El : half l = half l' by lia.
  by rewrite (half_inj Eh) (half_inj El).
Qed.

Lemma cphi_inj (f : T * T -> Z) : (forall x, (0 <= f x < p)%Z) -> injective f -> injective (fun x => c * phi (f x)).
Proof. move=> Hr Hf x y /(mulfI c_nz) E. exact: Hf (phi_inj (Hr x) (Hr y) E). Qed.

Lemma rch_inj l : injective (rch^~ l).
Proof.
  move=> h h' E. have := @cphi_inj wordz wordz_range wordz_inj (h, l) (h', l) E. by case.
Qed.

Lemma r2ch_inj : injective r2ch.
Proof. move=> l l' /(mulfI c_nz) E. exact: half_inj (phi_inj (half_lt_p l) (half_lt_p l') E). Qed.

(** At most 13 (1 + DB) #T words give a bad (r, r2), out of #T^2. *)
Theorem bad_words v lines :
  (#|[set hl : T * T | (rch hl.1 hl.2, r2ch hl.2) \in
      bad2_set Flat.M (Relations.relations poly_ring v lines Relations.COMMIT) (exps (Relations.parities Relations.COMMIT))]|
   <= 13 * (#|T| + DB * #|T|))%N.
Proof.
  set Rs := Relations.relations poly_ring v lines Relations.COMMIT.
  set es := exps (Relations.parities Relations.COMMIT).
  have Hm : forall j, (j < size Rs)%N -> nth (0%N, 0%N) es j \in es.
  { move=> j Hj. apply: mem_nth. move: Hj. rewrite /Rs size_relations /es size_exps size_parities. exact. }
  have Ha : forall j, (j < size Rs)%N -> ((nth (0%N, 0%N) es j).1 <= 1)%N.
  { move=> j /Hm /exps_bounds [H1 _]. exact: H1. }
  have Hb : forall j, (j < size Rs)%N -> ((nth (0%N, 0%N) es j).2 < DB)%N.
  { move=> j /Hm /exps_bounds [_ H2]. exact: H2. }
  have := card_bad2 Flat.M Ha Hb rch_inj r2ch_inj. rewrite Flat.size_M. move=> HB. exact: HB.
Qed.

(** Fewer than size G words make z = c phi(w) a root of the nonzero G. *)
Theorem bad_z_words (G : {poly F}) : G != 0 -> (#|[set hl : T * T | root G ((c * phi (wordz hl))%R)]| < size G)%N.
Proof. move=> HG. exact: card_inj_roots (cphi_inj wordz_range wordz_inj) HG. Qed.
End Program.

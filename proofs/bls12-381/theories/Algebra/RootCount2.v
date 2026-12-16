(** * Root counting with two challenges: each relation has its own monomial in r and r2 (B8)

    Copied from bls12-381/theories/Algebra/RootCount.v (B8, D-B-11).  What changed: the combination is
    sum_j r^(a_j) r2^(b_j) R_j for pairwise distinct exponent pairs (a_j, b_j) ([combine2]), as the program's
    [Relations.combine_rels] (D-B-21), instead of sum_j r^j R_j; a bad challenge is a pair (r, r2), a root of one of
    the nonzero polynomials in two variables P_k(Y1, Y2) = sum_j (R_j mod M)_k Y1^(a_j) Y2^(b_j) ([coefp2],
    [bad2_set]).  Polynomials in two variables are {poly {poly F}}: Y1 outside, Y2 inside ([mono2], [ev2]).

    [root_count2]: if combine2(r, r2)(z) = Q(z) M(z), then M divides every R_j, or (r, r2) is bad, or z is a root of
    the nonzero combine2(r, r2) - Q M.  P_k is not 0 when some R_j mod M has a nonzero k-th coefficient, because
    the monomials are distinct: its coefficient at Y1^(a_j) Y2^(b_j) is that one ([coefp2_at]). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset bigop ssralg.
From mathcomp Require Import poly polydiv finalg.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section TwoVars.
Variable F : comNzRingType.

(** c Y1^a Y2^b. *)
Definition mono2 (c : F) (a b : nat) : {poly {poly F}} := (c *: 'X^b)%:P * 'X^a.

(** P(r, r2): Y2 := r2 in the coefficients, then Y1 := r. *)
Definition ev2 (P : {poly {poly F}}) (r r2 : F) : F := (map_poly (horner_eval r2) P).[r].

Lemma mono2_coef c a b i l : ((mono2 c a b)`_i)`_l = if (i == a) && (l == b) then c else 0.
Proof.
  rewrite /mono2 coefMXn. case: (ltnP i a) => Hi.
  - have -> : (i == a) = false by apply/negbTE; rewrite neq_ltn Hi.
    by rewrite coef0.
  - have Eia : (i <= a)%N = (i == a) by rewrite eqn_leq Hi andbT.
    rewrite coefC subn_eq0 Eia. case: (i == a); last by rewrite coef0.
    rewrite coefZ coefXn /=. by case: (l == b); rewrite ?mulr1 ?mulr0.
Qed.

Lemma ev2_mono c a b r r2 : ev2 (mono2 c a b) r r2 = c * (r ^+ a * r2 ^+ b).
Proof.
  rewrite /ev2 /mono2 rmorphM /= map_polyC map_polyXn hornerM hornerC hornerXn /= horner_evalE.
  by rewrite hornerZ hornerXn -mulrA [r2 ^+ b * _]mulrC.
Qed.

Lemma ev2_sum (I : Type) (s : seq I) (P : I -> {poly {poly F}}) r r2 :
  ev2 (\sum_(i <- s) P i) r r2 = \sum_(i <- s) ev2 (P i) r r2.
Proof. by rewrite /ev2 rmorph_sum horner_sum. Qed.
End TwoVars.

Section RootCount2.
Variable F : finFieldType.
Variable M : {poly F}.
Hypothesis M_monic : M \is monic.
Variable Rs : seq {poly F}.
Variable es : seq (nat * nat).
Hypothesis es_size : size es = size Rs.
Hypothesis es_uniq : uniq es.

Local Notation e j := (nth (0%N, 0%N) es j).

Definition combine2 (r r2 : F) : {poly F} := \sum_(j < size Rs) (r ^+ (e j).1 * r2 ^+ (e j).2) *: Rs`_j.

(** P_k(Y1, Y2) = sum_j (R_j mod M)_k Y1^(a_j) Y2^(b_j). *)
Definition coefp2 (k : nat) : {poly {poly F}} := \sum_(j < size Rs) mono2 ((Rs`_j %% M)`_k) (e j).1 (e j).2.

Definition bad2_set : {set F * F} :=
  \bigcup_(k : 'I_(size M) | coefp2 k != 0) [set rr | ev2 (coefp2 k) rr.1 rr.2 == 0].

Lemma modp_combine2 r r2 : combine2 r r2 %% M = \sum_(j < size Rs) (r ^+ (e j).1 * r2 ^+ (e j).2) *: (Rs`_j %% M).
Proof.
  rewrite /combine2. elim/big_rec2: _ => [|j a b _ IH]; first by rewrite mod0p.
  by rewrite modpD modpZl IH.
Qed.

(** The coefficient of P_k at the monomial of relation j0 is (R_j0 mod M)_k. *)
Lemma coefp2_at k (j0 : 'I_(size Rs)) : ((coefp2 k)`_(e j0).1)`_(e j0).2 = (Rs`_j0 %% M)`_k.
Proof.
  rewrite /coefp2 coef_sum coef_sum (bigD1 j0) //= mono2_coef !eqxx /=.
  rewrite big1 ?addr0 // => j Hj. rewrite mono2_coef.
  case: ifP => // /andP [Ha Hb]. exfalso. move: Hj => /eqP; apply.
  apply: val_inj => /=. apply/eqP. rewrite -(nth_uniq (0%N, 0%N) _ _ es_uniq) ?es_size ?ltn_ord //.
  apply/eqP. move/eqP: Ha => Ha. move/eqP: Hb => Hb.
  by rewrite [e j]surjective_pairing [e j0]surjective_pairing Ha Hb.
Qed.

Lemma ev2_coefp2 k r r2 : ev2 (coefp2 k) r r2 = (combine2 r r2 %% M)`_k.
Proof.
  rewrite /coefp2 ev2_sum modp_combine2 coef_sum. apply: eq_bigr => j _.
  by rewrite ev2_mono coefZ mulrC.
Qed.

Theorem root_count2 r r2 z Q : (combine2 r r2).[z] = (Q * M).[z] ->
  (forall j, (j < size Rs)%N -> M %| Rs`_j) \/ (r, r2) \in bad2_set \/
  (combine2 r r2 - Q * M != 0 /\ root (combine2 r r2 - Q * M) z).
Proof.
  move=> Hz. case: (boolP (combine2 r r2 - Q * M == 0)) => HG; last first.
  { right; right. split; first by []. by rewrite /root hornerD hornerN Hz subrr. }
  have Hc : combine2 r r2 = Q * M by apply/eqP; rewrite -subr_eq0.
  have Hm : combine2 r r2 %% M = 0 by rewrite Hc modp_mull.
  case: (boolP [forall j : 'I_(size Rs), M %| Rs`_j]) => Hall.
  { left => j Hj. exact: (forallP Hall (Ordinal Hj)). }
  right; left. case/forallPn: Hall => j Hj.
  have Hj0 : Rs`_j %% M != 0 by apply/eqP => /modp_eq0P; apply/negP.
  pose k := (size (Rs`_j %% M)).-1.
  have Hlead : (Rs`_j %% M)`_k != 0 by rewrite -lead_coefE lead_coef_eq0.
  have Hk : (k < size M)%N.
  { apply: leq_ltn_trans (leq_pred _) _. exact: ltn_modpN0 (monic_neq0 M_monic). }
  apply/bigcupP. exists (Ordinal Hk).
  - apply/eqP => H0. move: Hlead. by rewrite /= -coefp2_at H0 !coef0 eqxx.
  - by rewrite inE /= ev2_coefp2 Hm coef0.
Qed.
End RootCount2.

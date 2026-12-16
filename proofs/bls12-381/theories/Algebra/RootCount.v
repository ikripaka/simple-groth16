(** * Root counting: one identity at random points gives each relation, or a bad challenge (B8, generic part)

    New (BN254's M6b has no proof to copy).  Over a finite field F, with M monic and relations R_0 .. R_(n-1)
    (polynomials), the program checks one identity: combine(r)(z) = Q(z) M(z), with combine(r) = sum_j r^j R_j
    ([combine]).  Then ([root_count]) either M divides every R_j (each relation holds in F[w]/M), or r is a bad
    challenge, or z is: r is a root of one of the nonzero polynomials P_k(Y) = sum_j (R_j mod M)_k Y^j
    ([coefp], [bad_r_set]), or z is a root of the nonzero polynomial combine(r) - Q M.  Why: if combine(r) - Q M
    = 0, M divides combine(r), so sum_j r^j (R_j mod M) = 0 ([modp_combine]) coefficient by coefficient, and a
    nonzero R_j mod M has a nonzero coefficient k < deg M.  The counts: #(bad r) <= size(M) n ([bad_r_card]),
    and a nonzero G has fewer roots than its size ([card_roots]).  B8 instantiates F = F_p, M = w^12 - 2w^6 + 2
    and [Relations.v]'s list, and bounds deg(combine(r) - Q M). *)

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset bigop ssralg.
From mathcomp Require Import poly polydiv finalg.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** ** Two counting facts *)
Lemma card_roots (F : finFieldType) (p : {poly F}) : p != 0 -> (#|[set x | root p x]| < size p)%N.
Proof.
  move=> Hp. rewrite cardE. apply: max_poly_roots Hp _ (enum_uniq _).
  apply/allP => x. by rewrite mem_enum inE.
Qed.

Lemma card_bigcup (I T : finType) (P : pred I) (S : I -> {set T}) :
  (#|\bigcup_(i | P i) S i| <= \sum_(i | P i) #|S i|)%N.
Proof.
  elim/big_rec2: _ => [|i A n _ IH]; first by rewrite cards0.
  rewrite cardsU. apply: leq_trans (leq_subr _ _) _. exact: leq_add.
Qed.

Section RootCount.
Variable F : finFieldType.
Variable M : {poly F}.
Hypothesis M_monic : M \is monic.
Variable Rs : seq {poly F}.

Definition combine (r : F) : {poly F} := \sum_(j < size Rs) r ^+ j *: Rs`_j.

(** P_k(Y) = sum_j (R_j mod M)_k Y^j: r is a bad challenge if it is a root of a nonzero one. *)
Definition coefp (k : nat) : {poly F} := \poly_(j < size Rs) (Rs`_j %% M)`_k.

Definition bad_r_set : {set F} := \bigcup_(k : 'I_(size M) | coefp k != 0) [set x | root (coefp k) x].

Lemma modp_combine r : combine r %% M = \sum_(j < size Rs) r ^+ j *: (Rs`_j %% M).
Proof.
  rewrite /combine. elim/big_rec2: _ => [|j a b _ IH]; first by rewrite mod0p.
  by rewrite modpD modpZl IH.
Qed.

Theorem root_count r z Q : (combine r).[z] = (Q * M).[z] ->
  (forall j, (j < size Rs)%N -> M %| Rs`_j) \/ r \in bad_r_set \/
  (combine r - Q * M != 0 /\ root (combine r - Q * M) z).
Proof.
  move=> Hz. case: (boolP (combine r - Q * M == 0)) => HG; last first.
  { right; right. split; first by []. by rewrite /root hornerD hornerN Hz subrr. }
  have Hc : combine r = Q * M by apply/eqP; rewrite -subr_eq0.
  have Hm : combine r %% M = 0 by rewrite Hc modp_mull.
  case: (boolP [forall j : 'I_(size Rs), M %| Rs`_j]) => Hall.
  { left => j Hj. exact: (forallP Hall (Ordinal Hj)). }
  right; left. case/forallPn: Hall => j Hj.
  have Hj0 : Rs`_j %% M != 0 by apply/eqP => /modp_eq0P; apply/negP.
  pose k := (size (Rs`_j %% M)).-1.
  have Hlead : (Rs`_j %% M)`_k != 0 by rewrite -lead_coefE lead_coef_eq0.
  have Hk : (k < size M)%N.
  { apply: leq_ltn_trans (leq_pred _) _. exact: ltn_modpN0 (monic_neq0 M_monic). }
  apply/bigcupP. exists (Ordinal Hk).
  - have Hcj : (coefp k)`_j != 0 by rewrite /coefp coef_poly ltn_ord.
    apply/eqP => H0. by rewrite /= H0 coef0 eqxx in Hcj.
  - rewrite inE /root /coefp horner_poly.
    have E : \sum_(i < size Rs) (Rs`_i %% M)`_k * r ^+ i = (\sum_(i < size Rs) r ^+ i *: (Rs`_i %% M))`_k.
    { rewrite coef_sum. apply: eq_bigr => i _. by rewrite coefZ mulrC. }
    by rewrite E -modp_combine Hm coef0.
Qed.

(** At most (size M) (size Rs) bad r. *)
Theorem bad_r_card : (#|bad_r_set| <= size M * size Rs)%N.
Proof.
  apply: leq_trans (card_bigcup _ _) _.
  apply: (@leq_trans (\sum_(k < size M | coefp k != 0) size Rs)).
  { apply: leq_sum => k Hk. apply: ltnW. apply: leq_trans (card_roots Hk) _. exact: size_poly. }
  rewrite big_mkcond /=. apply: (@leq_trans (\sum_(k < size M) size Rs)).
  { apply: leq_sum => k _. by case: ifP. }
  by rewrite sum_nat_const card_ord.
Qed.
End RootCount.

(** * Root counting: one identity at random points gives each relation, or a bad challenge (M6b)

    Adapted from BLS12-381's [Algebra/RootCount.v], [RootCount2.v] and [RootProg.v] (track B, D-B-11, D-B-21).
    BN254's program has one challenge r and multiplies the even relations by w: [Relations.combine_rels] is
    S = S_o + r w S_e, each half by Horner's rule in r², so relation j enters as r^(c_j) (w^(a_j) R_j), with
    a_j = 1 for an even relation and c_j = a_j + 2 b_j, b_j the number of later relations of its parity
    ([exps], [cexps]): the c_j are distinct ([cexps_uniq]).

    Generic part, over any finite field F, M monic, polynomials R'_j and distinct exponents c_j:
    combine(r) = Σ_j r^(c_j) R'_j ([combineE]).  If combine(r)(z) = Q(z) M(z), then M divides every R'_j, or r is a
    root of one of the nonzero P_k(Y) = Σ_j (R'_j mod M)_k Y^(c_j) ([coefpE], [bad_rE]), or z is a root of the
    nonzero combine(r) − Q M ([root_countE]).  At most size(M)·(max c + 1) values of r are bad ([bad_rE_card]).

    The program ([root_count_prog]): with M = w^12 − 18 w^6 + 82 ([Flat.M]), if the program's number S at z
    (over [num_ring z]) is Q(z) M(z) in F_p, then M divides each polynomial relation (M and w are coprime:
    [dvd_Xn]), or r is bad, or z is a root of the nonzero S − Q M.  From [Param.combine_at_z]. *)

From Stdlib Require Import ZArith List Lia.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset bigop ssralg.
From mathcomp Require Import poly polydiv finalg zmodp ring_tactic.
From BN254 Require Import Arith.Constants Math.Fields Algebra.Param.
From BN254 Require Math.Flat Pairing.Relations Main.Loop.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rconj_sub).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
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

(** ** Root counting with distinct exponents *)

Section RootCountE.
Variable F : finFieldType.
Variable M : {poly F}.
Hypothesis M_monic : M \is monic.
Variable Rs : seq {poly F}.
Variable cs : seq nat.
Hypothesis cs_size : size cs = size Rs.
Hypothesis cs_uniq : uniq cs.

Local Notation c j := (nth 0%N cs j).

Definition combineE (r : F) : {poly F} := \sum_(j < size Rs) r ^+ c j *: Rs`_j.

(** P_k(Y) = Σ_j (R_j mod M)_k Y^(c_j). *)
Definition coefpE (k : nat) : {poly F} := \sum_(j < size Rs) (Rs`_j %% M)`_k *: 'X^(c j).

Definition bad_rE : {set F} := \bigcup_(k : 'I_(size M) | coefpE k != 0) [set x | root (coefpE k) x].

Lemma modp_combineE r : combineE r %% M = \sum_(j < size Rs) r ^+ c j *: (Rs`_j %% M).
Proof.
  rewrite /combineE. elim/big_rec2: _ => [|j a b _ IH]; first by rewrite mod0p.
  by rewrite modpD modpZl IH.
Qed.

(** The coefficient of P_k at relation j0's exponent is (R_j0 mod M)_k. *)
Lemma coefpE_at k (j0 : 'I_(size Rs)) : (coefpE k)`_(c j0) = (Rs`_j0 %% M)`_k.
Proof.
  rewrite /coefpE coef_sum (bigD1 j0) //= coefZ coefXn eqxx mulr1.
  rewrite big1 ?addr0 // => j Hj. rewrite coefZ coefXn.
  case: eqP => [E|]; last by rewrite mulr0.
  exfalso. move: Hj => /eqP; apply. apply: val_inj => /=. apply/eqP.
  by rewrite -(nth_uniq 0%N _ _ cs_uniq) ?cs_size ?ltn_ord // E.
Qed.

Lemma horner_coefpE k r : (coefpE k).[r] = (combineE r %% M)`_k.
Proof.
  rewrite /coefpE horner_sum modp_combineE coef_sum. apply: eq_bigr => j _.
  by rewrite hornerZ hornerXn coefZ mulrC.
Qed.

Theorem root_countE r z Q : (combineE r).[z] = (Q * M).[z] ->
  (forall j, (j < size Rs)%N -> M %| Rs`_j) \/ r \in bad_rE \/
  (combineE r - Q * M != 0 /\ root (combineE r - Q * M) z).
Proof.
  move=> Hz. case: (boolP (combineE r - Q * M == 0)) => HG; last first.
  { right; right. split; first by []. by rewrite /root hornerD hornerN Hz subrr. }
  have Hc : combineE r = Q * M by apply/eqP; rewrite -subr_eq0.
  have Hm : combineE r %% M = 0 by rewrite Hc modp_mull.
  case: (boolP [forall j : 'I_(size Rs), M %| Rs`_j]) => Hall.
  { left => j Hj. exact: (forallP Hall (Ordinal Hj)). }
  right; left. case/forallPn: Hall => j Hj.
  have Hj0 : Rs`_j %% M != 0 by apply/eqP => /modp_eq0P; apply/negP.
  pose k := (size (Rs`_j %% M)).-1.
  have Hlead : (Rs`_j %% M)`_k != 0 by rewrite -lead_coefE lead_coef_eq0.
  have Hk : (k < size M)%N.
  { apply: leq_ltn_trans (leq_pred _) _. exact: ltn_modpN0 (monic_neq0 M_monic). }
  apply/bigcupP. exists (Ordinal Hk).
  - apply/eqP => H0. move: Hlead. by rewrite /= -coefpE_at H0 coef0 eqxx.
  - by rewrite inE /root horner_coefpE Hm coef0.
Qed.

Lemma size_coefpE k : (size (coefpE k) <= (\max_(j < size Rs) c j).+1)%N.
Proof.
  apply: leq_trans (size_sum _ _ _) _. apply/bigmax_leqP => j _.
  apply: leq_trans (size_scale_leq _ _) _. rewrite size_polyXn ltnS. exact: (leq_bigmax j).
Qed.

(** At most size(M)·(max c + 1) bad r. *)
Theorem bad_rE_card : (#|bad_rE| <= size M * (\max_(j < size Rs) c j).+1)%N.
Proof.
  apply: leq_trans (card_bigcup _ _) _.
  apply: (@leq_trans (\sum_(k < size M | coefpE k != 0) (\max_(j < size Rs) c j).+1)).
  { apply: leq_sum => k Hk. apply: ltnW. apply: leq_trans (card_roots Hk) _. exact: size_coefpE. }
  rewrite big_mkcond /=. apply: (@leq_trans (\sum_(k < size M) (\max_(j < size Rs) c j).+1)).
  { apply: leq_sum => k _. by case: ifP. }
  by rewrite sum_nat_const card_ord.
Qed.
End RootCountE.

Lemma combineE_cons (F : finFieldType) (Rs : seq {poly F}) R0 cs c0 r :
  combineE (R0 :: Rs) (c0 :: cs) r = r ^+ c0 *: R0 + combineE Rs cs r.
Proof. by rewrite /combineE big_ord_recl. Qed.

(** ** The program's exponents *)

Local Notation F := 'F_pn.

(** Relation j's (a_j, b_j): a_j = 1 if it is even, b_j the number of later ones of its parity. *)
Fixpoint exps (os : seq bool) : seq (nat * nat) :=
  if os is o :: os' then (nat_of_bool (~~ o), count_mem o os') :: exps os' else [::].

Definition cexps (os : seq bool) : seq nat := [seq (e.1 + 2 * e.2)%N | e <- exps os].

Lemma size_cexps os : size (cexps os) = size os.
Proof. rewrite size_map. by elim: os => //= o os ->. Qed.

Lemma parity_of o : ((nat_of_bool (~~ o) == 0%N) = o).
Proof. by case: o. Qed.

Lemma exps_lt os e : e \in exps os -> (e.2 < count_mem (e.1 == 0%N) os)%N.
Proof.
  elim: os => [|o os IH] //=. rewrite inE => /orP [/eqP -> | He] /=.
  - by rewrite parity_of eqxx add1n.
  - apply: leq_trans (IH He) _. exact: leq_addl.
Qed.

Lemma exps_uniq os : uniq (exps os).
Proof.
  elim: os => [|o os IH] //=. rewrite IH andbT. apply/negP => He.
  by move: (exps_lt He) => /=; rewrite parity_of ltnn.
Qed.

Lemma exps_a os e : e \in exps os -> (e.1 <= 1)%N.
Proof. elim: os => [|o os IH] //=. rewrite inE => /orP [/eqP -> | /IH] //. by case: o. Qed.

Lemma bit_eq (a a' : nat) : (a <= 1)%N -> (a' <= 1)%N -> odd a = odd a' -> a = a'.
Proof. by case: a => [|[|a]] //; case: a' => [|[|a']]. Qed.

Lemma cexps_uniq os : uniq (cexps os).
Proof.
  rewrite map_inj_in_uniq ?exps_uniq // => [[a b] [a' b']] /exps_a /= Ha /exps_a /= Ha' /= E.
  have Eo : odd a = odd a'.
  { have := congr1 odd E. by rewrite (oddD a) (oddD a') !oddM /= !addbF. }
  have Ea := @bit_eq a a' Ha Ha' Eo.
  subst a'. congr pair. move/eqP: E. rewrite eqn_add2l eqn_mul2l /=. by move/eqP.
Qed.

(** The relations with the even ones times w. *)
Definition xrels (rels : seq {poly F}) (os : seq bool) : seq {poly F} :=
  [seq 'X ^+ nat_of_bool (~~ ro.2) * ro.1 | ro <- zip rels os].

Lemma size_xrels rels os : size os = size rels -> size (xrels rels os) = size rels.
Proof. move=> Hs. by rewrite size_map size_zip Hs minnn. Qed.

(** ** The combination over [poly_ring] *)

Definition cstep (R : ring_ops) (r2 : Z) := fun (acc : R * R) (ro : R * bool) =>
  let (ae, ao) := acc in
  if snd ro then (ae, radd R (rmul R ao (rk R r2)) (fst ro)) else (radd R (rmul R ae (rk R r2)) (fst ro), ao).

Lemma combine_rels_cstep (R : ring_ops) rels odds r :
  Relations.combine_rels R rels odds r =
  let (ae, ao) := fold_left (@cstep R (r * r mod p)%Z) (List.combine rels odds) (rk R 0, rk R 0) in
  radd R ao (rmul R (rmul R (rk R r) (rX R)) ae).
Proof. by []. Qed.

Lemma pw (x : F) a b : x ^+ (a + 2 * b)%N = x ^+ a * (x ^+ 2) ^+ b.
Proof. by rewrite exprD exprM. Qed.
Lemma fold_cstep (rels : seq {poly F}) odds (r : Z) (ae ao : {poly F}) : size odds = size rels ->
  let q := fold_left (@cstep poly_ring (r * r mod p)%Z) (List.combine rels odds) (ae, ao) in
  q.2 + (phi r)%:P * 'X * q.1 =
  ao * (phi r ^+ 2)%:P ^+ count_mem true odds + (phi r)%:P * 'X * (ae * (phi r ^+ 2)%:P ^+ count_mem false odds) +
  combineE (xrels rels odds) (cexps odds) (phi r).
Proof.
  have E2 : phi (r * r mod p)%Z = phi r ^+ 2 by rewrite phi_mod phiM expr2.
  elim: rels odds ae ao => [|R0 rels IH] [|o odds] ae ao //= Hs.
  - by rewrite /combineE big_ord0 !expr0 !mulr1 addr0.
  move: Hs => [Hs].
  rewrite /xrels /= -/(xrels rels odds) /cexps /= -/(cexps odds) combineE_cons pw.
  case: o; rewrite (IH _ _ _ Hs) E2 -mul_polyC /= ?add1n ?add0n ?expr0 ?expr1 ?mul1r !polyCM !polyC_exp ?exprS ?expr0 ?mulr1;
    ring.
Qed.

Theorem combine_poly rels odds r : size odds = size rels ->
  Relations.combine_rels poly_ring rels odds r = combineE (xrels rels odds) (cexps odds) (phi r).
Proof.
  move=> Hs. rewrite combine_rels_cstep. have := fold_cstep r (phi 0)%:P (phi 0)%:P Hs.
  case: (fold_left _ _ _) => ae ao /= ->. by rewrite phi0 !mul0r mulr0 !add0r.
Qed.

(** ** M and w are coprime: M | w^a R ⇒ M | R *)

Lemma M0 : Flat.M.[0] = 82%:R.
Proof.
  rewrite horner_coef0 /Flat.M /Flat.Mlow coefD coefXn coefB coefC coefCM coefXn.
  have -> : (0%N == 12%N) = false by []. have -> : (0%N == 6%N) = false by [].
  by rewrite eqxx mulr0 subr0 add0r.
Qed.

Lemma M_coprime_X : coprimep Flat.M 'X.
Proof.
  have -> : 'X = 'X - (0 : F)%:P :> {poly F} by rewrite polyC0 subr0.
  rewrite coprimep_XsubC /root M0 -(@phi_nat 82%Z) //. apply/eqP => H.
  have := @phi_inj 82%Z 0%Z ltac:(rewrite /p; lia) ltac:(rewrite /p; lia). rewrite H phi0 => /(_ erefl). by [].
Qed.

Lemma dvd_Xn a (R : {poly F}) : Flat.M %| 'X ^+ a * R -> Flat.M %| R.
Proof. by rewrite Gauss_dvdpr // coprimep_expr // M_coprime_X. Qed.

(** ** The number of relations, for the program's [COMMIT] *)

Definition unit_ring : ring_ops := {|
  Relations.carrier := unit;
  radd _ _ := tt; rsub _ _ := tt; rmul _ _ := tt; rk _ := tt; rX := tt;
  reven _ := tt; rconj_sub _ _ := tt |}.

Lemma unit_hom (R : ring_ops) : @rhom R unit_ring (fun _ => tt).
Proof. by split. Qed.

Lemma size_relations (R : ring_ops) v lines :
  size (Relations.relations R v lines Loop.COMMIT) = size (Relations.parities Loop.COMMIT).
Proof. by rewrite -(size_map (fun _ => tt)) (relations_hom (unit_hom R)); vm_compute. Qed.

Lemma size_parities : size (Relations.parities Loop.COMMIT) = 128%N.
Proof. by vm_compute. Qed.

(** ** Root counting for the program

    Stated for any commit list with as many parities as relations ([root_count_gen]), so that nothing concrete
    meets the kernel's conversion at [Qed]; [root_count_prog] is its instance for [COMMIT]. *)

Theorem root_count_gen v lines commit r z (Q : {poly F}) :
  let Rs := Relations.relations poly_ring v lines commit in
  let odds := Relations.parities commit in
  size odds = size Rs ->
  phi (Relations.combine_rels (Relations.num_ring z) (Relations.relations (Relations.num_ring z) v lines commit)
         odds r) = (Q * Flat.M).[phi z] ->
  (forall j, (j < size Rs)%N -> Flat.M %| Rs`_j) \/ phi r \in bad_rE Flat.M (xrels Rs odds) (cexps odds) \/
  (combineE (xrels Rs odds) (cexps odds) (phi r) - Q * Flat.M != 0 /\
   root (combineE (xrels Rs odds) (cexps odds) (phi r) - Q * Flat.M) (phi z)).
Proof.
  move=> Rs odds Hs.
  have Hx : size (cexps odds) = size (xrels Rs odds) by rewrite (size_xrels Hs) size_cexps.
  rewrite combine_at_z (combine_poly r Hs) => Hz.
  case: (root_countE Flat.M_monic Hx (cexps_uniq odds) Hz) => [Hall|[Hr|Hz']];
    [left|right; left|right; right]; [|exact: Hr|exact: Hz'].
  move=> j Hj. apply: (@dvd_Xn (nat_of_bool (~~ odds`_j))).
  have Hj' : (j < size (xrels Rs odds))%N by rewrite (size_xrels Hs).
  have Hz' : (j < size (zip Rs odds))%N by rewrite size_zip Hs minnn.
  move: (Hall j Hj'). by rewrite /xrels (nth_map (0, false) _ _ Hz') (nth_zip _ _ _ (esym Hs)).
Qed.

Theorem root_count_prog v lines r z (Q : {poly F}) :
  let Rs := Relations.relations poly_ring v lines Loop.COMMIT in
  let odds := Relations.parities Loop.COMMIT in
  phi (Relations.combine_rels (Relations.num_ring z) (Relations.relations (Relations.num_ring z) v lines Loop.COMMIT)
         odds r) = (Q * Flat.M).[phi z] ->
  (forall j, (j < size Rs)%N -> Flat.M %| Rs`_j) \/ phi r \in bad_rE Flat.M (xrels Rs odds) (cexps odds) \/
  (combineE (xrels Rs odds) (cexps odds) (phi r) - Q * Flat.M != 0 /\
   root (combineE (xrels Rs odds) (cexps odds) (phi r) - Q * Flat.M) (phi z)).
Proof.
  move=> Rs odds. have Hs : size odds = size Rs by rewrite /Rs /odds size_relations.
  exact: (@root_count_gen v lines Loop.COMMIT r z Q Hs).
Qed.

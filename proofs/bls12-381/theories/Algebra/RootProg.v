(** * Root counting for the program's combination of its relations (B8)

    New.  [Relations.combine_rels] sums the relations as S = S_o + r S_e, each half by Horner's rule in r2: so the
    relation j gets the monomial r^(a_j) r2^(b_j), a_j = 1 for the even ones (S_e), b_j the number of later
    relations of its parity ([exps]).  These pairs are distinct ([exps_uniq]), and over [poly_ring] S is
    [RootCount2.combine2] for them ([combine_poly]).  There are 104 relations for [COMMIT] ([size_relations]: a map
    to the one-point ring is a morphism, and its relations are computed).

    [root_count_prog]: if the program's number S at z (over [num_ring z]) is Q(z) M(z) in F_p, for M = w^12 - 2 w^6
    + 2, then M divides each polynomial relation, or (r, r2) is a bad pair ([bad2_set]), or z is a root of the
    nonzero S - Q M.  From [Param.combine_at_z] and [RootCount2.root_count2] (D-B-21). *)

From Stdlib Require Import ZArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset bigop ssralg.
From mathcomp Require Import poly polydiv zmodp ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Algebra.Param Algebra.RootCount2.
From BLS12381 Require Math.Flat Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rfull, rconj_full, rconj_sub).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** The monomials *)

(** Relation j's exponents (a_j, b_j): a_j = 1 if it is even, b_j the number of later ones of its parity. *)
Fixpoint exps (os : seq bool) : seq (nat * nat) :=
  if os is o :: os' then (nat_of_bool (~~ o), count_mem o os') :: exps os' else [::].

Lemma size_exps os : size (exps os) = size os.
Proof. by elim: os => //= o os ->. Qed.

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

(** ** The combination over [poly_ring] *)

(** [Relations.combine_rels]' step. *)
Definition cstep (R : ring_ops) (r2 : Z) := fun (acc : R * R) (ro : R * bool) =>
  let (ae, ao) := acc in
  if snd ro then (ae, radd R (rmul R ao (rk R r2)) (fst ro)) else (radd R (rmul R ae (rk R r2)) (fst ro), ao).

Lemma combine_rels_cstep (R : ring_ops) rels odds r r2 :
  Relations.combine_rels R rels odds r r2 =
  let (ae, ao) := fold_left (@cstep R r2) (List.combine rels odds) (rk R 0, rk R 0) in radd R ao (rmul R (rk R r) ae).
Proof. by []. Qed.

Lemma combine2_cons (Rs : seq {poly F}) R0 es e0 r r2 :
  combine2 (R0 :: Rs) (e0 :: es) r r2 = (r ^+ e0.1 * r2 ^+ e0.2) *: R0 + combine2 Rs es r r2.
Proof. by rewrite /combine2 big_ord_recl. Qed.

Lemma fold_cstep (rels : seq {poly F}) odds (r r2 : Z) (ae ao : {poly F}) : size odds = size rels ->
  let p := fold_left (@cstep poly_ring r2) (List.combine rels odds) (ae, ao) in
  p.2 + (phi r)%:P * p.1 =
  ao * (phi r2)%:P ^+ count_mem true odds + (phi r)%:P * (ae * (phi r2)%:P ^+ count_mem false odds) +
  combine2 rels (exps odds) (phi r) (phi r2).
Proof.
  elim: rels odds ae ao => [|R0 rels IH] [|o odds] ae ao //= Hs.
  - by rewrite /combine2 big_ord0 !expr0 !mulr1 addr0.
  move: Hs => [Hs].
  case: o; rewrite (IH _ _ _ Hs) combine2_cons -mul_polyC rmorphM !rmorphXn /= ?add1n ?add0n ?expr0 ?expr1 ?exprS;
    ring.
Qed.

Theorem combine_poly rels odds r r2 : size odds = size rels ->
  Relations.combine_rels poly_ring rels odds r r2 = combine2 rels (exps odds) (phi r) (phi r2).
Proof.
  move=> Hs. rewrite combine_rels_cstep. have := fold_cstep r r2 (phi 0)%:P (phi 0)%:P Hs.
  case: (fold_left _ _ _) => ae ao /= ->. by rewrite phi0 !mul0r mulr0 !add0r.
Qed.

(** ** The number of relations *)

Definition unit_ring : ring_ops := {|
  Relations.carrier := unit;
  radd _ _ := tt; rsub _ _ := tt; rmul _ _ := tt; rk _ := tt; rX := tt;
  reven _ := tt; rfull _ := tt; rconj_full _ := tt; rconj_sub _ _ := tt |}.

Lemma unit_hom (R : ring_ops) : @rhom R unit_ring (fun _ => tt).
Proof. by split. Qed.

Lemma size_relations (R : ring_ops) v lines : size (Relations.relations R v lines Relations.COMMIT) = 104%N.
Proof. by rewrite -(size_map (fun _ => tt)) (relations_hom (unit_hom R)); vm_compute. Qed.

Lemma size_parities : size (Relations.parities Relations.COMMIT) = 104%N.
Proof. by vm_compute. Qed.

(** ** Root counting for the program *)

Theorem root_count_prog v lines r r2 z (Q : {poly F}) :
  let Rs := Relations.relations poly_ring v lines Relations.COMMIT in
  let es := exps (Relations.parities Relations.COMMIT) in
  let S := combine2 Rs es (phi r) (phi r2) in
  phi (Relations.combine_rels (Relations.num_ring z) (Relations.relations (Relations.num_ring z) v lines Relations.COMMIT)
         (Relations.parities Relations.COMMIT) r r2) = (Q * Flat.M).[phi z] ->
  (forall j, (j < size Rs)%N -> Flat.M %| Rs`_j) \/ (phi r, phi r2) \in bad2_set Flat.M Rs es \/
  (S - Q * Flat.M != 0 /\ root (S - Q * Flat.M) (phi z)).
Proof.
  move=> Rs es S. have Hs : size (Relations.parities Relations.COMMIT) = size Rs.
  { by rewrite /Rs size_parities size_relations. }
  rewrite combine_at_z (combine_poly r r2 Hs).
  apply: root_count2; first exact: Flat.M_monic.
  - by rewrite size_exps.
  - exact: exps_uniq.
Qed.

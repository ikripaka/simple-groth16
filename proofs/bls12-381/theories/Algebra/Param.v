(** * The relations at z are the polynomial relations evaluated at z (B8)

    New (BN254's M6b has no proof to copy).  [Pairing/Relations.v] writes the relations once, over [ring_ops]: a
    ring's operations, no laws.  A map h between two of them that carries every operation over ([rhom]) carries
    the relations over ([relations_hom]) and their combination ([combine_hom]): the definitions are read twice,
    nothing else.

    The instances: [poly_ring], polynomials in w over F_p ([pairing.PolyRing]); [ring_at e x], any commutative ring
    A with F_p mapped in by e and w set to x.  Evaluation q |-> q^e(x) is an [rhom] from [poly_ring] to
    [ring_at e x] ([eval_hom]), and [phi] is one from [num_ring z] to [ring_at idfun (phi z)] ([num_hom]).  So the
    numbers the program computes at z are the polynomial relations evaluated at z ([relations_at_z],
    [combine_at_z]).  With e the embedding of F_p in F_p12 and x = w, [eval_hom] gives the relations in F_p12. *)

From Stdlib Require Import ZArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly zmodp.
From BLS12381 Require Import Base.Params Math.Fields.
From BLS12381 Require Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rfull, rconj_full, rconj_sub, lstate, lx, ly,
  lD, lfl, Build_lstate, values, vB, vac, vtau).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.

Local Notation F := 'F_pn.

(** ** Maps that carry a ring's operations *)

Record rhom (R1 R2 : ring_ops) (h : R1 -> R2) : Prop := RHom {
  h_add a b : h (radd R1 a b) = radd R2 (h a) (h b);
  h_sub a b : h (rsub R1 a b) = rsub R2 (h a) (h b);
  h_mul a b : h (rmul R1 a b) = rmul R2 (h a) (h b);
  h_k c : h (rk R1 c) = rk R2 c;
  h_X : h (rX R1) = rX R2;
  h_even a : h (reven R1 a) = reven R2 a;
  h_full a : h (rfull R1 a) = rfull R2 a;
  h_conj_full a : h (rconj_full R1 a) = rconj_full R2 a;
  h_conj_sub a b : h (rconj_sub R1 a b) = rconj_sub R2 (h a) (h b) }.

(** [Relations.v]'s [++] is [List.app]; [map] here is [seq.map]. *)
Lemma map_lapp (A B : Type) (f : A -> B) (a b : list A) : map f (a ++ b)%list = (map f a ++ map f b)%list.
Proof. by elim: a => //= x a ->. Qed.

(** A fold's step, without [simpl] (which would unfold [Relations.step] on a pair). *)
Lemma fold_left_cons (A B : Type) (f : A -> B -> A) b l a : fold_left f (b :: l) a = fold_left f l (f a b).
Proof. by []. Qed.

Lemma xpowSS (R : ring_ops) n : Relations.xpow R n.+2 = rmul R (Relations.xpow R n.+1) (rX R).
Proof. by []. Qed.

Section Hom.
Variables (R1 R2 : ring_ops) (h : R1 -> R2).
Hypothesis H : rhom h.

Ltac push := do 12 rewrite ?(h_add H) ?(h_sub H) ?(h_mul H) ?(h_k H) ?(h_X H) ?(h_even H) ?(h_full H)
  ?(h_conj_full H) ?(h_conj_sub H).

Lemma h_phi a : h (Relations.phi R1 a) = Relations.phi R2 a.
Proof. rewrite /Relations.phi /Relations.U /Relations.X3 /Relations.X2. by push. Qed.

Lemma h_xpow n : h (Relations.xpow R1 n) = Relations.xpow R2 n.
Proof.
  elim: n => [|n IH]; first by rewrite /= (h_k H).
  case: n IH => [|n] IH; first by rewrite /= (h_X H).
  by rewrite !xpowSS (h_mul H) IH (h_X H).
Qed.

(** The folds of [Relations], with the accumulators related by h. *)
Lemma h_frob_fold (rest : list (nat * Z)) t :
  h (fold_left (fun t ng => radd R1 t (rmul R1 (rk R1 (snd ng)) (Relations.xpow R1 (fst ng)))) rest t) =
  fold_left (fun t ng => radd R2 t (rmul R2 (rk R2 (snd ng)) (Relations.xpow R2 (fst ng)))) rest (h t).
Proof. elim: rest t => [|ng rest IH] t //=. by rewrite IH (h_add H) (h_mul H) (h_k H) h_xpow. Qed.

Lemma h_frob_w : h (Relations.frob_w R1) = Relations.frob_w R2.
Proof.
  rewrite /Relations.frob_w. case: FROB_W => [|[n0 g0] rest]; first by rewrite (h_k H).
  by rewrite h_frob_fold (h_mul H) (h_k H) h_xpow.
Qed.

Lemma h_horner (cs : list Z) t2 t2' acc : h t2 = t2' ->
  h (fold_left (fun acc c => radd R1 (rmul R1 acc t2) (rk R1 c)) cs acc) =
  fold_left (fun acc c => radd R2 (rmul R2 acc t2') (rk R2 c)) cs (h acc).
Proof. move=> Ht. elim: cs acc => [|c cs IH] acc //=. by rewrite IH (h_add H) (h_mul H) (h_k H) Ht. Qed.

Lemma h_frob_even a : h (Relations.frob_even R1 a) = Relations.frob_even R2 a.
Proof.
  have Ht : h (rmul R1 (Relations.frob_w R1) (Relations.frob_w R1)) =
            rmul R2 (Relations.frob_w R2) (Relations.frob_w R2) by rewrite (h_mul H) h_frob_w.
  by rewrite /Relations.frob_even /= (h_horner _ _ Ht) (h_k H).
Qed.

Lemma h_last_relation v N D :
  h (Relations.last_relation R1 v N D) = Relations.last_relation R2 v (h N) (h D).
Proof.
  rewrite /Relations.last_relation; cbv zeta. rewrite -h_frob_even -h_frob_w.
  (* opaque, so that [push] does not unfold them by conversion *)
  move: (Relations.frob_even R1 (vac v)) (Relations.frob_w R1) => a t. by push.
Qed.

Lemma h_wfold (ws : list (list Z)) D :
  h (fold_left (fun D a => rmul R1 D (rsub R1 (reven R1 a) (rX R1))) ws D) =
  fold_left (fun D a => rmul R2 D (rsub R2 (reven R2 a) (rX R2))) ws (h D).
Proof. elim: ws D => [|a ws IH] D //=. by rewrite IH (h_mul H) (h_sub H) (h_even H) (h_X H). Qed.

(** A state's image: its three ring values mapped, the committed coefficients kept. *)
Definition hst (s : lstate R1) : lstate R2 := Build_lstate R2 (h (lx _ s)) (h (ly _ s)) (h (lD _ s)) (lfl _ s).

Lemma step_hom v lines commit cp (acc : lstate R1 * list R1) ik :
  Relations.step R2 v lines commit (h cp) (hst acc.1, map h acc.2) ik =
  (hst (Relations.step R1 v lines commit cp acc ik).1, map h (Relations.step R1 v lines commit cp acc ik).2).
Proof.
  case: acc => s rels. case: ik => i kd.
  rewrite /Relations.step /Relations.line /hst /=.
  (* [push] may unfold [Relations.phi] on one side only: the two sides are then equal by conversion *)
  by case: kd; case: (List.nth i commit false); rewrite /= ?map_lapp /=; push; rewrite ?h_wfold; push.
Qed.

Lemma fold_step_hom v lines commit cp l (acc : lstate R1 * list R1) :
  fold_left (Relations.step R2 v lines commit (h cp)) l (hst acc.1, map h acc.2) =
  (hst (fold_left (Relations.step R1 v lines commit cp) l acc).1,
   map h (fold_left (Relations.step R1 v lines commit cp) l acc).2).
Proof. elim: l acc => [|ik l IH] acc //. by rewrite !fold_left_cons step_hom IH. Qed.

Theorem relations_hom v lines commit :
  map h (Relations.relations R1 v lines commit) = Relations.relations R2 v lines commit.
Proof.
  rewrite /Relations.relations.
  set cp1 := radd R1 _ _. set cp2 := radd R2 _ _.
  have Ecp : h cp1 = cp2 by rewrite /cp1 /cp2 (h_add H) (h_even H) (h_X H).
  set s1 := Build_lstate R1 _ _ _ _. set s2 := Build_lstate R2 _ _ _ _.
  have E0 : (s2, [::]) = (hst s1, map h [::]) by rewrite /s1 /s2 /hst /= !h_phi Ecp.
  rewrite E0 -Ecp (fold_step_hom _ _ _ _ _ (s1, [::])).
  case: (fold_left _ _ _) => s rels /=. rewrite map_lapp /=.
  by rewrite (h_sub H) (h_sub H) !h_phi h_last_relation (h_conj_full H).
Qed.

Lemma combine_fold_hom (rels : list R1) (odds : list bool) (r2 : Z) (acc : R1 * R1) :
  let f (R : ring_ops) := fun (acc : R * R) (ro : R * bool) => let (ae, ao) := acc in
    if snd ro then (ae, radd R (rmul R ao (rk R r2)) (fst ro)) else (radd R (rmul R ae (rk R r2)) (fst ro), ao) in
  fold_left (f R2) (combine (map h rels) odds) (h acc.1, h acc.2) =
  (h (fold_left (f R1) (combine rels odds) acc).1, h (fold_left (f R1) (combine rels odds) acc).2).
Proof.
  move=> f. elim: rels odds acc => [|a rels IH] [|o odds] [ae ao] //=.
  rewrite -IH. by case: o => /=; rewrite (h_add H) (h_mul H) (h_k H).
Qed.

Theorem combine_hom rels odds r r2 :
  h (Relations.combine_rels R1 rels odds r r2) = Relations.combine_rels R2 (map h rels) odds r r2.
Proof.
  rewrite /Relations.combine_rels -(h_k H 0) (combine_fold_hom _ _ _ (rk R1 0, rk R1 0)).
  case: (fold_left _ _ _) => ae ao /=. by rewrite (h_add H) (h_mul H) (h_k H).
Qed.

End Hom.

(** ** The instances *)

Local Open Scope ring_scope.

(** A list of coefficients as a polynomial over F_p, lowest first. *)
Definition pphi (a : list Z) : {poly F} := Poly (map phi a).

(** [pairing.PolyRing]: [reven] a is a(w^2), [rconj_full] a is a(−w). *)
Definition poly_ring : ring_ops := {|
  carrier := {poly F};
  radd a b := a + b; rsub a b := a - b; rmul a b := a * b;
  rk c := (phi c)%:P; rX := 'X;
  reven a := pphi a \Po 'X^2; rfull a := pphi a; rconj_full a := pphi a \Po - 'X;
  rconj_sub a b := a - b |}.

(** A commutative ring A, F_p mapped in by e, the variable set to x. *)
Definition ring_at (A : comNzRingType) (e : {rmorphism F -> A}) (x : A) : ring_ops := {|
  carrier := A;
  radd a b := a + b; rsub a b := a - b; rmul a b := a * b;
  rk c := e (phi c); rX := x;
  reven a := (map_poly e (pphi a)).[x ^+ 2]; rfull a := (map_poly e (pphi a)).[x];
  rconj_full a := (map_poly e (pphi a)).[- x];
  rconj_sub a b := a - b |}.

(** Evaluation, after e on the coefficients. *)
Theorem eval_hom (A : comNzRingType) (e : {rmorphism F -> A}) (x : A) :
  @rhom poly_ring (ring_at e x) (fun q => (map_poly e q).[x]).
Proof.
  split=> /=.
  - by move=> a b; rewrite rmorphD hornerD.
  - by move=> a b; rewrite rmorphB hornerD hornerN.
  - by move=> a b; rewrite rmorphM hornerM.
  - by move=> c; rewrite map_polyC hornerC.
  - by rewrite map_polyX hornerX.
  - by move=> a; rewrite map_comp_poly horner_comp map_polyXn hornerXn.
  - by [].
  - move=> a. have EX : map_poly e (- 'X) = - 'X by rewrite rmorphN /= map_polyX.
    by rewrite map_comp_poly horner_comp EX hornerN hornerX.
  - by move=> a b; rewrite rmorphB hornerD hornerN.
Qed.

(** [peval] is Horner's rule on the coefficients' images. *)
Lemma phi_peval a y : phi (Relations.peval a y) = (pphi a).[phi y].
Proof.
  elim: a => [|c a IH] /=; first by rewrite phi0 horner0.
  by rewrite phi_mod phiD phiM IH horner_cons.
Qed.

Lemma map_idfun (q : {poly F}) : map_poly idfun q = q.
Proof. exact: map_poly_id. Qed.

(** [phi] carries F_p with the variable set to z ([num_ring z], on Z) to F_p at [phi z]. *)
Theorem num_hom z : @rhom (Relations.num_ring z) (ring_at idfun (phi z)) phi.
Proof.
  split=> /=.
  - by move=> a b; rewrite phi_mod phiD.
  - by move=> a b; rewrite phi_mod phiB.
  - by move=> a b; rewrite phi_mod phiM.
  - by move=> c; rewrite phi_mod.
  - by rewrite phi_mod.
  - by move=> a; rewrite phi_peval map_idfun phi_mod phiM phi_mod expr2.
  - by move=> a; rewrite phi_peval map_idfun phi_mod.
  - by move=> a; rewrite phi_peval map_idfun phi_mod phiN phi_mod.
  - by move=> a b; rewrite phi_mod phiB.
Qed.

(** ** The program's numbers at z are the polynomials' values at z *)

Theorem relations_at_z z v lines commit :
  map phi (Relations.relations (Relations.num_ring z) v lines commit) =
  map (fun q => q.[phi z]) (Relations.relations poly_ring v lines commit).
Proof.
  rewrite (relations_hom (num_hom z)) -(relations_hom (eval_hom idfun (phi z))).
  apply: eq_map => q /=. by rewrite map_idfun.
Qed.

Theorem combine_at_z z v lines commit r r2 :
  let odds := Relations.parities commit in
  phi (Relations.combine_rels (Relations.num_ring z) (Relations.relations (Relations.num_ring z) v lines commit)
                              odds r r2) =
  (Relations.combine_rels poly_ring (Relations.relations poly_ring v lines commit) odds r r2).[phi z].
Proof.
  move=> odds. rewrite (combine_hom (num_hom z)) relations_at_z.
  have -> : map (fun q => q.[phi z]) (Relations.relations poly_ring v lines commit) =
            map (fun q => (map_poly idfun q).[phi z]) (Relations.relations poly_ring v lines commit).
  { apply: eq_map => q. by rewrite map_idfun. }
  by rewrite -(combine_hom (eval_hom idfun (phi z))) map_idfun.
Qed.

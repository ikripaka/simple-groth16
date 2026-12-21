(** * Parametricity: the relations at z are the polynomial relations evaluated at z (M6b)

    Copied from BLS12-381's [Algebra/Param.v] (track B, D-B-20) and adapted to BN254's [Pairing/Relations.v]:
    [ring_ops] has no [rfull]/[rconj_full]; the state is (x, y, N, D); a step's window factors are the pairs
    (σ(b) ± b₂) with a factor w for an odd count; [frob_w n] for n = 1, 2, 3; [combine_rels] is S_o + r w S_e
    with r² computed.

    [Pairing/Relations.v] writes the relations once, over [ring_ops]: a ring's operations, no laws.  A map h
    between two of them that carries every operation over ([rhom]) carries the relations over
    ([relations_hom]) and their combination ([combine_hom]).

    The instances: [poly_ring], polynomials in w over F_p ([pairing.PolyRing]); [ring_at e x], any commutative
    ring A with F_p mapped in by e and w set to x.  Evaluation q ↦ q^e(x) is an [rhom] from [poly_ring] to
    [ring_at e x] ([eval_hom]), and [phi] is one from [num_ring z] to [ring_at idfun (phi z)] ([num_hom]).  So
    the numbers the program computes at z are the polynomial relations evaluated at z ([relations_at_z],
    [combine_at_z]).  With e the embedding of F_p in F_p12 and x = w, [eval_hom] gives the relations in F_p12. *)

From Stdlib Require Import ZArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly zmodp.
From BN254 Require Import Arith.Constants Math.Fields.
From BN254 Require Pairing.Relations.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rconj_sub, lstate, lx, ly, lN, lD,
  Build_lstate, values, vB, vac, vtau, vwin).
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

Ltac push := do 40 rewrite ?(h_add H) ?(h_sub H) ?(h_mul H) ?(h_k H) ?(h_X H) ?(h_even H) ?(h_conj_sub H).

Lemma h_X3 : h (Relations.X3 R1) = Relations.X3 R2.
Proof. rewrite /Relations.X3. by push. Qed.

Lemma h_X5 : h (Relations.X5 R1) = Relations.X5 R2.
Proof. rewrite /Relations.X5 /Relations.X3. by push. Qed.

Lemma h_phi a : h (Relations.phi R1 a) = Relations.phi R2 a.
Proof. rewrite /Relations.phi /Relations.U /Relations.X3. by push. Qed.

Lemma h_sigma b : h (Relations.sigma R1 b) = Relations.sigma R2 b.
Proof.
  rewrite /Relations.sigma /Relations.X5 /Relations.X3 /Relations.phi /Relations.U; cbv zeta. by push.
Qed.

Lemma h_odd_line Pt c3 c4 :
  h (Relations.odd_line R1 Pt c3 c4) = Relations.odd_line R2 Pt (h c3) (h c4).
Proof. rewrite /Relations.odd_line /Relations.X3. by push. Qed.

Lemma h_xpow n : h (Relations.xpow R1 n) = Relations.xpow R2 n.
Proof.
  elim: n => [|n IH]; first by rewrite /= (h_k H).
  case: n IH => [|n] IH; first by rewrite /= (h_X H).
  by rewrite !xpowSS (h_mul H) IH (h_X H).
Qed.

Lemma h_frob_fold (rest : list (nat * Z)) t :
  h (fold_left (fun t ng => radd R1 t (rmul R1 (rk R1 (snd ng)) (Relations.xpow R1 (fst ng)))) rest t) =
  fold_left (fun t ng => radd R2 t (rmul R2 (rk R2 (snd ng)) (Relations.xpow R2 (fst ng)))) rest (h t).
Proof. elim: rest t => [|ng rest IH] t //=. by rewrite IH (h_add H) (h_mul H) (h_k H) h_xpow. Qed.

Lemma h_frob_w n : h (Relations.frob_w R1 n) = Relations.frob_w R2 n.
Proof. by rewrite /Relations.frob_w h_frob_fold (h_k H). Qed.

Lemma h_horner (cs : list Z) t2 t2' acc : h t2 = t2' ->
  h (fold_left (fun acc c => radd R1 (rmul R1 acc t2) (rk R1 c)) cs acc) =
  fold_left (fun acc c => radd R2 (rmul R2 acc t2') (rk R2 c)) cs (h acc).
Proof. move=> Ht. elim: cs acc => [|c cs IH] acc //=. by rewrite IH (h_add H) (h_mul H) (h_k H) Ht. Qed.

Lemma h_frob_even a n : h (Relations.frob_even R1 a n) = Relations.frob_even R2 a n.
Proof.
  have Ht : h (rmul R1 (Relations.frob_w R1 n) (Relations.frob_w R1 n)) =
            rmul R2 (Relations.frob_w R2 n) (Relations.frob_w R2 n) by rewrite (h_mul H) h_frob_w.
  by rewrite /Relations.frob_even /= (h_horner _ _ Ht) (h_k H).
Qed.

Lemma h_last_relation v N D :
  h (Relations.last_relation R1 v N D) = Relations.last_relation R2 v (h N) (h D).
Proof.
  rewrite /Relations.last_relation; cbv zeta. rewrite -!h_frob_even -!h_frob_w.
  (* opaque, so that [push] does not unfold them by conversion *)
  move: (Relations.frob_even R1 (vac v) 1) (Relations.frob_even R1 (vac v) 2) (Relations.frob_even R1 (vac v) 3)
        (Relations.frob_w R1 1) (Relations.frob_w R1 2) (Relations.frob_w R1 3) => a1 a2 a3 t1 t2 t3.
  by push.
Qed.

(** The window factors' fold, with the pair of accumulators related by h. *)
Definition wstep (R : ring_ops) (nd : R * R) (b : Relations.fp2 * Relations.fp2) : R * R :=
  (rmul R (fst nd) (radd R (Relations.sigma R b) (Relations.phi R (snd b))),
   rmul R (snd nd) (rsub R (Relations.sigma R b) (Relations.phi R (snd b)))).

Lemma h_wfold wins N D :
  fold_left (@wstep R2) wins (h N, h D) =
  (h (fst (fold_left (@wstep R1) wins (N, D))), h (snd (fold_left (@wstep R1) wins (N, D)))).
Proof.
  elim: wins N D => [|b wins IH] N D //=. rewrite -IH /wstep /=.
  by rewrite (h_mul H) (h_mul H) (h_add H) (h_sub H) h_sigma h_phi.
Qed.

Lemma h_wfst wins N D :
  fst (fold_left (@wstep R2) wins (h N, h D)) = h (fst (fold_left (@wstep R1) wins (N, D))).
Proof. by rewrite h_wfold. Qed.
Lemma h_wsnd wins N D :
  snd (fold_left (@wstep R2) wins (h N, h D)) = h (snd (fold_left (@wstep R1) wins (N, D))).
Proof. by rewrite h_wfold. Qed.

(** A state's image. *)
Definition hst (s : lstate R1) : lstate R2 := Build_lstate R2 (h (lx _ s)) (h (ly _ s)) (h (lN _ s)) (h (lD _ s)).

(** Each case of a step: [push] h inward on the right, fold the window products back into R2's
    ([h_wfst], [h_wsnd]), push again; the two sides are then equal by conversion. *)
Lemma step_hom v lines commit cm cp (acc : lstate R1 * list R1) ik :
  Relations.step R2 v lines commit (h cm) (h cp) (hst acc.1, map h acc.2) ik =
  (hst (Relations.step R1 v lines commit cm cp acc ik).1,
   map h (Relations.step R1 v lines commit cm cp acc ik).2).
Proof.
  case: acc => s rels. case: ik => i kd.
  rewrite /Relations.step /hst.
  case: kd; cbv zeta beta iota; case: (Nat.odd _); case: (List.nth i commit false);
    rewrite /= ?map_lapp /=; push; rewrite -?h_wfst -?h_wsnd; push; rewrite ?h_phi ?h_odd_line; push;
    by [].
Qed.

Lemma fold_step_hom v lines commit cm cp l (acc : lstate R1 * list R1) :
  fold_left (Relations.step R2 v lines commit (h cm) (h cp)) l (hst acc.1, map h acc.2) =
  (hst (fold_left (Relations.step R1 v lines commit cm cp) l acc).1,
   map h (fold_left (Relations.step R1 v lines commit cm cp) l acc).2).
Proof. elim: l acc => [|ik l IH] acc //. by rewrite !fold_left_cons step_hom IH. Qed.

Theorem relations_hom v lines commit :
  map h (Relations.relations R1 v lines commit) = Relations.relations R2 v lines commit.
Proof.
  rewrite /Relations.relations.
  set ac1 := reven R1 _. set ac2 := reven R2 _.
  have Eac : h ac1 = ac2 by rewrite /ac1 /ac2 (h_even H).
  have Ecp : h (radd R1 ac1 (rX R1)) = radd R2 ac2 (rX R2) by rewrite (h_add H) Eac (h_X H).
  have Ecm : h (rsub R1 ac1 (rX R1)) = rsub R2 ac2 (rX R2) by rewrite (h_sub H) Eac (h_X H).
  set s1 := Build_lstate R1 _ _ _ _. set s2 := Build_lstate R2 _ _ _ _.
  have E0 : (s2, [::]) = (hst s1, map h [::]) by rewrite /s1 /s2 /hst /= !h_phi Ecp Ecm.
  rewrite E0 -Ecp -Ecm (fold_step_hom _ _ _ _ _ _ (s1, [::])).
  case: (fold_left _ _ _) => s rels /=. rewrite map_lapp /=.
  by rewrite (h_sub H) (h_sub H) !h_phi h_last_relation.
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

Theorem combine_hom rels odds r :
  h (Relations.combine_rels R1 rels odds r) = Relations.combine_rels R2 (map h rels) odds r.
Proof.
  rewrite /Relations.combine_rels -(h_k H 0) (combine_fold_hom _ _ _ (rk R1 0, rk R1 0)).
  case: (fold_left _ _ _) => ae ao /=. by rewrite (h_add H) !(h_mul H) (h_k H) (h_X H).
Qed.

End Hom.

(** ** The instances *)

Local Open Scope ring_scope.

(** A list of coefficients as a polynomial over F_p, lowest first. *)
Definition pphi (a : list Z) : {poly F} := Poly (map phi a).

(** [pairing.PolyRing]: [reven] a is a(w^2). *)
Definition poly_ring : ring_ops := {|
  Relations.carrier := {poly F};
  radd a b := a + b; rsub a b := a - b; rmul a b := a * b;
  rk c := (phi c)%:P; rX := 'X;
  reven a := pphi a \Po 'X^2;
  rconj_sub a b := a - b |}.

(** A commutative ring A, F_p mapped in by e, the variable set to x. *)
Definition ring_at (A : comNzRingType) (e : {rmorphism F -> A}) (x : A) : ring_ops := {|
  Relations.carrier := A;
  radd a b := a + b; rsub a b := a - b; rmul a b := a * b;
  rk c := e (phi c); rX := x;
  reven a := (map_poly e (pphi a)).[x ^+ 2];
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

Theorem combine_at_z z v lines commit r :
  let odds := Relations.parities commit in
  phi (Relations.combine_rels (Relations.num_ring z) (Relations.relations (Relations.num_ring z) v lines commit)
                              odds r) =
  (Relations.combine_rels poly_ring (Relations.relations poly_ring v lines commit) odds r).[phi z].
Proof.
  move=> odds. rewrite (combine_hom (num_hom z)) relations_at_z.
  have -> : map (fun q => q.[phi z]) (Relations.relations poly_ring v lines commit) =
            map (fun q => (map_poly idfun q).[phi z]) (Relations.relations poly_ring v lines commit).
  { apply: eq_map => q. by rewrite map_idfun. }
  by rewrite -(combine_hom (eval_hom idfun (phi z))) map_idfun.
Qed.

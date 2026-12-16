(** * The relations in F_p12: the run's points (B8, links to [Relations])

    New.  [R12] reads [Relations] in F_p12: F_p by [Flat.E], w by w12 ([Param.ring_at]); [Param.eval_hom] makes it
    the polynomial relations evaluated at w12, so they are all 0 when M divides each ([rels12_zero]).  There
    an F_p2 constant of [Relations] is its image [emb (psi2 a)] ([phi12]), so the loop's points stay images of
    F_p2 points: the run [f2run] the witness's slopes define ([step12]).  If every relation is 0:

    - [link_steps]: the slope relations say that run is valid, [Steps.steps_ok B B sB] over [STEPS];
    - [link_end]: the two end relations say it ends at -psi(B), [Steps.steps_g2]'s hypothesis. *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly polydiv qpoly.
From mathcomp Require Import qfpoly zmodp finalg ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Algebra.Param.
From BLS12381 Require Math.Frobenius Math.G2 Algebra.Steps Algebra.MillerSpec Pairing.Relations.
From Common Require Import Math.Affine Math.GroupLaw.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rfull, rconj_full, rconj_sub, lstate, lx, ly,
  lD, lfl, Build_lstate, values, vP, vB, vC, vac, vlam, vf, vwin, vtau).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** [Relations] in F_p12. *)
Definition R12 : ring_ops := ring_at (E : {rmorphism F -> F12}) w12.

Lemma E_Z (c : Z) : (0 <= c)%Z -> E (phi c) = (Z.to_nat c)%:R.
Proof. move=> Hc. by rewrite phi_nat // rmorph_nat. Qed.

Lemma phi12 a : Relations.phi R12 a = emb (psi2 a).
Proof.
  rewrite /Relations.phi /Relations.U /Relations.X3 /Relations.X2 /= Frobenius.psi2_C rmorphD rmorphM /=.
  have W : w12 * w12 * w12 * (w12 * w12 * w12) = w12 ^+ 6 by ring.
  by rewrite W w12_6 phi1 rmorph1 [1 + _]addrC addrK.
Qed.

(** ** All relations are 0 in F_p12 when M divides them *)

(* [List.In] and [seq.map] by induction: converting to [\in] would unfold the relations (it hangs). *)
Lemma In_nth_seq (A : Type) (d : A) (l : seq A) x : In x l -> exists j, (j < size l)%N /\ nth d l j = x.
Proof.
  elim: l => [|a l IH] //= [-> | /IH [j [Hj Ej]]]; first by exists 0%N.
  by exists j.+1.
Qed.

Lemma Forall_smap (A B : Type) (P : B -> Prop) (f : A -> B) (l : seq A) :
  (forall x, In x l -> P (f x)) -> Forall P [seq f x | x <- l].
Proof.
  elim: l => [|a l IH] H /=; first by constructor.
  constructor; first by apply: H; left. apply: IH => x Hx. apply: H. by right.
Qed.

Lemma hm_M_div (q : {poly F}) : Flat.M %| q -> (map_poly E q).[w12] = 0.
Proof.
  case/dvdpP => c ->. rewrite rmorphM hornerM.
  have -> : (map_poly E Flat.M).[w12] = 0 by exact: M_root.
  by rewrite mulr0.
Qed.

Theorem rels12_zero v lines commit :
  (forall j, (j < size (Relations.relations poly_ring v lines commit))%N ->
     Flat.M %| (Relations.relations poly_ring v lines commit)`_j) ->
  Forall (fun x => x = 0) (Relations.relations R12 v lines commit).
Proof.
  move=> H. rewrite -(relations_hom (eval_hom (E : {rmorphism F -> F12}) w12)).
  (* generalize the list first: unification against [Relations.relations] would unfold it *)
  move: H; move: (Relations.relations poly_ring v lines commit) => L H.
  apply: Forall_smap => q /(In_nth_seq 0) [j [Hj <-]]. exact: hm_M_div (H j Hj).
Qed.

(* [emb]'s laws with [emb] itself on the right: [rmorphM] leaves its canonical structure there, which later
   rewrites do not match. *)
Lemma embB (a b : F2) : emb (a - b) = emb a - emb b. Proof. exact: rmorphB. Qed.
Lemma embM (a b : F2) : emb (a * b) = emb a * emb b. Proof. exact: rmorphM. Qed.
Lemma emb_nat n : emb n%:R = n%:R. Proof. exact: rmorph_nat. Qed.

(** ** The run of points the witness's slopes define *)

Definition Bv (v : values) : F2 * F2 := (psi2 (vB v).1, psi2 (vB v).2).
Lemma Bv1 v : (Bv v).1 = psi2 (vB v).1. Proof. by []. Qed.
Lemma Bv2 v : (Bv v).2 = psi2 (vB v).2. Proof. by []. Qed.

Fixpoint f2run (v : values) (l : list (nat * Base.Params.kind)) (T : F2 * F2) : seq Steps.step :=
  match l with
  | nil => [::]
  | (i, kd) :: l' =>
      let lam := psi2 (List.nth i (vlam v) (0, 0)%Z) in
      let T' := match kd with Base.Params.KD => Steps.dbl_next T lam | Base.Params.KA => Steps.add_next (Bv v) T lam end in
      (kd, lam, T') :: f2run v l' T'
  end.

Definition slope (v : values) (kd : Base.Params.kind) (T : F2 * F2) (lam : F2) : F2 :=
  match kd with Base.Params.KD => Steps.dbl_rel T lam | Base.Params.KA => Steps.add_rel (Bv v) T lam end.

(** A step appends to the list of relations; its state does not read it. *)
Lemma step_split (R : ring_ops) v lines commit cp (s : lstate R) rels ik :
  Relations.step R v lines commit cp (s, rels) ik =
  ((Relations.step R v lines commit cp (s, nil) ik).1, List.app rels (Relations.step R v lines commit cp (s, nil) ik).2).
Proof. case: ik => i kd. rewrite /Relations.step /=. by case: kd; case: (List.nth i commit false); rewrite /= ?app_assoc. Qed.

Lemma fold_split (R : ring_ops) v lines commit cp l (s : lstate R) rels :
  fold_left (Relations.step R v lines commit cp) l (s, rels) =
  ((fold_left (Relations.step R v lines commit cp) l (s, nil)).1,
   List.app rels (fold_left (Relations.step R v lines commit cp) l (s, nil)).2).
Proof.
  elim: l s rels => [|ik l IH] s rels; first by rewrite /= app_nil_r.
  rewrite !fold_left_cons step_split IH [in RHS]step_split [in RHS]IH. cbn [fst snd List.app].
  by rewrite app_assoc.
Qed.

(** One step in F_p12, from a state at the image of T: its first relation is the slope relation's image, and the
    next state is at the image of the next point. *)
Lemma step12 v lines commit cp (s : lstate R12) i kd T :
  lx _ s = emb T.1 -> ly _ s = emb T.2 ->
  let st := Relations.step R12 v lines commit cp (s, nil) (i, kd) in
  let lam := psi2 (List.nth i (vlam v) (0, 0)%Z) in
  let T' := match kd with Base.Params.KD => Steps.dbl_next T lam | Base.Params.KA => Steps.add_next (Bv v) T lam end in
  (exists ext, st.2 = emb (slope v kd T lam) :: ext) /\ lx _ st.1 = emb T'.1 /\ ly _ st.1 = emb T'.2.
Proof.
  move=> Hx Hy.
  have E2 : rk R12 2%Z = 2%:R by rewrite /= E_Z.
  have E3 : rk R12 3%Z = 3%:R by rewrite /= E_Z.
  move: E2 E3. cbn beta iota delta [R12 ring_at Relations.carrier Relations.rk]. move=> E2 E3.
  (* unfold [step] by hand: [/=] would unfold [phi] too *)
  case: kd; rewrite /Relations.step; cbn beta iota zeta; case: (List.nth i commit false);
  cbn beta iota zeta delta [R12 ring_at Relations.carrier Relations.radd Relations.rsub Relations.rmul Relations.rk];
  case: (Relations.line R12 (vP v) _ _) => eb ob; case: (Relations.line R12 (vC v) _ _) => ec oc;
  cbn beta iota zeta delta [lx ly fst snd List.app]; rewrite Hx Hy !phi12 ?E2 ?E3;
  (split; [eexists; apply: (f_equal2 cons); [ | reflexivity] | split]);
  cbn beta iota delta [slope Steps.dbl_rel Steps.add_rel Steps.dbl_next Steps.add_next Bv fst snd];
  by rewrite ?Bv1 ?Bv2; do ! rewrite ?embB ?embM ?emb_nat.
Qed.

Lemma run12 v lines commit cp l (s : lstate R12) rels T :
  lx _ s = emb T.1 -> ly _ s = emb T.2 ->
  Forall (fun x => x = 0) (fold_left (Relations.step R12 v lines commit cp) l (s, rels)).2 ->
  Steps.steps_ok (Bv v) T (f2run v l T) /\
  lx _ (fold_left (Relations.step R12 v lines commit cp) l (s, rels)).1 = emb (Steps.last_pt T (f2run v l T)).1 /\
  ly _ (fold_left (Relations.step R12 v lines commit cp) l (s, rels)).1 = emb (Steps.last_pt T (f2run v l T)).2.
Proof.
  elim: l s rels T => [|[i kd] l IH] s rels T Hx Hy; first by move=> _; split.
  rewrite !fold_left_cons step_split. have [[ext Est] [Hx' Hy']] := step12 v lines commit cp i kd Hx Hy.
  move: (Relations.step R12 v lines commit cp (s, nil) (i, kd)) Est Hx' Hy' => [s1 new].
  cbn [fst snd] => -> Hx' Hy' HF. cbn [f2run].
  have [Hok [Hlx Hly]] := IH s1 _ _ Hx' Hy' HF.
  split; last by split.
  split=> //. rewrite fold_split in HF. move/Forall_app: HF => [/Forall_app [_ H1] _]. have H0 := Forall_inv H1.
  have Hs : slope v kd T (psi2 (List.nth i (vlam v) (0, 0)%Z)) = 0.
  { apply: MillerSpec.emb_inj. by rewrite H0 rmorph0. }
  destruct kd; move: Hs; cbn beta iota zeta delta [Steps.step_ok slope]; by move=> Hs; split.
Qed.

Lemma kinds_f2run v l T : Steps.kinds (f2run v l T) = map snd l.
Proof. elim: l T => [|[i kd] l IH] T //. cbn [f2run]. by rewrite Steps.kinds_cons IH. Qed.

Lemma steps_list : map snd (combine (List.seq 0 (length STEPS)) STEPS) = STEPS.
Proof. by vm_compute. Qed.

(** The step's line in F_p12: c3 = 0 - lam and c4 = lam x - y give the spec's scaled line [MillerSpec.sline]. *)
Lemma line12 (Pt : Z * Z) (T : F2 * F2) (lam : F2) :
  let ln := Relations.line R12 Pt (rsub R12 (rk R12 0%Z) (emb lam)) (rsub R12 (rmul R12 (emb lam) (emb T.1)) (emb T.2)) in
  ln.1 + ln.2 = MillerSpec.sline (phi Pt.1, phi Pt.2) T lam.
Proof.
  cbn beta iota zeta delta [Relations.line Relations.X2 Relations.X3 R12 ring_at Relations.carrier Relations.radd
    Relations.rsub Relations.rmul Relations.rk Relations.rX fst snd].
  rewrite /MillerSpec.sline phi0 rmorph0 embB embM (rmorphN emb). cbn [fst snd]. ring.
Qed.

(** ** The links *)

(** The run of B over [STEPS] that the relations describe. *)
Definition sB (v : values) : seq Steps.step := f2run v (combine (List.seq 0 (length STEPS)) STEPS) (Bv v).

Theorem link_points v lines commit : Forall (fun x => x = 0) (Relations.relations R12 v lines commit) ->
  [/\ Steps.kinds (sB v) = STEPS, Steps.steps_ok (Bv v) (Bv v) (sB v) &
      Some (Steps.last_pt (Bv v) (sB v)) = neg (Math.G2.psio (Some (Bv v)))].
Proof.
  have Hpsi : Frobenius.psi (Bv v) =
              (psi2 (g2_frobenius (vB v)).1, psi2 (g2_frobenius (vB v)).2) by rewrite Frobenius.psi_g2.
  rewrite /Relations.relations /sB. cbv zeta.
  set cp := radd R12 _ _. set s0 := Build_lstate R12 _ _ _ _. set l := combine _ _.
  have H0x : lx _ s0 = emb (Bv v).1.
  { rewrite /s0. cbn beta iota delta [lx]. by rewrite phi12. }
  have H0y : ly _ s0 = emb (Bv v).2.
  { rewrite /s0. cbn beta iota delta [ly]. by rewrite phi12. }
  have R := @run12 v lines commit cp l s0 nil (Bv v) H0x H0y.
  move: R. case: (fold_left (Relations.step R12 v lines commit cp) l (s0, nil)) => s rels.
  cbn beta iota delta [fst snd R12 ring_at Relations.carrier Relations.rsub]. move=> R H.
  move/Forall_app: H => [Hr He]. have [Hok [Hlx Hly]] := R Hr.
  split; [by rewrite kinds_f2run /l steps_list | exact: Hok |].
  have E1 := Forall_inv He. have E2 := Forall_inv (Forall_inv_tail He).
  move: E1 E2. rewrite Hlx Hly !phi12 /Relations.end_point /g2_neg. cbn [fst snd]. rewrite Frobenius.psi2_neg.
  move=> /eqP; rewrite subr_eq0 => /eqP /MillerSpec.emb_inj Ex.
  move=> /eqP; rewrite subr_eq0 => /eqP /MillerSpec.emb_inj Ey.
  change (Math.G2.psio (Some (Bv v))) with (Some (Frobenius.psi (Bv v))). rewrite Hpsi /neg.
  by rewrite [Steps.last_pt _ _]surjective_pairing Ex Ey.
Qed.

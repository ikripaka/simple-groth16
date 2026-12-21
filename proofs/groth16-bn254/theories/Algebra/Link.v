(** * The relations in F_p12: the run's points (M6b, links to [Relations])

    From BLS12-381's [Algebra/Link.v], changed for BN254's [Pairing/Relations.v]: the state also carries N and D,
    which the point relations do not read; five step kinds, whose added point is [Steps.qpt] ([qpt12]); the
    doubling's slope relation has 3/2 ([E_half3]); the end relations are x, y of −ψ³(B).

    [T6.R12] reads [Relations] in F_p12; [Param.eval_hom] makes it the polynomial relations evaluated at w12, so they
    are all 0 when M divides each ([rels12_zero]).  An F_p2 constant of [Relations] is its image [emb (psi2 a)]
    ([T6.phi12]), so the loop's points stay images of F_p2 points: the run [f2run] the witness's slopes define
    ([step12]).  If every relation is 0 ([link_points]): that run is valid ([Steps.steps_ok] over [STEPS]) and ends
    at −ψ³(B), so [Steps.steps_g2] puts B in G2 and [Steps.steps_run] makes every step the group law. *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly polydiv qpoly.
From mathcomp Require Import qfpoly zmodp finalg ring_tactic.
From BN254 Require Import Arith.Constants Math.Fields Math.Flat Math.Curves Algebra.Param Algebra.T6.
From BN254 Require Math.Frobenius Math.Constants Math.GroupOrders Algebra.Steps Pairing.Relations Cert.Zp.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rconj_sub, lstate, lx, ly, lN, lD,
  Build_lstate, values, vP, vB, vC, vac, vlam, va, vwin, vtau, kind, KD, KAp, KAm, KF1, KF2, STEPS, step_point,
  g2_frobenius, g2_neg, f2neg, f2conj, f2mul, FROB3_2, FROB3_3).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation psio := Math.GroupOrders.psio.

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
Lemma emb_inj : injective emb. Proof. exact: (fmorph_inj (emb : {rmorphism F2 -> F12})). Qed.

Lemma E_nat (n : nat) : E (phi (Z.of_nat n)) = n%:R.
Proof. by rewrite phi_nat ?Nat2Z.id ?rmorph_nat //; lia. Qed.

Lemma E_half3 : E (phi Cert.Zp.half3) = emb (3%:R / 2%:R).
Proof.
  rewrite Math.Constants.half3_F. have H2 : (2%:R : F) != 0 := Math.Constants.two_neq0.
  rewrite (fmorph_div E) (fmorph_div emb) !rmorph_nat. by [].
Qed.

(** ** The added points *)

Definition Bv (v : values) : F2 * F2 := (psi2 (vB v).1, psi2 (vB v).2).

Lemma qpt12 v kd : (psi2 (step_point (vB v) kd).1, psi2 (step_point (vB v) kd).2) = Steps.qpt (Bv v) kd.
Proof.
  (* no [/=]: it would unfold [psi] and its [^+ pn] *)
  rewrite /Bv. case: kd; cbn [step_point Steps.qpt g2_neg fst snd]; try reflexivity.
  - by rewrite Frobenius.psi2_neg.
  - exact: Frobenius.psi_g2.
  - have H1 := Frobenius.psi_g2 (g2_frobenius (vB v)). have H2 := Frobenius.psi_g2 (vB v).
    by rewrite Frobenius.psi2_neg -H2 -H1.
Qed.

Lemma qpt12x v kd : psi2 (step_point (vB v) kd).1 = (Steps.qpt (Bv v) kd).1.
Proof. by rewrite -qpt12. Qed.
Lemma qpt12y v kd : psi2 (step_point (vB v) kd).2 = (Steps.qpt (Bv v) kd).2.
Proof. by rewrite -qpt12. Qed.

(** ** The run of points the witness's slopes define *)

Definition next (v : values) (kd : kind) (T : F2 * F2) (lam : F2) : F2 * F2 :=
  match kd with KD => Steps.dbl_next T lam | _ => Steps.add_next (Steps.qpt (Bv v) kd) T lam end.

Definition slope (v : values) (kd : kind) (T : F2 * F2) (lam : F2) : F2 :=
  match kd with KD => Steps.dbl_rel T lam | _ => Steps.add_rel (Steps.qpt (Bv v) kd) T lam end.

Fixpoint f2run (v : values) (l : list (nat * kind)) (T : F2 * F2) : seq Steps.step :=
  match l with
  | nil => [::]
  | (i, kd) :: l' =>
      let lam := psi2 (List.nth i (vlam v) (0, 0)%Z) in
      (kd, lam, next v kd T lam) :: f2run v l' (next v kd T lam)
  end.

(** A step appends to the list of relations; its state does not read it. *)
Lemma step_split (R : ring_ops) v lines commit cm cp (s : lstate R) rels ik :
  Relations.step R v lines commit cm cp (s, rels) ik =
  ((Relations.step R v lines commit cm cp (s, nil) ik).1,
   List.app rels (Relations.step R v lines commit cm cp (s, nil) ik).2).
Proof.
  case: ik => i kd. rewrite /Relations.step. cbv zeta.
  by case: (match kd with KD => _ | _ => _ end) => [[[? ?] ?] ?]; case: (List.nth i commit false).
Qed.

Lemma fold_split (R : ring_ops) v lines commit cm cp l (s : lstate R) rels :
  fold_left (Relations.step R v lines commit cm cp) l (s, rels) =
  ((fold_left (Relations.step R v lines commit cm cp) l (s, nil)).1,
   List.app rels (fold_left (Relations.step R v lines commit cm cp) l (s, nil)).2).
Proof.
  elim: l s rels => [|ik l IH] s rels; first by rewrite /= app_nil_r.
  rewrite !fold_left_cons step_split IH [in RHS]step_split [in RHS]IH. cbn [fst snd List.app].
  by rewrite app_assoc.
Qed.

(** The step's two point formulas, over variables (so that nothing unfolds [emb] or [psi2]). *)
Lemma dbl12 (x y l : F2) (h h2 : F12) : h = emb (3%:R / 2%:R) -> h2 = 2%:R ->
  emb l * emb y - h * (emb x * emb x) = emb (Steps.dbl_rel (x, y) l) /\
  emb l * emb l - h2 * emb x = emb (Steps.dbl_next (x, y) l).1 /\
  emb l * emb x - emb y - emb l * (emb l * emb l - h2 * emb x) = emb (Steps.dbl_next (x, y) l).2.
Proof.
  move=> -> ->. rewrite /Steps.dbl_rel /Steps.dbl_next /= expr2.
  split; first by rewrite embB (embM l y) (embM (3%:R / 2%:R) (x * x)) (embM x x).
  split; first by rewrite embB (embM l l) (embM 2%:R x) emb_nat.
  by rewrite !embB (embM l x) (embM l (l * l - 2%:R * x)) embB (embM l l) (embM 2%:R x) emb_nat.
Qed.

Lemma add12 (x y l : F2) (Q : F2 * F2) :
  emb l * (emb Q.1 - emb x) - (emb Q.2 - emb y) = emb (Steps.add_rel Q (x, y) l) /\
  emb l * emb l - emb x - emb Q.1 = emb (Steps.add_next Q (x, y) l).1 /\
  emb l * emb x - emb y - emb l * (emb l * emb l - emb x - emb Q.1) = emb (Steps.add_next Q (x, y) l).2.
Proof.
  rewrite /Steps.add_rel /Steps.add_next /=.
  split; first by rewrite !embB (embM l (Q.1 - x)) embB.
  split; first by rewrite !embB (embM l l).
  by rewrite !embB (embM l x) (embM l (l * l - x - Q.1)) !embB (embM l l).
Qed.


(** One step in F_p12, from a state at the image of T: its first relation is the slope relation's image, and the
    next state is at the image of the next point. *)
Lemma step12 v lines commit cm cp (s : lstate R12) i kd T :
  lx _ s = emb T.1 -> ly _ s = emb T.2 ->
  let st := Relations.step R12 v lines commit cm cp (s, nil) (i, kd) in
  let lam := psi2 (List.nth i (vlam v) (0, 0)%Z) in
  (exists ext, st.2 = emb (slope v kd T lam) :: ext) /\ lx _ st.1 = emb (next v kd T lam).1 /\
  ly _ st.1 = emb (next v kd T lam).2.
Proof.
  case: T => x y Hx Hy.
  rewrite /Relations.step. cbv zeta.
  case: kd; cbn beta iota; case: (List.nth i commit false);
  cbn beta iota zeta delta [lx ly fst snd List.app];
  rewrite Hx Hy !phi12 ?qpt12x ?qpt12y;
  set lam := psi2 (List.nth i (vlam v) (0, 0)%Z).
  all: try (have [A1 [A2 A3]] := dbl12 x y lam (h := rk R12 Cert.Zp.half3) (h2 := rk R12 2%Z) E_half3 (E_nat 2);
            split; [eexists; apply: (f_equal2 cons); [exact: A1 | reflexivity] | split; [exact: A2 | exact: A3]]).
  all: match goal with |- context [Steps.qpt ?b ?k] =>
         have [A1 [A2 A3]] := add12 x y lam (Steps.qpt b k);
         split; [eexists; apply: (f_equal2 cons); [exact: A1 | reflexivity] | split; [exact: A2 | exact: A3]] end.
Qed.

Lemma step_ok_next v kd T lam : slope v kd T lam = 0 -> Steps.step_ok (Bv v) T (kd, lam, next v kd T lam).
Proof. by case: kd. Qed.

Lemma run12 v lines commit cm cp l (s : lstate R12) rels T :
  lx _ s = emb T.1 -> ly _ s = emb T.2 ->
  Forall (fun x => x = 0) (fold_left (Relations.step R12 v lines commit cm cp) l (s, rels)).2 ->
  Steps.steps_ok (Bv v) T (f2run v l T) /\
  lx _ (fold_left (Relations.step R12 v lines commit cm cp) l (s, rels)).1 = emb (Steps.last_pt T (f2run v l T)).1 /\
  ly _ (fold_left (Relations.step R12 v lines commit cm cp) l (s, rels)).1 = emb (Steps.last_pt T (f2run v l T)).2.
Proof.
  elim: l s rels T => [|[i kd] l IH] s rels T Hx Hy; first by move=> _; split.
  rewrite !fold_left_cons step_split. have [[ext Est] [Hx' Hy']] := step12 v lines commit cm cp i kd Hx Hy.
  move: (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)) Est Hx' Hy' => [s1 new].
  cbn [fst snd] => -> Hx' Hy' HF. cbn [f2run].
  have [Hok [Hlx Hly]] := IH s1 _ _ Hx' Hy' HF.
  split; last by split.
  split=> //. rewrite fold_split in HF. move/Forall_app: HF => [/Forall_app [_ H1] _]. have H0 := Forall_inv H1.
  have Hs : slope v kd T (psi2 (List.nth i (vlam v) (0, 0)%Z)) = 0.
  { apply: emb_inj. by rewrite H0 rmorph0. }
  exact: step_ok_next Hs.
Qed.

Lemma kinds_f2run v l T : Steps.kinds (f2run v l T) = map snd l.
Proof. elim: l T => [|[i kd] l IH] T //. cbn [f2run]. by rewrite Steps.kinds_cons IH. Qed.

Lemma steps_list : map snd (combine (List.seq 0 (length STEPS)) STEPS) = STEPS.
Proof. by vm_compute. Qed.

(** ** The links *)

(** The run of B over [STEPS] that the relations describe. *)
Definition sB (v : values) : seq Steps.step := f2run v (combine (List.seq 0 (length STEPS)) STEPS) (Bv v).

Lemma end_x (B : Relations.g2pt) : psi2 (f2mul (f2conj B.1) FROB3_2) = (Frobenius.psi (Frobenius.psi (Frobenius.psi
  (psi2 B.1, psi2 B.2)))).1.
Proof. rewrite Frobenius.psi3 psi2_mul Frobenius.psi2_conj. reflexivity. Qed.

Lemma end_y (B : Relations.g2pt) : psi2 (f2mul (f2conj B.2) (f2neg FROB3_3)) = - (Frobenius.psi (Frobenius.psi
  (Frobenius.psi (psi2 B.1, psi2 B.2)))).2.
Proof. rewrite Frobenius.psi3 psi2_mul Frobenius.psi2_conj Frobenius.psi2_neg mulrN. reflexivity. Qed.

Theorem link_points v lines commit : Forall (fun x => x = 0) (Relations.relations R12 v lines commit) ->
  [/\ Steps.kinds (sB v) = STEPS, Steps.steps_ok (Bv v) (Bv v) (sB v) &
      Some (Steps.last_pt (Bv v) (sB v)) = neg (psio (psio (psio (Some (Bv v)))))].
Proof.
  rewrite /Relations.relations /sB. cbv zeta.
  set cm := rsub R12 _ _. set cp := radd R12 _ _. set s0 := Build_lstate R12 _ _ _ _. set l := combine _ _.
  have H0x : lx _ s0 = emb (Bv v).1.
  { rewrite /s0. cbn beta iota delta [lx]. by rewrite phi12. }
  have H0y : ly _ s0 = emb (Bv v).2.
  { rewrite /s0. cbn beta iota delta [ly]. by rewrite phi12. }
  have R := @run12 v lines commit cm cp l s0 nil (Bv v) H0x H0y.
  move: R. case: (fold_left (Relations.step R12 v lines commit cm cp) l (s0, nil)) => s rels.
  cbn beta iota delta [fst snd]. move=> R H.
  move/Forall_app: H => [Hr He]. have [Hok [Hlx Hly]] := R Hr.
  split.
  - rewrite kinds_f2run /l. exact: steps_list.
  - (* [assumption], not [exact:]: ssreflect's unification unfolds the run (it hangs) *)
    assumption.
  - have E1 := Forall_inv He. have E2 := Forall_inv (Forall_inv_tail He).
    move: E1 E2. cbn beta iota delta [R12 ring_at Relations.carrier Relations.rsub].
    rewrite Hlx Hly !phi12 end_x end_y.
    move=> /eqP; rewrite subr_eq0 => /eqP /emb_inj Ex.
    move=> /eqP; rewrite subr_eq0 => /eqP /emb_inj Ey.
    (* no [by []]: [done] would compute psi's [^+ pn] *)
    have -> : psio (psio (psio (Some (Bv v)))) = Some (Frobenius.psi (Frobenius.psi (Frobenius.psi (Bv v)))).
    { reflexivity. }
    rewrite /neg [Steps.last_pt _ _]surjective_pairing Ex Ey. reflexivity.
Qed.

(** So B is in G2, and every step of the run is the group law. *)
Corollary link_g2 v lines commit : Forall (fun x => x = 0) (Relations.relations R12 v lines commit) ->
  on_curve b2 (Bv v) -> mulp (Pos.to_nat Math.GroupData.L0) (Some (Bv v)) = None.
Proof. move=> /link_points [Hk Hs He] HB. exact: Steps.steps_g2 HB Hk Hs He. Qed.

Corollary link_good v lines commit : Forall (fun x => x = 0) (Relations.relations R12 v lines commit) ->
  on_curve b2 (Bv v) -> Steps.steps_good (Bv v) (Bv v) (sB v).
Proof. move=> /link_points [Hk Hs _] HB. have [G _] := Steps.steps_run HB Hk Hs. assumption. Qed.

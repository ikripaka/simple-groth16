(** * The relations in F_p12: the Miller value (B8, links to [Relations])

    New.  [Link.v] read the run's points from the relations in F_p12 ([R12]); here its value D.  If every
    relation is 0:

    - [step12D], [run12D]: a committed value equals the D it replaces, so D follows [Core.run] with each step's
      factor V (the window factors' product, [vfac]) times B's line at P ([MillerSpec.sline], [Link.line12]) and
      delta's at C ([Keys.Lines.cline], [cline12]);
    - [link_miller]: the last relation is conj(X) = X for X = D pi(cp) (a_tau + w) ([Core.core_miller]'s
      hypothesis), with D = [Core.drun] and cp = a_c + w.  It needs the last step to commit ([step_commit]; the
      schedule's does: [COMMIT_last]): then conj(f) of the last committed f is conj(D).  The factors [vs] are
      nonzero ([vs_ok]: each is a - w for a in F_p6, [Torus.aw_neq0]).

    An even polynomial at w is in F_p6 ([a6], [reven12]: w^2 = v), the variable's image t = pi(w) ([frob_w12]),
    and [frob_even] a = a(t) = pi(a(w)) ([frob_even12]). *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly polydiv qpoly.
From mathcomp Require Import qfpoly zmodp finalg ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Algebra.Param Algebra.Torus Algebra.Link.
From BLS12381 Require Math.Frobenius Algebra.Steps Algebra.MillerSpec Algebra.Core Keys.Lines Pairing.Relations.
From Common Require Import Math.Affine Math.GroupLaw.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rfull, rconj_full, rconj_sub, lstate, lx, ly,
  lD, lfl, Build_lstate, values, vP, vB, vC, vac, vlam, vf, vwin, vtau).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C2 := (qpolyC h2).
Local Notation C6 := (qpolyC h6).
Local Notation C12 := (qpolyC h12).
Local Notation Fr := (pFrobenius_aut Math.Frobenius.pchar_F12).
Local Notation FrM := (pFrobenius_aut Math.Frobenius.pchar_F12 : {rmorphism F12 -> F12}).

(** ** Polynomials with E's coefficients, at a point *)

Lemma Fr_eval (q : {poly F}) (y : F12) : Fr (map_poly E q).[y] = (map_poly E q).[Fr y].
Proof.
  rewrite -(horner_map FrM) -map_poly_comp. congr (_.[_]). apply: eq_map_poly => c /=. exact: Frobenius.Fr_E.
Qed.

Lemma iter_Fr_eval n (q : {poly F}) (y : F12) : iter n Fr (map_poly E q).[y] = (map_poly E q).[iter n Fr y].
Proof. elim: n => [|n IH] //=. by rewrite IH Fr_eval. Qed.

Lemma conj_eval (q : {poly F}) (y : F12) : conj (map_poly E q).[y] = (map_poly E q).[conj y].
Proof. exact: iter_Fr_eval. Qed.

(** An even polynomial at w: in F_p6, as w^2 = v. *)
Definition a6 (a : list Z) : F6 := (map_poly (fun c => C6 (C2 c)) (pphi a)).[v6].

Lemma reven12 a : reven R12 a = C12 (a6 a).
Proof.
  have -> : reven R12 a = (map_poly E (pphi a)).[w12 ^+ 2] by [].
  by rewrite /a6 -horner_map -map_poly_comp w12_sq.
Qed.

Lemma rfull12 a : rfull R12 a = (map_poly E (pphi a)).[w12]. Proof. by []. Qed.

Lemma rconj_full12 a : rconj_full R12 a = conj (rfull R12 a).
Proof. by rewrite rfull12 conj_eval conj_w. Qed.

(** ** t = pi(w), and pi(a(w)) = a(t) *)

Lemma xpow12 n : Relations.xpow R12 n = w12 ^+ n.
Proof.
  case: n => [|n]; first by rewrite /= phi1 rmorph1.
  elim: n => [|n IH]; first by rewrite expr1.
  by rewrite xpowSS IH [in RHS]exprSr.
Qed.

Lemma fold_ext (A B : Type) (f g : A -> B -> A) (l : list B) (a : A) :
  (forall a b, f a b = g a b) -> fold_left f l a = fold_left g l a.
Proof. move=> H. elim: l a => [|b l IH] a //=. by rewrite H IH. Qed.

Lemma frob_w12 : Relations.frob_w R12 = Fr w12.
Proof.
  have -> : Fr w12 = Frobenius.tw 1 by exact: Frobenius.frob_w1.
  rewrite /Frobenius.tw. change (Frobenius.FROB_WN 1) with FROB_W.
  rewrite /Relations.frob_w. case: FROB_W => [|[n0 g0] rest]; first by rewrite /= Math.Fields.phi0 rmorph0.
  rewrite fold_left_cons. have -> : rmul R12 (rk R12 g0) (Relations.xpow R12 n0) = 0 + E (phi g0) * w12 ^+ n0.
  { by rewrite add0r xpow12. }
  apply: fold_ext => t [n g]. by rewrite /= xpow12.
Qed.

Lemma fold_left_rev (A B : Type) (f : A -> B -> A) (l : list B) z :
  fold_left f (List.rev l) z = List.fold_right (fun x z => f z x) z l.
Proof. elim: l z => [|x l IH] z //=. by rewrite fold_left_app IH. Qed.

Lemma horner_pphi (y : F12) (a : list Z) :
  (map_poly E (pphi a)).[y] = List.fold_right (fun c acc => acc * y + E (phi c)) 0 a.
Proof.
  elim: a => [|c a IH]; first by rewrite /pphi /= rmorph0 horner0.
  have -> : pphi (c :: a) = cons_poly (phi c) (pphi a) by [].
  by rewrite cons_poly_def rmorphD rmorphM /= map_polyX map_polyC hornerD hornerMX hornerC IH.
Qed.

(** Horner's rule from the top coefficient down, as [Relations.frob_even] writes it. *)
Lemma horner_top (e : Z -> F12) (y : F12) (a : list Z) : e 0%Z = 0 ->
  fold_left (fun acc c => acc * y + e c) (List.tl (List.rev a)) (e (List.last a 0%Z)) =
  List.fold_right (fun c acc => acc * y + e c) 0 a.
Proof.
  move=> H0. induction a as [|x l _] using List.rev_ind; first by rewrite /= H0.
  rewrite List.rev_unit List.last_last /= fold_left_rev List.fold_right_app /= mul0r add0r.
  by [].
Qed.

Lemma frob_even12 a : Relations.frob_even R12 a = Fr (reven R12 a).
Proof.
  have -> : Fr (reven R12 a) = (map_poly E (pphi a)).[Fr w12 * Fr w12].
  { by rewrite -rmorphM -expr2 -Fr_eval. }
  rewrite horner_pphi -frob_w12 -(@horner_top (fun c => E (phi c))); first by cbv beta; rewrite Math.Fields.phi0 rmorph0.
  by [].
Qed.

(** ** D along the run *)

Definition Pv (v : values) : F * F := (phi (vP v).1, phi (vP v).2).
Definition Cv (v : values) : F * F := (phi (vC v).1, phi (vC v).2).

Definition vfac (v : values) (i : nat) : F12 :=
  fold_left (fun D a => D * (reven R12 a - rX R12)) (List.nth i (vwin v) [::]) 1.

Lemma wfold12 (ws : list (list Z)) (D0 : F12) :
  fold_left (fun D a => D * (reven R12 a - rX R12)) ws D0 =
  D0 * fold_left (fun D a => D * (reven R12 a - rX R12)) ws 1.
Proof.
  elim: ws D0 => [|a ws IH] D0; first by rewrite mulr1.
  by rewrite !fold_left_cons IH [in RHS]IH mul1r mulrA.
Qed.

Lemma line_sum (Pt : Z * Z) (c3 c4 eb ob : F12) : Relations.line R12 Pt c3 c4 = (eb, ob) ->
  eb + ob = c4 + E (phi Pt.1) * w12 ^+ 2 * c3 + E (phi Pt.2) * w12 ^+ 3.
Proof.
  case: Pt => p1 p2.
  cbn beta iota delta [Relations.line Relations.X2 Relations.X3 R12 ring_at Relations.carrier Relations.radd
    Relations.rmul Relations.rk Relations.rX fst snd].
  case=> <- <-. ring.
Qed.

(** delta's line at C, from the key's coefficients: [Keys.Lines.cline]. *)
Lemma cline12 (C : Z * Z) (c : fp2 * fp2) (ec oc : F12) :
  Relations.line R12 C (Relations.phi R12 c.1) (Relations.phi R12 c.2) = (ec, oc) ->
  ec + oc = Keys.Lines.cline (phi C.1, phi C.2) c.
Proof. move/line_sum => ->. rewrite /Keys.Lines.cline !phi12. cbn [fst snd]. ring. Qed.

Lemma step12D v lines commit (cp : F12) (s : lstate R12) i kd T :
  lx _ s = emb T.1 -> ly _ s = emb T.2 ->
  Forall (fun x => x = 0) (Relations.step R12 v lines commit cp (s, nil) (i, kd)).2 ->
  lD _ (Relations.step R12 v lines commit cp (s, nil) (i, kd)).1 =
  (match kd with Base.Params.KD => lD _ s ^+ 2 | Base.Params.KA => lD _ s * cp end) *
  (vfac v i * (MillerSpec.sline (Pv v) T (psi2 (List.nth i (vlam v) (0, 0)%Z)) *
               Keys.Lines.cline (Cv v) (List.nth i lines ((0, 0), (0, 0))%Z))).
Proof.
  move=> Hx Hy.
  set lam := List.nth i (vlam v) (0, 0)%Z. set lc := List.nth i lines ((0, 0), (0, 0))%Z.
  have HV D0 : fold_left (fun D a => D * (reven R12 a - rX R12)) (List.nth i (vwin v) [::]) D0 = D0 * vfac v i.
  { exact: wfold12. }
  case: kd; rewrite /Relations.step; cbn beta iota zeta; case: (List.nth i commit false);
  cbn beta iota zeta delta [R12 ring_at Relations.carrier Relations.radd Relations.rsub Relations.rmul Relations.rk];
  case EP: (Relations.line R12 (vP v) _ _) => [eb ob]; case EC: (Relations.line R12 (vC v) _ _) => [ec oc].
  all: have HL : eb + ob = MillerSpec.sline (Pv v) T (psi2 lam)
    by have := line12 (vP v) T (psi2 lam); rewrite -!phi12 -Hx -Hy EP.
  all: have HC := cline12 EC.
  all: cbn beta iota zeta delta [lx ly lD fst snd List.app].
  1, 3: move=> /Forall_cons_iff [_ /Forall_cons_iff [/subr0_eq <- _]].
  all: (try move=> _); by rewrite HV HL HC ?expr2 !mulrA.
Qed.

(** The whole run: D is [Core.run] with each step's factor. *)
Lemma run12D v lines commit cp l (s : lstate R12) rels T :
  lx _ s = emb T.1 -> ly _ s = emb T.2 ->
  Forall (fun x => x = 0) (fold_left (Relations.step R12 v lines commit cp) l (s, rels)).2 ->
  lD _ (fold_left (Relations.step R12 v lines commit cp) l (s, rels)).1 =
  Core.run cp (lD _ s) (map snd l)
    (Core.mul2 (map (fun ik => vfac v ik.1) l)
       (Core.mul2 (Core.slines (Pv v) T (f2run v l T))
          (map (fun ik => Keys.Lines.cline (Cv v) (List.nth ik.1 lines ((0, 0), (0, 0))%Z)) l))).
Proof.
  elim: l s rels T => [|[i kd] l IH] s rels T Hx Hy; first by [].
  rewrite !fold_left_cons step_split => HF.
  have [_ [Hx' Hy']] := step12 v lines commit cp i kd Hx Hy.
  have HF1 : Forall (fun x => x = 0) (Relations.step R12 v lines commit cp (s, nil) (i, kd)).2.
  { move: HF. rewrite fold_split. by move/Forall_app => [/Forall_app [_ H1] _]. }
  have HD := step12D Hx Hy HF1.
  move: (Relations.step R12 v lines commit cp (s, nil) (i, kd)) HD Hx' Hy' HF => [s1 new].
  cbn [fst snd] => HD Hx' Hy' HF.
  rewrite (IH s1 _ _ Hx' Hy' HF) HD. cbn [f2run Core.slines Core.mul2 map snd fst].
  by clear; case: kd.
Qed.

(** A committed step's state: its D is its f. *)
Lemma step_commit (R : Relations.ring_ops) v lines commit cp (s : lstate R) rels i kd :
  List.nth i commit false = true ->
  rfull R (lfl _ (Relations.step R v lines commit cp (s, rels) (i, kd)).1) =
  lD _ (Relations.step R v lines commit cp (s, rels) (i, kd)).1.
Proof.
  move=> Hc. case: kd; rewrite /Relations.step; cbn beta iota zeta; rewrite Hc;
  case: (Relations.line R (vP v) _ _) => ? ?; case: (Relations.line R (vC v) _ _) => ? ?; by [].
Qed.

Lemma COMMIT_last : List.nth 67 Relations.COMMIT false = true. Proof. by vm_compute. Qed.

Lemma last12 v (N D : F12) : Relations.last_relation R12 v N D =
  N * (Fr (C12 (a6 (vac v))) - Fr w12) * (C12 (a6 (vtau v)) - w12) -
  D * (Fr (C12 (a6 (vac v))) + Fr w12) * (C12 (a6 (vtau v)) + w12).
Proof.
  rewrite /Relations.last_relation frob_even12 frob_w12 !reven12. by [].
Qed.

Lemma conj_Fr (a : F12) : conj (Fr a) = Fr (conj a).
Proof. by rewrite /conj -iterSr iterS. Qed.

Lemma lnth_nth (A : Type) (l : list A) (d : A) i : List.nth i l d = nth d l i.
Proof. by elim: l i => [|x l IH] [|i] //=. Qed.

Lemma steps_fst : map fst (combine (List.seq 0 (length STEPS)) STEPS) = iota 0 (size STEPS).
Proof. by vm_compute. Qed.

(** The public input's factors, one per step. *)
Definition vs (v : values) : list F12 := map (vfac v) (iota 0 (size STEPS)).

Lemma vfac_neq0 v i : vfac v i != 0.
Proof.
  rewrite /vfac. move: (List.nth i (vwin v) [::]) (oner_neq0 F12). move: 1 => D0 ws.
  elim: ws D0 => [|a ws IH] D0 HD0 //. rewrite fold_left_cons. apply: IH. rewrite mulf_neq0 // reven12.
  by case/andP: (aw_neq0 (a6 a)).
Qed.

Lemma vs_ok v : size (vs v) = size STEPS /\ all (fun x => x != 0) (vs v).
Proof. split; first by rewrite size_map size_iota. apply/allP => x /mapP [i _ ->]. exact: vfac_neq0. Qed.

(** The last relation: conj(X) = X. *)
Theorem link_miller v lines commit Dl sD :
  Forall (fun x => x = 0) (Relations.relations R12 v lines commit) ->
  List.nth 67 commit false = true -> size lines = size STEPS ->
  Core.slines (Cv v) Dl sD = map (Keys.Lines.cline (Cv v)) lines ->
  let cp := C12 (a6 (vac v)) + w12 in
  let X := Core.drun cp (Pv v) (Cv v) (Bv v) Dl (sB v) sD (vs v) * Fr cp * (C12 (a6 (vtau v)) + w12) in
  conj X = X.
Proof.
  move=> H Hc Hsz HD cp0 X.
  move: H. rewrite /Relations.relations /X /Core.drun /sB. cbv zeta.
  set cp := radd R12 _ _. set s0 := Build_lstate R12 _ _ _ _. set l := combine _ _.
  have Hcp : cp = cp0 by rewrite /cp /cp0 reven12.
  have H0x : lx _ s0 = emb (Bv v).1.
  { rewrite /s0. cbn beta iota delta [lx]. by rewrite phi12. }
  have H0y : ly _ s0 = emb (Bv v).2.
  { rewrite /s0. cbn beta iota delta [ly]. by rewrite phi12. }
  have Hl : l = List.app (List.removelast l) [:: (67%nat, Base.Params.KD)] by vm_compute.
  have Hlast : rfull R12 (lfl _ (fold_left (Relations.step R12 v lines commit cp) l (s0, nil)).1) =
               lD _ (fold_left (Relations.step R12 v lines commit cp) l (s0, nil)).1.
  { rewrite Hl fold_left_app. cbn [fold_left].
    case: (fold_left _ (List.removelast l) _) => s' r'. exact: step_commit. }
  have R := @run12D v lines commit cp l s0 nil (Bv v) H0x H0y.
  move: R Hlast. case: (fold_left (Relations.step R12 v lines commit cp) l (s0, nil)) => s rels.
  cbn beta iota delta [fst snd]. move=> R Hlast H.
  move/Forall_app: H => [Hr He]. move: (R Hr) => {R} RD.
  have E3 := Forall_inv (Forall_inv_tail (Forall_inv_tail He)).
  move: E3. cbn beta. rewrite last12 rconj_full12 Hlast => /subr0_eq E3.
  have Hvs : map (fun ik => vfac v ik.1) l = vs v by rewrite /vs -steps_fst -map_comp.
  have Hcl : map (fun ik => Keys.Lines.cline (Cv v) (List.nth ik.1 lines ((0, 0), (0, 0))%Z)) l =
             map (Keys.Lines.cline (Cv v)) lines.
  { rewrite -{2}(mkseq_nth ((0, 0), (0, 0))%Z lines) /mkseq Hsz -steps_fst -!map_comp.
    apply: eq_map => ik. by rewrite lnth_nth. }
  have Hrun : Core.run cp0 cp0 STEPS (Core.mul2 (vs v) (Core.mul2 (Core.slines (Pv v) (Bv v) (f2run v l (Bv v)))
                (Core.slines (Cv v) Dl sD))) = lD _ s.
  { rewrite RD -Hcp Hvs Hcl HD steps_list. by []. }
  rewrite Hrun /cp0 !conjM conj_Fr !conjD !conj_C12 conj_w !Fr_add Fr_opp.
  exact: E3.
Qed.

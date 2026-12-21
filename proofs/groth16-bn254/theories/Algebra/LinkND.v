(** * The relations in F_p12: N and D, and the last relation (M6b, links to [Relations])

    From BLS12-381's [Algebra/LinkMiller.v], changed for BN254: the state carries N and D, and D = conj N along
    the run.  At each step D is multiplied by the step's own factor (a doubling squares it, A+ multiplies by cp, A-
    by cm), then by the window factor [T6.wD], the line at P through the run's T ([pline]: yP + oP, the untwisted
    line of [Math/Lines.v]) and delta's line at C ([cline]): their product is [dfac]; N by the conjugates
    ([step_nd] gives a step's N and D in any ring, [nd0_12], [ndw12], [lp12].. read them in F_p12).  A committed
    step resets D = a − w, N = a + w, and its relation N (a − w) = D (a + w) says the ratio of the new D to the
    commit-free run is fixed by conj ([fin_c]).  So along the loop D = [nrun] · u with conj u = u ≠ 0 and N =
    conj D ([step12D], [run12D]), as long as the run's factors are not 0.  The last relation is N conj(Y) = D Y,
    Y = pi(cp) pi^2(cm) pi^3(cp) (a_tau + w) ([yend], [last12]), so X = [nrun] · Y is fixed by conj
    ([link_nd]).

    An even polynomial at w is in F_p6 ([a6], [reven12]: w^2 = v), the variable's images t_n = pi^n(w)
    ([frob_w12]), and [frob_even] a n = a(t_n) = pi^n(a(w)) ([frob_even12]).  A first draft of this file was
    named [LinkMiller.v], as BLS12-381's. *)

From Stdlib Require Import ZArith Lia PArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype ssralg poly polydiv qpoly.
From mathcomp Require Import qfpoly zmodp finalg ring_tactic.
From BN254 Require Import Arith.Constants Math.Fields Math.Flat Math.Curves Algebra.Param Algebra.Torus Algebra.T6.
From BN254 Require Import Algebra.Link.
From BN254 Require Math.Frobenius Algebra.Steps Pairing.Relations.
From Common Require Import Math.Affine.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rconj_sub, lstate, lx, ly, lN, lD,
  Build_lstate, values, vP, vB, vC, vac, vlam, va, vwin, vtau, kind, KD, KAp, KAm, KF1, KF2, STEPS, fp2).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.
Local Notation C2 := (qpolyC h2).
Local Notation C6 := (qpolyC h6).
Local Notation C12 := (qpolyC h12).
Local Notation Fr := (pFrobenius_aut Frobenius.pchar_F12).
Local Notation FrM := (pFrobenius_aut Frobenius.pchar_F12 : {rmorphism F12 -> F12}).

(** ** Even elements and the Frobenius *)

Lemma iterFr_add n (a b : F12) : iter n Fr (a + b) = iter n Fr a + iter n Fr b.
Proof. elim: n => [|n IH] //=. by rewrite IH Fr_add. Qed.
Lemma iterFr_mul n (a b : F12) : iter n Fr (a * b) = iter n Fr a * iter n Fr b.
Proof. elim: n => [|n IH] //=. by rewrite IH Frobenius.Fr_mul. Qed.
Lemma iterFr_opp n (a : F12) : iter n Fr (- a) = - iter n Fr a.
Proof. elim: n => [|n IH] //=. by rewrite IH Fr_opp. Qed.
Lemma iterFr_E n (c : F) : iter n Fr (E c) = E c.
Proof. elim: n => [|n IH] //=. by rewrite IH Frobenius.Fr_E. Qed.

Lemma Fr_eval (q : {poly F}) (y : F12) : Fr (map_poly E q).[y] = (map_poly E q).[Fr y].
Proof.
  rewrite -(horner_map FrM) -map_poly_comp. congr (_.[_]). apply: eq_map_poly => c /=. exact: Frobenius.Fr_E.
Qed.

Lemma iter_Fr_eval n (q : {poly F}) (y : F12) : iter n Fr (map_poly E q).[y] = (map_poly E q).[iter n Fr y].
Proof. elim: n => [|n IH] //=. by rewrite IH Fr_eval. Qed.

Lemma conj_Fr n (a : F12) : conj (iter n Fr a) = iter n Fr (conj a).
Proof. by rewrite /conj -!iterD addnC. Qed.

(** An even polynomial at w: in F_p6, as w^2 = v. *)
Definition a6 (a : list Z) : F6 := (map_poly (fun c => C6 (C2 c)) (pphi a)).[v6].

Lemma reven12 a : reven R12 a = C12 (a6 a).
Proof.
  have -> : reven R12 a = (map_poly E (pphi a)).[w12 ^+ 2] by [].
  by rewrite /a6 -horner_map -map_poly_comp w12_sq.
Qed.

Lemma xpow12 n : Relations.xpow R12 n = w12 ^+ n.
Proof.
  case: n => [|n]; first by rewrite /= phi1 rmorph1.
  elim: n => [|n IH]; first by rewrite expr1.
  by rewrite xpowSS IH [in RHS]exprSr.
Qed.

Lemma fold_ext (A B : Type) (f g : A -> B -> A) (l : list B) (a : A) :
  (forall a b, f a b = g a b) -> fold_left f l a = fold_left g l a.
Proof. move=> H. elim: l a => [|b l IH] a //=. by rewrite H IH. Qed.

Lemma frob_w_tw n : Relations.frob_w R12 n = Frobenius.tw n.
Proof.
  rewrite /Relations.frob_w /Frobenius.tw.
  have -> : rk R12 0%Z = 0 by rewrite /= phi0 rmorph0.
  apply: fold_ext => t [k g]. by rewrite /= xpow12.
Qed.

Lemma frob_w12 n : (0 < n < 4)%N -> Relations.frob_w R12 n = iter n Fr w12.
Proof.
  rewrite frob_w_tw. case: n => [|[|[|[|n]]]] // _.
  - by rewrite Frobenius.frob_w1.
  - by rewrite Frobenius.frob_w2.
  - by rewrite Frobenius.frob_w3.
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

Lemma frob_even12 a n : (0 < n < 4)%N -> Relations.frob_even R12 a n = iter n Fr (reven R12 a).
Proof.
  move=> Hn.
  have -> : iter n Fr (reven R12 a) = (map_poly E (pphi a)).[iter n Fr w12 * iter n Fr w12].
  { by rewrite -iterFr_mul -expr2 -iter_Fr_eval. }
  rewrite horner_pphi -(frob_w12 Hn) -(@horner_top (fun c => E (phi c))); first by cbv beta; rewrite phi0 rmorph0.
  by [].
Qed.


(** ** One step of N and D *)
Lemma r12mul (a b : F12) : rmul R12 a b = a * b. Proof. by []. Qed.
Lemma r12add (a b : F12) : radd R12 a b = a + b. Proof. by []. Qed.
Lemma r12sub (a b : F12) : rsub R12 a b = a - b. Proof. by []. Qed.
Lemma r12conj (a b : F12) : rconj_sub R12 a b = a - b. Proof. by []. Qed.

(** A step's N and D in any ring, in named pieces (for an abstract ring the step's body converts cheaply). *)
Section Shape.
Variable R : ring_ops.

Definition nd0 (cm cp N D : R) (kd : kind) : R * R :=
  match kd with
  | KD => (rmul R N N, rmul R D D)
  | KAp => (rmul R N cm, rmul R D cp)
  | KAm => (rmul R N cp, rmul R D cm)
  | _ => (N, D)
  end.

Definition ndw (ws : list (fp2 * fp2)) (nd : R * R) : R * R :=
  let ND := fold_left (fun nd b => (rmul R (fst nd) (radd R (Relations.sigma R b) (Relations.phi R (snd b))),
                                    rmul R (snd nd) (rsub R (Relations.sigma R b) (Relations.phi R (snd b))))) ws nd in
  if Nat.odd (length ws) then (rmul R (fst ND) (rX R), rmul R (snd ND) (rX R)) else ND.

Definition oPl (v : values) (lam x y : R) : R :=
  Relations.odd_line R (vP v) (rsub R (rk R 0%Z) lam) (rsub R (rmul R lam x) y).

Definition oCl (v : values) (c : fp2 * fp2) : R :=
  Relations.odd_line R (vC v) (Relations.phi R (fst c)) (Relations.phi R (snd c)).

Lemma step_nd v lines commit cm cp (s : lstate R) i kd :
  let st := Relations.step R v lines commit cm cp (s, nil) (i, kd) in
  let lam := Relations.phi R (List.nth i (vlam v) (0, 0)%Z) in
  let oP := oPl v lam (lx _ s) (ly _ s) in
  let oC := oCl v (List.nth i lines ((0, 0), (0, 0))%Z) in
  let ND := ndw (List.nth i (vwin v) nil) (nd0 cm cp (lN _ s) (lD _ s) kd) in
  let N := rmul R (fst ND) (rmul R (rsub R (rk R (snd (vP v))) oP) (rsub R (rk R (snd (vC v))) oC)) in
  let D := rmul R (snd ND) (rmul R (radd R (rk R (snd (vP v))) oP) (radd R (rk R (snd (vC v))) oC)) in
  let a := reven R (List.nth i (va v) nil) in
  if List.nth i commit false then
    [/\ lN _ st.1 = radd R a (rX R), lD _ st.1 = rsub R a (rX R) &
        exists sl, st.2 = [:: sl; rconj_sub R (rmul R N (rsub R a (rX R))) (rmul R D (radd R a (rX R)))]]
  else lN _ st.1 = N /\ lD _ st.1 = D.
Proof.
  rewrite /Relations.step. cbv zeta.
  case: kd; case: (List.nth i commit false);
  (try by split; [reflexivity | reflexivity | eexists; reflexivity]); by split.
Qed.
End Shape.

(** The pieces in F_p12. *)
Definition dk (cp cm d : F12) (kd : kind) : F12 :=
  match kd with KD => d ^+ 2 | KAp => d * cp | KAm => d * cm | _ => d end.
Definition uk (u : F12) (kd : kind) : F12 := match kd with KD => u ^+ 2 | _ => u end.

Lemma uk_conj u kd : conj u = u -> conj (uk u kd) = uk u kd.
Proof. move=> Hu. case: kd => //=. by rewrite conjX Hu. Qed.

Lemma uk_neq0 u kd : u != 0 -> uk u kd != 0.
Proof. move=> Hu. case: kd => //=. exact: expf_neq0. Qed.

Lemma sqM (R : comNzRingType) (a b : R) : a * b * (a * b) = a ^+ 2 * b ^+ 2.
Proof. ring. Qed.

Lemma nd0_12 cm cp (d u : F12) kd : conj cp = cm -> conj u = u ->
  @nd0 R12 cm cp (conj (d * u)) (d * u) kd = (conj (dk cp cm d kd * uk u kd), dk cp cm d kd * uk u kd).
Proof.
  move=> Hc Hu. have Hc' : conj cm = cp by rewrite -Hc conj_conj.
  case: kd; rewrite /nd0 /dk /uk ?r12mul !conjM ?conjX ?Hc ?Hc' Hu.
  - congr (_, _); exact: sqM.
  - congr (_, _); exact: mulrAC.
  - congr (_, _); exact: mulrAC.
  - reflexivity.
  - reflexivity.
Qed.

Lemma ndw12 ws (A B : F12) : @ndw R12 ws (A, B) = (A * wN ws, B * wD ws).
Proof.
  rewrite /ndw wfold12 /wN /wD /wodd. case: (Nat.odd (length ws)); cbn [fst snd]; rewrite ?r12mul.
  - by rewrite !mulrA.
  - by rewrite !mulr1.
Qed.

(** The line at P through T with slope lam (the untwisted line, [Math/Lines.v]'s [line_untwist]). *)
Definition pline (P : F * F) (T : F2 * F2) (lam : F2) : F12 :=
  E P.2 + (E P.1 * w12 * emb (- lam) + w12 ^+ 3 * emb (lam * T.1 - T.2)).

(** delta's line at C, from the program's constants (c3, c4). *)
Definition cline (C : F * F) (c : fp2 * fp2) : F12 :=
  E C.2 + (E C.1 * w12 * emb (psi2 c.1) + w12 ^+ 3 * emb (psi2 c.2)).

Lemma embN (a : F2) : emb (- a) = - emb a. Proof. exact: rmorphN. Qed.

Lemma oddP12 (Pt : Z * Z) (l x y : F2) :
  Relations.odd_line R12 Pt (rsub R12 (rk R12 0%Z) (emb l)) (rsub R12 (rmul R12 (emb l) (emb x)) (emb y)) =
  E (phi Pt.1) * w12 * emb (- l) + w12 ^+ 3 * emb (l * x - y).
Proof.
  rewrite /Relations.odd_line /Relations.X3 /= phi0 rmorph0 sub0r embN embB embM.
  move: (E _) (emb l) (emb x) (emb y) w12 => a b c e w. ring.
Qed.

Lemma oddC12 (Pt : Z * Z) (c : fp2 * fp2) :
  Relations.odd_line R12 Pt (Relations.phi R12 c.1) (Relations.phi R12 c.2) =
  E (phi Pt.1) * w12 * emb (psi2 c.1) + w12 ^+ 3 * emb (psi2 c.2).
Proof.
  rewrite /Relations.odd_line /Relations.X3 !phi12 /=.
  move: (E _) (emb _) (emb _) w12 => a l x w. ring.
Qed.

Definition Pv (v : values) : F * F := (phi (vP v).1, phi (vP v).2).
Definition Cv (v : values) : F * F := (phi (vC v).1, phi (vC v).2).

Lemma conj_E (a : F) : conj (E a) = E a. Proof. exact: conj_C12. Qed.

Lemma conj_odd (e1 e2 e3 : F12) : conj e1 = e1 -> conj e2 = e2 -> conj e3 = e3 ->
  conj (e1 * w12 * e2 + w12 ^+ 3 * e3) = - (e1 * w12 * e2 + w12 ^+ 3 * e3).
Proof.
  move=> H1 H2 H3. rewrite conjD (conjM (e1 * w12) e2) (conjM e1 w12) (conjM (w12 ^+ 3) e3) H1 H2 H3 conj_w conj_w3.
  clear H1 H2 H3. move: e1 e2 e3 w12 => a b c w. ring.
Qed.

Lemma conj_line (y o : F12) : conj y = y -> conj o = - o -> conj (y + o) = y - o.
Proof. move=> Hy Ho. by rewrite conjD Hy Ho. Qed.

Lemma conj_pline P T lam : conj (pline P T lam) = E P.2 - (E P.1 * w12 * emb (- lam) + w12 ^+ 3 * emb (lam * T.1 - T.2)).
Proof.
  have H := conj_odd (conj_E P.1) (conj_emb (- lam)) (conj_emb (lam * T.1 - T.2)).
  exact: (conj_line (conj_E P.2) H).
Qed.

Lemma conj_cline C c : conj (cline C c) = E C.2 - (E C.1 * w12 * emb (psi2 c.1) + w12 ^+ 3 * emb (psi2 c.2)).
Proof.
  have H := conj_odd (conj_E C.1) (conj_emb (psi2 c.1)) (conj_emb (psi2 c.2)).
  exact: (conj_line (conj_E C.2) H).
Qed.

Lemma lp12 v (l x y : F2) : radd R12 (rk R12 (snd (vP v))) (@oPl R12 v (emb l) (emb x) (emb y)) = pline (Pv v) (x, y) l.
Proof. rewrite /oPl oddP12. reflexivity. Qed.

Lemma lm12 v (l x y : F2) :
  rsub R12 (rk R12 (snd (vP v))) (@oPl R12 v (emb l) (emb x) (emb y)) = conj (pline (Pv v) (x, y) l).
Proof. rewrite /oPl oddP12 conj_pline. reflexivity. Qed.

Lemma lc12 v c : radd R12 (rk R12 (snd (vC v))) (@oCl R12 v c) = cline (Cv v) c.
Proof. rewrite /oCl oddC12. reflexivity. Qed.

Lemma lcm12 v c : rsub R12 (rk R12 (snd (vC v))) (@oCl R12 v c) = conj (cline (Cv v) c).
Proof. rewrite /oCl oddC12 conj_cline. reflexivity. Qed.

Lemma conj_wD ws : conj (wD ws) = wN ws.
Proof. by rewrite -conj_wN conj_conj. Qed.

(** A step's factor on D: the windows, B's line at P and delta's at C. *)
Definition dfac (v : values) (lines : list (fp2 * fp2)) (i : nat) (T : F2 * F2) : F12 :=
  wD (List.nth i (vwin v) [::]) *
  (pline (Pv v) T (psi2 (List.nth i (vlam v) (0, 0)%Z)) * cline (Cv v) (List.nth i lines ((0, 0), (0, 0))%Z)).

Definition dstep (cp cm d m : F12) (kd : kind) : F12 := dk cp cm d kd * m.

Lemma nd_alg (R : comNzRingType) (a b c e f : R) : a * b * c * (e * f) = a * (c * (e * f)) * b.
Proof. ring. Qed.

Lemma rearr (R : comNzRingType) (p q c d e : R) : c * e * p = d * e * q -> p * c * e = q * d * e.
Proof. move=> H. have -> : p * c * e = c * e * p by ring. rewrite H. ring. Qed.

(** A commit: the new D = a − w over the run so far is conj-fixed. *)
Lemma fin_c (D3 N3 D' u0 : F12) (a : F6) : D3 = D' * u0 -> N3 = conj (D' * u0) -> conj u0 = u0 -> u0 != 0 ->
  D' != 0 -> N3 * (C12 a - w12) - D3 * (C12 a + w12) = 0 ->
  exists u', [/\ C12 a - w12 = D' * u', C12 a + w12 = conj (D' * u'), conj u' = u' & u' != 0].
Proof.
  move=> -> -> Hu Hu0 HD /subr0_eq. rewrite conjM Hu => E0.
  case/andP: (aw_neq0 a) => Hp Hm. have HcD : conj D' != 0 by rewrite conj_eq0.
  have Hcm : conj (C12 a - w12) = C12 a + w12 by rewrite conjB conj_C12 conj_w opprK.
  exists ((C12 a - w12) / D'). split.
  - by rewrite mulrC (divfK HD).
  - by rewrite mulrC (divfK HD) Hcm.
  - rewrite conj_div Hcm. apply: div_eq => //.
    apply: (mulIf Hu0). exact: (esym (rearr E0)).
  - by rewrite mulf_neq0 // invr_neq0.
Qed.

Lemma step12D v lines commit cm cp (s : lstate R12) i kd T (d u : F12) :
  lx _ s = emb T.1 -> ly _ s = emb T.2 -> lD _ s = d * u -> lN _ s = conj (d * u) -> conj u = u -> u != 0 ->
  conj cp = cm ->
  Forall (fun x => x = 0) (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)).2 ->
  dstep cp cm d (dfac v lines i T) kd != 0 ->
  exists u', [/\ lD _ (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)).1 =
                   dstep cp cm d (dfac v lines i T) kd * u',
                 lN _ (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)).1 =
                   conj (dstep cp cm d (dfac v lines i T) kd * u'), conj u' = u' & u' != 0].
Proof.
  case: T => x y Hx Hy HD HN Hu Hu0 Hc.
  have := @step_nd R12 v lines commit cm cp s i kd.
  move: (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)) => st.
  cbv zeta. rewrite Hx Hy HD HN phi12 (@nd0_12 cm cp d u kd Hc Hu) ndw12 lp12 lm12 lc12 lcm12.
  cbn [fst snd]. rewrite !r12mul.
  set lam := psi2 _. set ws := List.nth i (vwin v) [::]. set lc := List.nth i lines _.
  set pl := pline _ _ _. set cl := cline _ _.
  set K := dk cp cm d kd. set U := uk u kd.
  have HDn : K * U * wD ws * (pl * cl) = dstep cp cm d (dfac v lines i (x, y)) kd * U by rewrite nd_alg.
  have HNn : conj (K * U) * wN ws * (conj pl * conj cl) = conj (dstep cp cm d (dfac v lines i (x, y)) kd * U).
  { by rewrite -HDn (conjM (K * U * wD ws)) (conjM (K * U)) conj_wD (conjM pl). }
  have HU := uk_conj kd Hu. have HU0 := uk_neq0 kd Hu0.
  case: (List.nth i commit false).
  - case=> HN' HD' [sl Hs]. rewrite Hs => /Forall_cons_iff [_ /Forall_cons_iff [Hr _]] Hne.
    move: Hr. rewrite ?r12conj ?r12mul ?r12sub ?r12add reven12 => Hr.
    rewrite HN' HD' reven12.
    exact (fin_c HDn HNn HU HU0 Hne Hr).
  - case=> HN' HD' _ _. exists U. rewrite HN' HD'. split; [exact HDn | exact HNn | exact HU | exact HU0].
Qed.

(** ** The run *)
Fixpoint nrun (cp cm d : F12) (ks : list kind) (ms : list F12) : F12 :=
  match ks, ms with
  | kd :: ks', m :: ms' => nrun cp cm (dstep cp cm d m kd) ks' ms'
  | _, _ => d
  end.

(** The run's factors, along the run of points [Link.f2run]. *)
Fixpoint dfacs (v : values) (lines : list (fp2 * fp2)) (l : list (nat * kind)) (T : F2 * F2) : list F12 :=
  match l with
  | nil => nil
  | (i, kd) :: l' => dfac v lines i T :: dfacs v lines l' (Link.next v kd T (psi2 (List.nth i (vlam v) (0, 0)%Z)))
  end.

Lemma dstep_neq0 cp cm d m kd : cp != 0 -> cm != 0 -> d != 0 -> m != 0 -> dstep cp cm d m kd != 0.
Proof.
  move=> Hp Hm Hd H. rewrite /dstep /dk. case: kd.
  - exact: (mulf_neq0 (expf_neq0 2 Hd) H).
  - exact: (mulf_neq0 (mulf_neq0 Hd Hp) H).
  - exact: (mulf_neq0 (mulf_neq0 Hd Hm) H).
  - exact: (mulf_neq0 Hd H).
  - exact: (mulf_neq0 Hd H).
Qed.

Lemma run12D v lines commit cm cp l (s : lstate R12) rels T (d u : F12) :
  lx _ s = emb T.1 -> ly _ s = emb T.2 -> lD _ s = d * u -> lN _ s = conj (d * u) -> conj u = u -> u != 0 ->
  conj cp = cm -> cp != 0 -> cm != 0 -> d != 0 -> all (fun m => m != 0) (dfacs v lines l T) ->
  Forall (fun x => x = 0) (fold_left (Relations.step R12 v lines commit cm cp) l (s, rels)).2 ->
  exists u', [/\ lD _ (fold_left (Relations.step R12 v lines commit cm cp) l (s, rels)).1 =
                   nrun cp cm d (map snd l) (dfacs v lines l T) * u',
                 lN _ (fold_left (Relations.step R12 v lines commit cm cp) l (s, rels)).1 =
                   conj (nrun cp cm d (map snd l) (dfacs v lines l T) * u'), conj u' = u' & u' != 0].
Proof.
  elim: l s rels T d u => [|[i kd] l IH] s rels T d u Hx Hy HD HN Hu Hu0 Hc Hcp Hcm Hd.
  - move=> _ _. exists u. split; [exact HD | exact HN | exact Hu | exact Hu0].
  - cbn [dfacs map nrun]. move=> /andP [Hm Hall]. rewrite !fold_left_cons step_split => HF.
    have [_ [Hx' Hy']] := step12 v lines commit cm cp i kd Hx Hy.
    have HF1 : Forall (fun x => x = 0) (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)).2.
    { move: HF. rewrite fold_split. by move/Forall_app => [/Forall_app [_ H1] _]. }
    have Hne := @dstep_neq0 cp cm d (dfac v lines i T) kd Hcp Hcm Hd Hm.
    have [u1 [HD1 HN1 Hu1 Hu10]] := step12D Hx Hy HD HN Hu Hu0 Hc HF1 Hne.
    move: (Relations.step R12 v lines commit cm cp (s, nil) (i, kd)) HD1 HN1 Hx' Hy' HF => [s1 new].
    cbn [fst snd] => HD1 HN1 Hx' Hy' HF.
    exact (IH s1 _ _ _ u1 Hx' Hy' HD1 HN1 Hu1 Hu10 Hc Hcp Hcm Hne Hall HF).
Qed.

(** ** The last relation *)
Lemma conj_pm (a : F6) : conj (C12 a + w12) = C12 a - w12 /\ conj (C12 a - w12) = C12 a + w12.
Proof. by rewrite conjD conjB conj_C12 conj_w opprK. Qed.

Lemma Fr_pm n (a : F6) :
  iter n Fr (C12 a + w12) = iter n Fr (C12 a) + iter n Fr w12 /\
  iter n Fr (C12 a - w12) = iter n Fr (C12 a) - iter n Fr w12.
Proof. by rewrite (iterFr_add n (C12 a) w12) (iterFr_add n (C12 a) (- w12)) (iterFr_opp n w12). Qed.

(** Y = pi(cp) pi^2(cm) pi^3(cp) (a_tau + w), cp = a_c + w, cm = a_c - w. *)
Definition yend (v : values) : F12 :=
  iter 1 Fr (C12 (a6 (vac v)) + w12) * iter 2 Fr (C12 (a6 (vac v)) - w12) * iter 3 Fr (C12 (a6 (vac v)) + w12) *
  (C12 (a6 (vtau v)) + w12).

Lemma conj_yend v : conj (yend v) =
  iter 1 Fr (C12 (a6 (vac v)) - w12) * iter 2 Fr (C12 (a6 (vac v)) + w12) * iter 3 Fr (C12 (a6 (vac v)) - w12) *
  (C12 (a6 (vtau v)) - w12).
Proof.
  rewrite /yend (conjM _ (C12 (a6 (vtau v)) + w12)) (conjM _ (iter 3 Fr _)) (conjM (iter 1 Fr _)).
  rewrite (conj_Fr 1) (conj_Fr 2) (conj_Fr 3) !(proj1 (conj_pm _)) (proj2 (conj_pm _)).
  reflexivity.
Qed.


Lemma last12 v (N D : F12) : Relations.last_relation R12 v N D = N * conj (yend v) - D * yend v.
Proof.
  rewrite conj_yend /yend /Relations.last_relation. cbv zeta.
  rewrite (@frob_even12 (vac v) 1 isT) (@frob_even12 (vac v) 2 isT) (@frob_even12 (vac v) 3 isT).
  rewrite (@frob_w12 1 isT) (@frob_w12 2 isT) (@frob_w12 3 isT).
  rewrite !reven12.
  rewrite !(proj1 (Fr_pm _ _)) !(proj2 (Fr_pm _ _)).
  rewrite !mulrA. reflexivity.
Qed.

Lemma fix_alg (Rr Y u : F12) : conj u = u -> u != 0 -> conj (Rr * u) * conj Y - Rr * u * Y = 0 ->
  conj (Rr * Y) = Rr * Y.
Proof.
  move=> Hu Hu0 /subr0_eq. rewrite conjM Hu => H. apply: (mulIf Hu0). rewrite conjM.
  by rewrite mulrAC H mulrAC.
Qed.

Lemma steps_l : map snd (combine (List.seq 0 (length STEPS)) STEPS) = STEPS.
Proof. exact: steps_list. Qed.

(** If every relation is 0 and the run's factors are not: X = [nrun] · Y is fixed by conj. *)
Theorem link_nd v lines commit :
  Forall (fun x => x = 0) (Relations.relations R12 v lines commit) ->
  all (fun m => m != 0) (dfacs v lines (combine (List.seq 0 (length STEPS)) STEPS) (Bv v)) ->
  let cp := C12 (a6 (vac v)) + w12 in let cm := C12 (a6 (vac v)) - w12 in
  let X := nrun cp cm cp STEPS (dfacs v lines (combine (List.seq 0 (length STEPS)) STEPS) (Bv v)) * yend v in
  conj X = X.
Proof.
  move=> H Hall cp0 cm0 X. move: H. rewrite /Relations.relations. cbv zeta.
  set cm := rsub R12 _ _. set cp := radd R12 _ _. set s0 := Build_lstate R12 _ _ _ _. set l := combine _ _.
  have Hcm : cm = cm0 by rewrite /cm /cm0 reven12.
  have Hcp : cp = cp0 by rewrite /cp /cp0 reven12.
  have H0x : lx _ s0 = emb (Bv v).1.
  { rewrite /s0. cbn beta iota delta [lx]. by rewrite phi12. }
  have H0y : ly _ s0 = emb (Bv v).2.
  { rewrite /s0. cbn beta iota delta [ly]. by rewrite phi12. }
  clearbody cm cp. subst cm cp.
  have H0D : lD _ s0 = cp0 * 1. { rewrite mulr1. reflexivity. }
  have H0N : lN _ s0 = conj (cp0 * 1). { rewrite mulr1 (proj1 (conj_pm _)). reflexivity. }
  have Hc : conj cp0 = cm0 by exact: (proj1 (conj_pm _)).
  case/andP: (aw_neq0 (a6 (vac v))) => Hp0 Hm0.
  have R := @run12D v lines commit cm0 cp0 l s0 nil (Bv v) cp0 1 H0x H0y H0D H0N conj1 (oner_neq0 _) Hc Hp0 Hm0 Hp0 Hall.
  move: R. case: (fold_left (Relations.step R12 v lines commit cm0 cp0) l (s0, nil)) => s rels.
  cbn beta iota delta [fst snd]. move=> R H.
  move/Forall_app: H => [Hr He]. have [u' [HD HN Hu Hu0]] := R Hr.
  have E3 := Forall_inv (Forall_inv_tail (Forall_inv_tail He)).
  move: E3. cbv beta. rewrite last12 HD HN /l steps_l => E3.
  exact (fix_alg Hu Hu0 E3).
Qed.

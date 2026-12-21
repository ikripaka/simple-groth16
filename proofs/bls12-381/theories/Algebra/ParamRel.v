(** * Relations between two readings of [Relations]: parametricity with a relation (B8)

    New.  [Param.v]'s [rhom] is a map; a degree only bounds a polynomial, and the bounds on [reven] and [rfull]
    hold for short lists only, so this file takes a relation instead.  [rrel rel Kz Le Lf]: the operations keep
    [rel] when their arguments are related (constants by Kz, [reven]'s lists by Le, [rfull]'s by Lf).  [vrel]:
    two witnesses' values related in the same way.  Then the relations of the two readings are related one by
    one ([relations_rel]), by the definitions' text: the proof follows [Relations.step] term by term ([rs]).
    [Degree.v] uses it twice: polynomials against their degrees, and degrees against degrees on other values. *)

From Stdlib Require Import ZArith List.
From mathcomp Require Import ssreflect ssrfun ssrbool.
From BLS12381 Require Import Base.Params.
From BLS12381 Require Pairing.Relations Algebra.Param.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Relations (ring_ops, carrier, radd, rsub, rmul, rk, rX, reven, rfull, rconj_full, rconj_sub, lstate, lx, ly,
  lD, lfl, Build_lstate, values, vP, vB, vC, vac, vlam, vf, vwin, vtau).
Local Coercion Relations.carrier : Relations.ring_ops >-> Sortclass.

Section Rel.
Variables (R1 R2 : ring_ops) (rel : R1 -> R2 -> Prop).
Variables (Kz : Z -> Z -> Prop) (Le Lf : list Z -> list Z -> Prop).

Record rrel : Prop := RRel {
  r_add a b a' b' : rel a a' -> rel b b' -> rel (radd R1 a b) (radd R2 a' b');
  r_sub a b a' b' : rel a a' -> rel b b' -> rel (rsub R1 a b) (rsub R2 a' b');
  r_mul a b a' b' : rel a a' -> rel b b' -> rel (rmul R1 a b) (rmul R2 a' b');
  r_k c c' : Kz c c' -> rel (rk R1 c) (rk R2 c');
  r_X : rel (rX R1) (rX R2);
  r_even a a' : Le a a' -> rel (reven R1 a) (reven R2 a');
  r_full a a' : Lf a a' -> rel (rfull R1 a) (rfull R2 a');
  r_conj_full a a' : Lf a a' -> rel (rconj_full R1 a) (rconj_full R2 a');
  r_conj_sub a b a' b' : rel a a' -> rel b b' -> rel (rconj_sub R1 a b) (rconj_sub R2 a' b') }.

Hypothesis H : rrel.
Hypothesis Kz_refl : forall c, Kz c c.
Hypothesis Lf_nil : Lf nil nil.

Definition K2 (a a' : Z * Z) : Prop := Kz (fst a) (fst a') /\ Kz (snd a) (snd a').

(** Two witnesses' values, and two lists of lines, related entry by entry. *)
Record vrel (v1 v2 : values) (lines1 lines2 : list (fp2 * fp2)) : Prop := VRel {
  vr_P : K2 (vP v1) (vP v2);
  vr_C : K2 (vC v1) (vC v2);
  vr_B1 : K2 (fst (vB v1)) (fst (vB v2));
  vr_B2 : K2 (snd (vB v1)) (snd (vB v2));
  vr_end1 : K2 (fst (Relations.end_point (vB v1))) (fst (Relations.end_point (vB v2)));
  vr_end2 : K2 (snd (Relations.end_point (vB v1))) (snd (Relations.end_point (vB v2)));
  vr_lam i : K2 (nth i (vlam v1) (0, 0)) (nth i (vlam v2) (0, 0));
  vr_lines1 i : K2 (fst (nth i lines1 ((0, 0), (0, 0)))) (fst (nth i lines2 ((0, 0), (0, 0))));
  vr_lines2 i : K2 (snd (nth i lines1 ((0, 0), (0, 0)))) (snd (nth i lines2 ((0, 0), (0, 0))));
  vr_f i : Lf (nth i (vf v1) nil) (nth i (vf v2) nil);
  vr_win i : Forall2 Le (nth i (vwin v1) nil) (nth i (vwin v2) nil);
  vr_ac : Le (vac v1) (vac v2);
  vr_acz : Forall2 Kz (vac v1) (vac v2);
  vr_tau : Le (vtau v1) (vtau v2) }.

Ltac rs := repeat lazymatch goal with
  | |- rel (Relations.X2 _) (Relations.X2 _) => rewrite /Relations.X2
  | |- rel (Relations.X3 _) (Relations.X3 _) => rewrite /Relations.X3 /Relations.X2
  | |- rel (Relations.U _) (Relations.U _) => rewrite /Relations.U /Relations.X3 /Relations.X2
  | |- rel (radd _ _ _) (radd _ _ _) => apply: (r_add H)
  | |- rel (rsub _ _ _) (rsub _ _ _) => apply: (r_sub H)
  | |- rel (rmul _ _ _) (rmul _ _ _) => apply: (r_mul H)
  | |- rel (rk _ _) (rk _ _) => apply: (r_k H)
  | |- rel (rX _) (rX _) => exact: (r_X H)
  | |- rel (reven _ _) (reven _ _) => apply: (r_even H)
  | |- rel (rfull _ _) (rfull _ _) => apply: (r_full H)
  | |- rel (rconj_full _ _) (rconj_full _ _) => apply: (r_conj_full H)
  | |- rel (rconj_sub _ _ _) (rconj_sub _ _ _) => apply: (r_conj_sub H)
  | |- Kz ?c ?c => exact: Kz_refl
  | |- _ => assumption
  end.

Lemma r_phi a a' : K2 a a' -> rel (Relations.phi R1 a) (Relations.phi R2 a').
Proof. move=> [Ha1 Ha2]. rewrite /Relations.phi. rs. Qed.

Lemma r_xpow n : rel (Relations.xpow R1 n) (Relations.xpow R2 n).
Proof.
  elim: n => [|n IH]; first by rewrite /=; rs.
  case: n IH => [|n] IH; first by rewrite /=; rs.
  rewrite !Param.xpowSS. rs.
Qed.

Lemma r_frob_w : rel (Relations.frob_w R1) (Relations.frob_w R2).
Proof.
  rewrite /Relations.frob_w. case: FROB_W => [|[n0 g0] rest]; first by rs.
  have : rel (rmul R1 (rk R1 g0) (Relations.xpow R1 n0)) (rmul R2 (rk R2 g0) (Relations.xpow R2 n0)).
  { apply: (r_mul H); [apply: (r_k H); exact: Kz_refl | exact: r_xpow]. }
  elim: rest (rmul R1 _ _) (rmul R2 _ _) => [|[n g] rest IH] t1 t2 Ht //=.
  apply: IH. apply: (r_add H) => //. apply: (r_mul H); [apply: (r_k H); exact: Kz_refl | exact: r_xpow].
Qed.

Lemma F2_rev (l1 l2 : list Z) : Forall2 Kz l1 l2 -> Forall2 Kz (List.rev l1) (List.rev l2).
Proof. elim=> //= a b l1' l2' Hab _ IH. apply: Forall2_app => //. by constructor. Qed.

Lemma F2_tl (l1 l2 : list Z) : Forall2 Kz l1 l2 -> Forall2 Kz (List.tl l1) (List.tl l2).
Proof. by case. Qed.

Lemma F2_last (l1 l2 : list Z) : Forall2 Kz l1 l2 -> Kz (List.last l1 0%Z) (List.last l2 0%Z).
Proof.
  elim=> // a b l1' l2' Hab F IH /=. case: l1' l2' F IH => [|a1 l1'] [|b1 l2'] F IH //; by inversion F.
Qed.

Lemma r_horner (cs1 cs2 : list Z) t1 t2 acc1 acc2 : Forall2 Kz cs1 cs2 -> rel t1 t2 -> rel acc1 acc2 ->
  rel (fold_left (fun acc c => radd R1 (rmul R1 acc t1) (rk R1 c)) cs1 acc1)
      (fold_left (fun acc c => radd R2 (rmul R2 acc t2) (rk R2 c)) cs2 acc2).
Proof.
  move=> F Ht. elim: F acc1 acc2 => //= c1 c2 cs1' cs2' Hc _ IH acc1 acc2 Hacc.
  apply: IH. by apply: (r_add H); [apply: (r_mul H) | apply: (r_k H)].
Qed.

Lemma r_frob_even a1 a2 : Forall2 Kz a1 a2 -> rel (Relations.frob_even R1 a1) (Relations.frob_even R2 a2).
Proof.
  move=> F. rewrite /Relations.frob_even; cbv zeta. apply: r_horner.
  - exact: F2_tl (F2_rev F).
  - apply: (r_mul H); exact: r_frob_w.
  - apply: (r_k H). exact: F2_last.
Qed.

Lemma r_wfold ws1 ws2 D1 D2 : Forall2 Le ws1 ws2 -> rel D1 D2 ->
  rel (fold_left (fun D a => rmul R1 D (rsub R1 (reven R1 a) (rX R1))) ws1 D1)
      (fold_left (fun D a => rmul R2 D (rsub R2 (reven R2 a) (rX R2))) ws2 D2).
Proof.
  move=> F. elim: F D1 D2 => //= a1 a2 ws1' ws2' Ha _ IH D1 D2 HD.
  apply: IH. apply: (r_mul H) => //. apply: (r_sub H); [exact: (r_even H) | exact: (r_X H)].
Qed.

Definition srel (s1 : lstate R1) (s2 : lstate R2) : Prop :=
  rel (lx _ s1) (lx _ s2) /\ rel (ly _ s1) (ly _ s2) /\ rel (lD _ s1) (lD _ s2) /\ Lf (lfl _ s1) (lfl _ s2).

Section Step.
Variables (v1 v2 : values) (lines1 lines2 : list (fp2 * fp2)) (commit : list bool) (cp1 : R1) (cp2 : R2).
Hypothesis V : vrel v1 v2 lines1 lines2.
Hypothesis Hcp : rel cp1 cp2.

Lemma step_rel (acc1 : lstate R1 * list R1) (acc2 : lstate R2 * list R2) ik :
  srel acc1.1 acc2.1 -> Forall2 rel acc1.2 acc2.2 ->
  srel (Relations.step R1 v1 lines1 commit cp1 acc1 ik).1 (Relations.step R2 v2 lines2 commit cp2 acc2 ik).1 /\
  Forall2 rel (Relations.step R1 v1 lines1 commit cp1 acc1 ik).2 (Relations.step R2 v2 lines2 commit cp2 acc2 ik).2.
Proof.
  case: acc1 acc2 => s1 rels1 [s2 rels2]. case: ik => i kd /= [Hx [Hy [HD Hl]]] Hrels.
  have Hlam := vr_lam V i. have HB1 := vr_B1 V. have HB2 := vr_B2 V.
  have [HP1 HP2] := vr_P V. have [HC1 HC2] := vr_C V.
  have Hl1 := vr_lines1 V i. have Hl2 := vr_lines2 V i. have Hf := vr_f V i. have Hw := vr_win V i.
  rewrite /Relations.step /Relations.line /=.
  case: kd; case: (nth i commit false); rewrite /srel /=;
    (split; [repeat split | apply: Forall2_app; [exact: Hrels | repeat constructor]]);
    rs; try apply: r_phi; rs; try apply: r_wfold; rs; try apply: r_phi; rs.
Qed.

Lemma fold_step_rel l (acc1 : lstate R1 * list R1) (acc2 : lstate R2 * list R2) :
  srel acc1.1 acc2.1 -> Forall2 rel acc1.2 acc2.2 ->
  srel (fold_left (Relations.step R1 v1 lines1 commit cp1) l acc1).1
       (fold_left (Relations.step R2 v2 lines2 commit cp2) l acc2).1 /\
  Forall2 rel (fold_left (Relations.step R1 v1 lines1 commit cp1) l acc1).2
              (fold_left (Relations.step R2 v2 lines2 commit cp2) l acc2).2.
Proof.
  elim: l acc1 acc2 => [|ik l IH] acc1 acc2 Hs Hr; first by [].
  rewrite !Param.fold_left_cons. have [Hs' Hr'] := step_rel ik Hs Hr. exact: IH.
Qed.
End Step.

Lemma r_last_relation v1 v2 lines1 lines2 N1 N2 D1 D2 : vrel v1 v2 lines1 lines2 -> rel N1 N2 -> rel D1 D2 ->
  rel (Relations.last_relation R1 v1 N1 D1) (Relations.last_relation R2 v2 N2 D2).
Proof.
  move=> V HN HD. have Ha := vr_ac V. have Haz := vr_acz V. have Ht := vr_tau V.
  rewrite /Relations.last_relation; cbv zeta. rs; try apply: r_frob_even; try exact: r_frob_w; rs;
    try apply: r_frob_even; try exact: r_frob_w; rs.
Qed.

Theorem relations_rel v1 v2 lines1 lines2 commit : vrel v1 v2 lines1 lines2 ->
  Forall2 rel (Relations.relations R1 v1 lines1 commit) (Relations.relations R2 v2 lines2 commit).
Proof.
  move=> V. rewrite /Relations.relations; cbv zeta.
  have Hcp : rel (radd R1 (reven R1 (vac v1)) (rX R1)) (radd R2 (reven R2 (vac v2)) (rX R2)).
  { apply: (r_add H); [apply: (r_even H); exact: vr_ac V | exact: (r_X H)]. }
  have HB1 := vr_B1 V. have HB2 := vr_B2 V. have He1 := vr_end1 V. have He2 := vr_end2 V.
  set s01 := Build_lstate R1 _ _ _ _. set s02 := Build_lstate R2 _ _ _ _.
  have Hs0 : srel s01 s02.
  { rewrite /srel /s01 /s02 /=. by do !split; try apply: r_phi. }
  have [Hs Hr] := fold_step_rel (acc1 := (s01, nil)) (acc2 := (s02, nil)) commit V Hcp
                    (combine (seq 0 (length STEPS)) STEPS) Hs0 (Forall2_nil _).
  move: Hs Hr. case: (fold_left _ _ _) => s1 rels1. case: (fold_left _ _ _) => s2 rels2 /=.
  move=> [Hx [Hy [HD Hl]]] Hr. apply: Forall2_app => //.
  repeat constructor; rs; try apply: r_phi; try apply: (r_last_relation V); rs.
Qed.
End Rel.

(** * delta's fixed lines are a valid run (B9, the key's constants)

    New.  main has delta's line constants (c3, c4) = (-l, l xT - yT) of every step ([pairing.fixed_lines]), not its
    slopes or points.  [lines_run] replays them on Z pairs from delta: l = -c3, the step's relation, c4, and the
    next point.  If it accepts ([lines_ok]), the constants are the lines of a run whose relations hold ([lines_sound]):
    the hypotheses [Core.core_sound] has on delta, and the scaled line at C is the one the program computes from the
    constants ([cline]). *)

From Stdlib Require Import ZArith.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From mathcomp Require Import ring_tactic.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves.
From BLS12381 Require Import Spec.BLS12381 Spec.ZInst Spec.ZMorph Algebra.MillerSpec Algebra.Core.
From BLS12381 Require Algebra.Steps.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation F := 'F_pn.

(** ** The checker, on Z pairs *)
Definition f2dbl (a : fp2) : fp2 := f2add a a.
Definition f2tri (a : fp2) : fp2 := f2add (f2add a a) a.

Definition zstep : Type := (Base.Params.kind * fp2 * g2pt)%type.

(** 2 l y - 3 x^2 and l^2 - 2x at a doubling; l (xB - x) - (yB - y) and l^2 - x - xB at an addition. *)
Definition zrel (kd : Base.Params.kind) (B T : g2pt) (l : fp2) : fp2 :=
  match kd with
  | Base.Params.KD => f2sub (f2dbl (f2mulk l (snd T))) (f2tri (f2mulk (fst T) (fst T)))
  | Base.Params.KA => f2sub (f2mulk l (f2sub (fst B) (fst T))) (f2sub (snd B) (snd T))
  end.
Definition znext_x (kd : Base.Params.kind) (B T : g2pt) (l : fp2) : fp2 :=
  match kd with
  | Base.Params.KD => f2sub (f2mulk l l) (f2dbl (fst T))
  | Base.Params.KA => f2sub (f2sub (f2mulk l l) (fst T)) (fst B)
  end.

Fixpoint lines_run (B T : g2pt) (ks : list Base.Params.kind) (cs : list (fp2 * fp2)) : option (list zstep) :=
  match ks, cs with
  | nil, nil => Some nil
  | kd :: ks', (c3, c4) :: cs' =>
      let l := f2negz c3 in
      let m := f2sub (f2mulk l (fst T)) (snd T) in
      if f2eqb (zrel kd B T l) f2zero && f2eqb m c4 then
        let x2 := znext_x kd B T l in
        let T' := (x2, f2sub m (f2mulk l x2)) in
        if lines_run B T' ks' cs' is Some ss then Some ((kd, l, T') :: ss) else None
      else None
  | _, _ => None
  end.

Definition lines_ok (D : g2pt) (cs : list (fp2 * fp2)) : bool := lines_run D D STEPS cs.

(** ** Soundness *)
Definition pt2 (T : g2pt) : F2 * F2 := (psi2 (fst T), psi2 (snd T)).
Definition im_step (s : zstep) : Steps.step := (s.1.1, psi2 s.1.2, pt2 s.2).

(** The line at C from its constants: yC w^3 + c3 xC w^2 + c4. *)
Definition cline (C : F * F) (c : fp2 * fp2) : F12 :=
  E C.2 * w12 ^+ 3 + emb (psi2 c.1) * E C.1 * w12 ^+ 2 + emb (psi2 c.2).

Lemma f2eqb_psi a b : f2eqb a b -> psi2 a = psi2 b.
Proof.
  case: a => a0 a1; case: b => b0 b1. rewrite /f2eqb. cbn [fst snd].
  move=> /andP [/Z.eqb_eq -> /Z.eqb_eq ->]. by [].
Qed.

(* Unification must not unfold these while it looks for one of them. *)
Local Opaque f2add f2sub f2mulk f2negz f2eqb psi2.

Lemma dbl_relR (R : comNzRingType) (l x y : R) :
  l * y + l * y - (x * x + x * x + x * x) = 2%:R * (l * y) - 3%:R * (x * x).
Proof. ring. Qed.
Lemma dbl_xR (R : comNzRingType) (l x : R) : l * l - (x + x) = l * l - 2%:R * x.
Proof. ring. Qed.

Lemma step_sound kd B T l : psi2 (zrel kd B T l) = 0 ->
  let m := f2sub (f2mulk l (fst T)) (snd T) in let x2 := znext_x kd B T l in
  Steps.step_ok (pt2 B) (pt2 T) (kd, psi2 l, pt2 (x2, f2sub m (f2mulk l x2))).
Proof.
  move=> Hr m x2. rewrite /Steps.step_ok. case: kd Hr @x2 => Hr x2.
  - split.
    + rewrite -Hr /zrel /f2dbl /f2tri /Steps.dbl_rel /pt2. cbn [fst snd].
      by rewrite psi2_f2sub !psi2_f2add !psi2_f2mulk dbl_relR.
    + rewrite /Steps.dbl_next /pt2 /x2 /m /znext_x /f2dbl. cbn [fst snd].
      by rewrite !(psi2_f2sub, psi2_f2mulk, psi2_f2add) dbl_xR.
  - split.
    + rewrite -Hr /zrel /Steps.add_rel /pt2. cbn [fst snd]. by rewrite !(psi2_f2sub, psi2_f2mulk).
    + rewrite /Steps.add_next /pt2 /x2 /m /znext_x. cbn [fst snd]. by rewrite !(psi2_f2sub, psi2_f2mulk).
Qed.

Theorem run_sound B C ks : forall T cs zs, lines_run B T ks cs = Some zs ->
  let ss := map im_step zs in
  [/\ Steps.kinds ss = ks, Steps.steps_ok (pt2 B) (pt2 T) ss & slines C (pt2 T) ss = map (cline C) cs].
Proof.
  elim: ks => [|kd ks IH] T [|[c3 c4] cs] zs //=; first by case=> <-.
  move: (@step_sound kd B T (f2negz c3)). cbv zeta.
  move: (zrel kd B T (f2negz c3)) (znext_x kd B T (f2negz c3)) => rl x2 Hst.
  have Em := psi2_f2sub (f2mulk (f2negz c3) (fst T)) (snd T). rewrite psi2_f2mulk in Em.
  move: (f2sub (f2mulk (f2negz c3) (fst T)) (snd T)) Em Hst => m Em Hst.
  case: ifP => // /andP [/f2eqb_psi Hr /f2eqb_psi Hm].
  move: (IH (x2, f2sub m (f2mulk (f2negz c3) x2)) cs).
  case: (lines_run _ _ _ _) => [zs'|] // /(_ zs' erefl) [K1 K2 K3] [<-].
  have Hs := Hst (etrans Hr psi2_zero).
  split.
  - by rewrite /= -/(Steps.kinds _) K1.
  - by split.
  - cbn [map slines]. rewrite K3. congr (_ :: _).
    rewrite /sline /cline /im_step. cbn [fst snd].
    by rewrite -Hm Em psi2_f2negz opprK.
Qed.

Theorem lines_sound D C cs : lines_ok D cs ->
  exists sD, [/\ Steps.kinds sD = STEPS, Steps.steps_ok (pt2 D) (pt2 D) sD & slines C (pt2 D) sD = map (cline C) cs].
Proof.
  rewrite /lines_ok. case E : (lines_run D D STEPS cs) => [zs|] // _. exists (map im_step zs). exact: run_sound E.
Qed.

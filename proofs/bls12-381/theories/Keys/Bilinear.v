(** * The key's constants, from bilinearity on G1 x G2 (B9)

    New.  [Constants.keys_sound] asks for bilinearity at one key and input ([bilin_at]).  Here that instance is
    derived from the general [Spec/Bilinear.v]'s [bilinear_l], which names no key or input.  It needs IC_0 and IC_1
    in G1 and gamma in G2: [chk_points] tests them on the Z tower.  So for a key that passes [keys_ok] and
    [chk_points], the constants' equation of [Core.core_sound] holds for every x < 2^255 ([keys_sound_bilinear]). *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly qpoly qfpoly zmodp fintype.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.Instance Spec.ZInst Spec.Morph Spec.ZMorph Spec.Bilinear.
From BLS12381 Require Import Algebra.Core Keys.Windows Keys.Constants.
From BLS12381 Require Math.BLS12381 Algebra.Residue.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation h := (Residue.NZI.nz Math.BLS12381.H).

(** ** The spec's point tests, on Z *)
Definition g1Z_ok (P : g1Z) : bool := on_E tower_Z (g1_of tower_Z P) && r_tors1 tower_Z (g1_of tower_Z P).
Definition g2Z_ok (Q : g2Z) : bool := on_E' tower_Z (g2_of tower_Z Q) && in_G2 tower_Z (g2_of tower_Z Q).
Definition chk_points (vk : vkey) : bool := forallb g1Z_ok (vk_ic vk) && g2Z_ok (vk_gamma vk).

(** On any two towers: nothing may run [r] P. *)
Section Tests.
Variables (u u' : tower) (ok1 : Kp u -> Prop) (ok2 : K2 u -> Prop) (ok12 : K12 u -> Prop).
Variables (i1 : Kp u -> Kp u') (i2 : K2 u -> K2 u') (i12 : K12 u -> K12 u').
Hypothesis T : tmor u u' ok1 ok2 ok12 i1 i2 i12.

Lemma r_tors1_mor P : r_tors1 u (g1_of u P) = r_tors1 u' (g1_of u' P).
Proof.
  rewrite /r_tors1. have := gzmul_mor _ _ _ _ (m_p _ _ _ _ _ _ _ _ T) r _ _ (g1_of_mor T P).
  move: (gzmul (op u) r _) (gzmul (op u') r _). by move=> [a|] [b|].
Qed.
Lemma in_G2_mor Q : in_G2 u (g2_of u Q) = in_G2 u' (g2_of u' Q).
Proof.
  rewrite /in_G2. have := gzmul_mor _ _ _ _ (m_2 _ _ _ _ _ _ _ _ T) r _ _ (g2_of_mor T Q).
  move: (gzmul (o2 u) r _) (gzmul (o2 u') r _). by move=> [a|] [b|].
Qed.
Lemma on_E_mor P : on_E u (g1_of u P) = on_E u' (g1_of u' P).
Proof. exact: (gon_mor _ _ _ _ (m_p _ _ _ _ _ _ _ _ T) _ _ _ _ (m_ofZ _ _ _ _ _ _ _ _ T 4) (g1_of_mor T P)). Qed.
Lemma on_E'_mor Q : on_E' u (g2_of u Q) = on_E' u' (g2_of u' Q).
Proof. exact: (gon_mor _ _ _ _ (m_2 _ _ _ _ _ _ _ _ T) _ _ _ _ (m_of2 _ _ _ _ _ _ _ _ T TWIST_B) (g2_of_mor T Q)). Qed.
End Tests.

Lemma g1Z_sound P : g1Z_ok P -> G1 (g1_of tower_mc P).
Proof.
  move=> /andP [H1 H2]. split.
  - exact: (etrans (esym (on_E_mor tower_Z_mor P)) H1).
  - exact: (etrans (esym (r_tors1_mor tower_Z_mor P)) H2).
Qed.
Lemma g2Z_sound Q : g2Z_ok Q -> G2 (g2_of tower_mc Q).
Proof.
  move=> /andP [H1 H2]. split.
  - exact: (etrans (esym (on_E'_mor tower_Z_mor Q)) H1).
  - exact: (etrans (esym (in_G2_mor tower_Z_mor Q)) H2).
Qed.

Section Keys.
Hypothesis B : bilinear_l.
Variables (vk : vkey) (c : kconst) (ic0 ic1 : g1Z).
Hypothesis Hic : vk_ic vk = [:: ic0; ic1].

Lemma bilin_at_all x : chk_points vk -> (0 <= x)%Z -> bilin_at vk ic0 ic1 x.
Proof.
  rewrite /chk_points Hic => /andP [/= /andP [H0 /andP [H1 _]] HQ] Hx. rewrite /bilin_at Hic.
  exact: (bilinear_mul B (g1Z_sound H0) (g1Z_sound H1) (g2Z_sound HQ) Hx).
Qed.

Theorem keys_sound_bilinear x : keys_ok vk c -> chk_points vk -> (0 <= x < 2 ^ 255)%Z ->
  (vrun (vs_of x (plan_of c)) * end_of x (top_of c)) ^+ h =
  (fM (vk_alpha vk) (vk_beta vk) *
   miller (o12 tower_mc) (lift1 tower_mc (lin_comb tower_mc (vk_ic vk) [:: x]))
          (untwist tower_mc (g2_of tower_mc (vk_gamma vk)))) ^+ h.
Proof. move=> Hk Hp Hx. exact: (keys_sound Hic Hk Hx (bilin_at_all Hp (proj1 Hx))). Qed.
End Keys.

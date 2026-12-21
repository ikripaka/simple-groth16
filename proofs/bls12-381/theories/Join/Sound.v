(** * [main_sound]: if main accepts, Groth16 Verify holds, or a challenge was bad (J1)

    New (BN254 has no join yet).  The composition of track A's [Main.Impl.main_impl] (a run of main that succeeds
    has the facts of [impl_spec], on Z) with track B's [RootProg.root_count_prog] (S(z) = Q(z) M(z) gives M | every
    relation, or a bad (r, r2), or z a root of the nonzero S − Q M) and [Sound.relations_verify] (M | every
    relation, the links and the key's checks give [Spec.Groth16.verify]).  The bridges are [Join/Impl2Math.v]; the
    program's constants are the key's by [Join/Consts.v]'s [prog_consts].

    Hypotheses: [bilinear_l] (labelled axiom 3, a hypothesis, D-B-18); a key vk with one public input whose
    constants c pass track B's checker ([keys_ok], [chk_points]) and are main's ([prog_consts]); the witness's
    types (as [main_impl]).  For the fixture's key these three checks are computations, run by
    [Join/Fixture.v] (out of [prove], as [Keys/RunKeys.v]).

    Conclusion: X is bound to the transaction ([bound_x]), r and z are SHA-256 of the transcript ([fs_ok]), and
    either verify accepts the proof [proof_of E RW ZW] (A, B, C read from main's input) for the public input X,
    or the word RW gives a bad (r, r2) = (cR phi(RW), cR phi(RW mod 2^128)) ([bad_r], counted by
    [BadCount.bad_words]), or the word ZW gives a bad z = cR phi(ZW), a root of the nonzero G = S − Q M of size at
    most 164 ([bad_z], counted by [BadCount.bad_z_words]). *)

From Stdlib Require Import ZArith Lia List String.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset bigop ssralg poly polydiv qpoly zmodp.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Sha256.
From BLS12381 Require Import Base.Params Math.Fields Spec.BLS12381 Spec.Groth16 Spec.Instance Spec.Bilinear.
From BLS12381 Require Import Algebra.Param Algebra.RootCount2 Algebra.RootProg Algebra.Degree Algebra.Link
  Algebra.LinkMiller Algebra.Sound Keys.Windows Keys.Constants Keys.Bilinear Join.Consts Join.Impl2Math.
From BLS12381 Require Math.Flat Pairing.Relations Main.Start Main.Setup Main.LoopInv Main.Final Main.FinalMain
  Main.Values Main.Impl Generated.MainTop.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Local Open Scope ring_scope.
Local Notation t := tower_mc.

Section Main.
Variables (c : kconst) (E : nat -> Z * Z) (X RW ZW : Z) (Qe : nat -> Z * Z) (w : env).
Local Notation v := (Main.FinalMain.main_values E X RW ZW w).

(** The relations as polynomials, their monomials, Q and G = S − Q M, with r, r2 as the words give them. *)
Definition Rs : seq {poly 'F_pn} := Relations.relations poly_ring v (k_lines c) Relations.COMMIT.
Definition es : seq (nat * nat) := exps (Relations.parities Relations.COMMIT).
Definition Qp : {poly 'F_pn} := pphi (Main.FinalMain.q_coefs Qe).
Definition Gp : {poly 'F_pn} := combine2 Rs es (cR * phi RW) (cR * phi (RW mod 2 ^ 128)%Z) - Qp * Flat.M.

Definition bad_r : Prop := (cR * phi RW, cR * phi (RW mod 2 ^ 128)%Z) \in bad2_set Flat.M Rs es.
Definition bad_z : Prop := Gp != 0 /\ (size Gp <= 164)%N /\ root Gp (cR * phi ZW).

(** r and z are SHA-256 of the transcript ([impl_spec]'s Fiat–Shamir facts). *)
Definition fs_ok : Prop :=
  (exists h0 h, eval w Main.Setup.setup_h (Main.Start.input_of E X RW ZW) = Some h0 /\
     fold_left (Main.LoopInv.tstep w) Main.LoopInv.ksteps (Some h0) = Some h /\
     sha_finalize h = Some (encode 8 RW)) /\
  match Main.Final.zctx RW (Main.FinalMain.q_value Qe) with
  | Some c => sha_finalize c | None => None end = Some (encode 8 ZW).
End Main.

Lemma size_Gp c E X RW ZW Qe w : (size (Gp c E X RW ZW Qe w) <= 164)%N.
Proof.
  have [Hs Hac Hw] := @sizes_main E X RW ZW w.
  have [_ Hr0 Hr2] := @challenges E RW ZW.
  have H := deg_SQM (k_lines c) (Main.Start.rho_of E RW ZW 1) (Main.Start.rho_of E RW ZW 2) (Qp Qe) Hs Hac Hw.
  rewrite Hr0 Hr2 in H.
  apply: leq_trans H _. rewrite geq_max. apply/andP; split; first by [].
  rewrite -[164%N]/(152 + 12)%N leq_add2r. apply: leq_trans (size_pphi _) _.
  by rewrite Main.Impl.q_coefs_length.
Qed.

Section Sound.
Hypothesis Bl : bilinear_l.
Variables (vk : vkey) (c : kconst) (ic0 ic1 : g1Z).
Hypothesis Hic : vk_ic vk = [:: ic0; ic1].
Hypotheses (Hk : keys_ok vk c) (Hpts : chk_points vk) (Hc : prog_consts c).

Theorem main_sound sighash E X RW ZW e Qe w u :
  Main.Impl.inputs_ok E X RW ZW e -> Main.Values.leaves_typed w -> Main.FinalMain.qs_ok Qe ->
  w "w_in"%string = Some (VPair (Main.Start.input_of E X RW ZW) (encode 8 e)) ->
  w "wq"%string = Some (Main.FinalMain.q_value Qe) ->
  eval w (Generated.MainTop.main_top sighash) VUnit = Some u ->
  X = Main.Impl.bound_x sighash e /\ fs_ok E X RW ZW Qe w /\
  (verify t vk (proof_of E RW ZW) [:: X] \/ bad_r c E X RW ZW w \/ bad_z c E X RW ZW Qe w).
Proof.
  move=> Hin Ht HQ Hw Hq Hrun.
  have [Hcur [HXr [_ [_ [_ [Hid [Hh [Hz Hb]]]]]]]] := Main.Impl.main_impl _ _ _ _ _ _ _ _ _ Hin Ht HQ Hw Hq Hrun.
  split; first exact: Hb. split; first by split.
  have HX : (0 <= X)%Z by case: Hin => [_ [HX _]]; lia.
  rewrite (pc_lines Hc) in Hid.
  have [Hz0 Hr0 Hr2] := @challenges E RW ZW.
  have := root_count_prog (eq_at_z Hid). rewrite Hz0 Hr0 Hr2.
  case=> [Hrel | [Hbad | [HG Hroot]]].
  - left. have [HA HC HB] := curves_of Hcur.
    have [Lw Lt] := prog_links Hc HX.
    have Hinp : Spec.Groth16.inputs_ok vk [:: X].
    { rewrite /Spec.Groth16.inputs_ok Hic. cbn [List.length pred Nat.eqb forallb andb]. rewrite andbT.
      by rewrite (proj2 (Z.leb_le 0 X) HX) (proj2 (Z.ltb_lt X r) HXr). }
    have Hln : links c (proof_of E RW ZW) X (Main.FinalMain.main_values E X RW ZW w).
    { split; [exact: links_P | exact: links_B | exact: links_C | exact: Lw | exact: Lt]. }
    have Hr : rels_hold c (Main.FinalMain.main_values E X RW ZW w) by exact: Hrel.
    exact: (relations_verify Bl Hic Hk Hpts Hinp HA HC HB Hln Hr).
  - right; left. exact: Hbad.
  - right; right. split; first exact: HG. split; [exact: size_Gp | exact: Hroot].
Qed.
End Sound.

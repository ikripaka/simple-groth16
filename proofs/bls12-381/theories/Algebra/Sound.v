(** * The relations are sound: [relations_sound] (B8)

    New.  If every polynomial relation of [Relations] is a multiple of M ([rels_hold], one side of
    [RootProg.root_count_prog]) for the values v that the program gives the relations, and v is made from the proof
    and the key as [links] says, then B is in G2 and e(A, B) = e(alpha, beta) e(L, gamma) e(C, delta) with
    e(A, B) <> 0.  A composition: [Link.rels12_zero] (the relations are 0 in F_p12), [Link.link_points] (B's run
    and its end), [LinkMiller.link_miller] (conj(X) = X), [Keys.Constants.delta_sound] (delta's run, from the
    key's lines), [Keys.Bilinear.keys_sound_bilinear] (the constants' equation) into [Core.core_sound].

    [links] is the interface with the program's side (track A): P is -A, B and C are the proof's, and each
    window's a is its table's entry at x's digit ([l_win], [l_tau]), so the factors are the key's ([vs_link]).
    [relations_verify] reads the result as [verify] (with the program's curve and range checks).  Hypotheses
    beyond these: [bilinear_l] (D-B-18) and the key's checkers [keys_ok], [chk_points]. *)

From Stdlib Require Import ZArith Lia List.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq ssralg poly polydiv qpoly qfpoly zmodp.
From BLS12381 Require Import Base.Params Math.Fields Math.Flat Math.Curves Algebra.Param Algebra.Torus.
From BLS12381 Require Import Spec.BLS12381 Spec.Groth16 Spec.Instance Spec.Bilinear.
From BLS12381 Require Import Algebra.Core Keys.Lines Keys.Windows Keys.Constants Keys.Bilinear.
From BLS12381 Require Import Algebra.Link Algebra.LinkMiller.
From BLS12381 Require Math.G2 Algebra.Steps Pairing.Relations Spec.Equation.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory PNI.
Import Relations (values, vP, vB, vC, vac, vwin, vtau).
Local Open Scope ring_scope.
Local Notation C12 := (qpolyC h12).
Local Notation t := tower_mc.

(** ** The witness's factors are the key's *)

Section Factors.
Variable x : Z.
Local Notation entd := (fun w => ent w (dig x w)).

Lemma fold_facs (ws : list (list Z)) (wins : seq win) (D0 : F12) : map a6 ws = map entd wins ->
  fold_left (fun D a => D * (Relations.reven R12 a - Relations.rX R12)) ws D0 = D0 * facs x wins.
Proof.
  (* no [/=]: it would unfold [reven] at [R12] *)
  elim: ws wins D0 => [|a ws IH] [|w wins] D0 H; try discriminate H; first by rewrite /facs /= mulr1.
  move: H; cbn [map] => -[Ha Hws]. rewrite fold_left_cons (IH wins _ Hws). cbv beta.
  have -> : facs x (w :: wins) = fac x w * facs x wins by [].
  by rewrite /fac reven12 Ha mulrA.
Qed.

Lemma vs_link v (plan : seq (seq win)) :
  map (map a6) (vwin v) = map (map entd) plan -> size plan = size STEPS -> vs v = vs_of x plan.
Proof.
  move=> H Hs. have Hsz : size (vwin v) = size plan by rewrite -(size_map (map a6)) H size_map.
  rewrite /vs /vs_of -(mkseq_nth [::] plan) /mkseq Hs -map_comp.
  apply/eq_in_map => i. rewrite mem_iota add0n => /andP [_ Hi].
  have Hi' : (i < size plan)%N by rewrite Hs.
  have := congr1 (fun l => nth [::] l i) H. rewrite (nth_map [::]) ?Hsz // (nth_map [::]) // => Hn.
  by rewrite /vfac lnth_nth (fold_facs _ Hn) mul1r.
Qed.
End Factors.

Lemma plan_chk_size bsq ks plan : plan_chk bsq ks plan -> size plan = size ks.
Proof. elim: ks plan => [|k ks IH] [|ws plan] //= /andP [_ /IH ->]. by []. Qed.

Lemma r_lt : (r < 2 ^ 255)%Z. Proof. by vm_compute. Qed.

(** ** The theorem *)

Section Sound.
Hypothesis Bl : bilinear_l.
Variables (vk : vkey) (c : kconst) (ic0 ic1 : g1Z) (pf : proof) (x : Z) (v : values).
Hypothesis Hic : vk_ic vk = [:: ic0; ic1].

(** The relations hold as polynomials: [root_count_prog]'s first case. *)
Definition rels_hold : Prop :=
  forall j, (j < size (Relations.relations poly_ring v (k_lines c) Relations.COMMIT))%N ->
    Flat.M %| (Relations.relations poly_ring v (k_lines c) Relations.COMMIT)`_j.

(** The values the program gives the relations, read in F_p: P = -A, B, C, and the windows' a's (and the end's)
    are the key's table entries at x's digits. *)
Record links : Prop := Links {
  l_P : Pv v = (phi (pr_a pf).1, - phi (pr_a pf).2);
  l_B : Bv v = pt2 (pr_b pf);
  l_C : Cv v = (phi (pr_c pf).1, phi (pr_c pf).2);
  l_win : map (map a6) (vwin v) = map (map (fun w => ent w (dig x w))) (plan_of c);
  l_tau : a6 (vtau v) = ent (top_of c) (dig x (top_of c)) }.

Theorem relations_sound :
  keys_ok vk c -> chk_points vk -> (0 <= x < 2 ^ 255)%Z ->
  on_E t (g1_of t (pr_a pf)) -> on_E t (g1_of t (pr_c pf)) -> on_E' t (g2_of t (pr_b pf)) ->
  links -> rels_hold ->
  let A := g1_of t (pr_a pf) in let B := g2_of t (pr_b pf) in let C := g1_of t (pr_c pf) in
  [/\ bmul Math.G2.RP' B = None, e t A B != 0 &
      e t A B = e t (g1_of t (vk_alpha vk)) (g2_of t (vk_beta vk)) *
                e t (lin_comb t (vk_ic vk) [:: x]) (g2_of t (vk_gamma vk)) * e t C (g2_of t (vk_delta vk))].
Proof.
  move=> Hk Hp Hx HA HC HB [lP lB lC lW lT] Hr A B C.
  have H0 := rels12_zero Hr.
  have [kB oB eB] := link_points H0.
  have [HD [sD [kD oD Hl]]] := delta_sound (Cv v) Hk.
  have Hsz : size (k_lines c) = size STEPS.
  { by rewrite -(size_map (cline (Cv v))) -Hl size_slines -size_kinds kD. }
  have HX := link_miller H0 COMMIT_last Hsz Hl.
  have [Sv Nv] := vs_ok v.
  have Hplan : size (plan_of c) = size STEPS.
  { case/and3P: Hk => /and4P [_ _ _ Ht] _ _. by rewrite size_map (plan_chk_size Ht). }
  have HK := keys_sound_bilinear Bl Hic Hk Hp Hx.
  (* [fM] by hand: unification would unfold [miller] on the other side *)
  rewrite -(vs_link lW Hplan) /end_of -lT /fM /fm in HK.
  rewrite lP in HX.
  have OA := (on_E_mc (pr_a pf).1 (pr_a pf).2).1 HA.
  have OC : on_curve (4%:R : 'F_pn) (Cv v) by rewrite lC; exact: (on_E_mc (pr_c pf).1 (pr_c pf).2).1 HC.
  have OB : on_curve b2 (Bv v) by rewrite lB; exact: (on_E'_mc (pr_b pf).1 (pr_b pf).2).1 HB.
  have T := @core_sound (phi (pr_a pf).1, phi (pr_a pf).2) (Cv v) (Bv v) (pt2 (vk_delta vk)) (sB v) sD (vs v)
            (a6 (vac v)) (a6 (vtau v)) (g1_of t (vk_alpha vk)) (g2_of t (vk_beta vk))
            (lin_comb t (vk_ic vk) [:: x]) (g2_of t (vk_gamma vk)).
  have T1 := T OA.
  have T2 := T1 OC OB HD.
  have T3 := T2 kB oB kD oD eB.
  have T4 := T3 Sv Nv.
  have T5 := T4 HX.
  have T6 := T5 HK.
  rewrite lB lC in T6. exact: T6.
Qed.

(** As the spec's [verify], with the program's curve and range checks. *)
Corollary relations_verify :
  keys_ok vk c -> chk_points vk -> inputs_ok vk [:: x] ->
  on_E t (g1_of t (pr_a pf)) -> on_E t (g1_of t (pr_c pf)) -> on_E' t (g2_of t (pr_b pf)) ->
  links -> rels_hold -> verify t vk pf [:: x] = true.
Proof.
  move=> Hk Hp Hin HA HC HB Hln Hr.
  have Hx : (0 <= x < 2 ^ 255)%Z.
  { move: Hin. rewrite /inputs_ok /= andbT => /andP [_ /andP [/Z.leb_le H1 /Z.ltb_lt H2]].
    have := r_lt. lia. }
  have [HG HN HE] := relations_sound Hk Hp Hx HA HC HB Hln Hr.
  (* the parts by name: [done] would compare them with the hypotheses by conversion *)
  apply/(Equation.verify_equation vk pf [:: x]). split.
  - split; [exact: HA | exact: HC].
  - split; [exact: HB | exact: HG].
  - exact: Hin.
  - exact: HN.
  - exact: HE.
Qed.
End Sound.

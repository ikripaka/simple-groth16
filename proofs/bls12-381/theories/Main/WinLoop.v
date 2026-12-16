(** * The steps with windows, the loop's last step, and the whole loop (A8, box 5)

    Copied in spirit from groth16-bn254/theories/Main/WinLoop.v (commit a0290b7).  Changed: BLS12-381's own
    steps (1, 8, 18: additions with windows, [STEP_A]; 63, 65: committing doublings with windows, [STEP_DG];
    67: the last, [STEP_DGE], D-A-19), whose window factors are a(z) − z ([Main/WinVal.v]), not BN254's pairs.

    [run_zs]: the run's z, .., z^11 give WIN its zs = (z, z^2, z^4, .., z^10).  [own_a_gen], [own_d_gen]: a
    step with its own body keeps [linv] ([LoopInv.step_ok]) if its body is WIN, δ's constants, its step function
    and the transcript ([Main/WinSteps.v]: [bodyN]), its WIN gives g_D ([Main/WinStep.v]: [winN_ok]), and
    (premises, discharged in box 6 from the witness and the constants) mo is X's word, the step's windows in
    [values] are the tables' entries at X's digits ([wents]), and its leaf and δ's constants match
    ([own_leaf_a], [own_leaf_d]).  [own_step_ok1] .. [own_step_ok65]: the five instances.  [step67_ok]: the
    last step leaves [linv_last] (the state (fe, fo, se, x, y), so).  [steps_ok]: the 67 steps before it keep
    [linv].  [loop_last]: a run of the whole loop ends in [linv_last] of [Relations]' fold over [STEPS]. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Pairing.Relations Pairing.Bridge.
From BLS12381 Require Import Generated.Functions Functions.Tighten Functions.StepD Functions.StepA Functions.StepDG.
From BLS12381 Require Import Main.Steps Generated.MainLoop Generated.MainSteps Main.Loop Main.Bodies Main.StepOk.
From BLS12381 Require Import Main.LoopInv Main.Windows Main.WinProd Main.WinStep Main.WinVal Main.WinSteps.
Import ListNotations.
Open Scope Z_scope.

(** ** The run's powers of z, c_p and g_D *)

(** rc, the run's z, .., z^11 (variables 12 to 22 of [sval]), is [rc_val e], and its 1st, 2nd, 4th, .., 10th
    elements are WIN's zs, of values [zvals z]. *)
Lemma run_zs z r2 se so s v ra rc :
  matches (sval z r2 se so s v) (VPair ra rc) step_run ->
  exists e, rc = rc_val e /\
    matches (fun i => nth (i - 6) (zvals z) 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6).
Proof.
  intros H. unfold step_run in H. apply matches_pair in H as [_ H]. els_cbv_in H.
  repeat match goal with
  | Hm : matches _ ?x (APair _ _) |- _ =>
      is_var x; let a := fresh "a" in let b := fresh "a" in let H1 := fresh "Hm" in let H2 := fresh "Hm" in
      apply matches_pair_inv in Hm as (a & b & -> & H1 & H2)
  end.
  eexists (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: nil). split; [reflexivity|].
  unfold zs_val. cbn [nth]. els_cbv. repeat apply matches_pair_intro.
  all: (eapply matches_weaken; [eassumption|]); wk;
       unfold sval, zvals, run_any, run_commit; cbn [nth app map seq Nat.sub]; reflexivity.
Qed.

Lemma restv_cp z cp v cpw : matches (restv z cp v) cpw (els [GB] 0) -> matches (fun _ => cp) cpw (els [GB] 0).
Proof. intros H. eapply matches_weaken; [exact H|]. wk. reflexivity. Qed.

Lemma gd_one rho g : matches rho g (els [GB] 0) -> matches (fun _ => rho 0%nat) g (els [GB] 0).
Proof. intros H. eapply matches_weaken; [exact H|]. wk. reflexivity. Qed.

(** ** The windows' entries *)

(** The entries that the tables tq (each with its byte's path in X) select at X's digits. *)
Definition wents (tq : list (term * list bool)) (X : Z) : list (list (Z * Z)) :=
  map (fun t => ent (fst (tleaf6 8 (fst t) (wdig X (snd t)))) (snd (tleaf6 8 (fst t) (wdig X (snd t))))) tq.

Lemma wents_len tq X : Forall (fun e => length e = 6%nat) (wents tq X).
Proof. induction tq as [|t tq IH]; constructor; [reflexivity | exact IH]. Qed.

Lemma wents_reven z es : Forall (fun e => length e = 6%nat) es ->
  Forall2 (fun a wv => eqp wv (rsub (num_ring z) (reven (num_ring z) a) (rX (num_ring z))))
    (map ent_a es) (map (fun e => wval e (zvals z)) es).
Proof. induction 1; constructor; [apply wval_reven; assumption | assumption]. Qed.

(** The tables and bytes of each own step's windows, in [winsN]'s order ([Main/WinStep.v]). *)
Definition wtq1 : list (term * list bool) :=
  [(n7691, [true; true; true; true; true]); (n8220, [true; true; true; true; false]);
   (n8749, [true; true; true; false; true]); (n9278, [true; true; true; false; false]);
   (n9807, [true; true; false; true; true]); (n10336, [true; true; false; true; false]);
   (n10865, [true; true; false; false; true]); (n11394, [true; true; false; false; false])].
Definition wtq8 : list (term * list bool) :=
  [(n12364, [true; false; false; false; false]); (n12893, [false; true; true; true; true]);
   (n13422, [false; true; true; true; false]); (n13951, [false; true; true; false; true]);
   (n14480, [false; true; true; false; false]); (n15009, [false; true; false; true; true]);
   (n15538, [false; true; false; true; false])].
Definition wtq18 : list (term * list bool) :=
  [(n16454, [true; false; true; true; true]); (n16983, [true; false; true; true; false]);
   (n17512, [true; false; true; false; true]); (n18041, [true; false; true; false; false]);
   (n18570, [true; false; false; true; true]); (n19099, [true; false; false; true; false]);
   (n19628, [true; false; false; false; true])].
Definition wtq63 : list (term * list bool) :=
  [(n20614, [false; false; false; true; true]); (n21143, [false; false; false; true; false]);
   (n21672, [false; false; false; false; true])].
Definition wtq65 : list (term * list bool) :=
  [(n22312, [false; false; true; true; false]); (n22841, [false; false; true; false; true]);
   (n23370, [false; false; true; false; false])].
Definition wtq67 : list (term * list bool) :=
  [(n24010, [false; true; false; false; true]); (n24539, [false; true; false; false; false]);
   (n25068, [false; false; true; true; true])].

(** [rhoN]'s window values are [wval] of these entries (by unfolding only the lists: [tleaf6] stays folded). *)
Ltac rho_map rho tq :=
  intros; cbv [map seq rho nth app wents tq fst snd wv]; reflexivity.

Lemma rho1_map X zv cpv : map (rho1 X zv cpv) (seq 0 8) = map (fun e => wval e zv) (wents wtq1 X).
Proof. rho_map rho1 wtq1. Qed.
Lemma rho8_map X zv cpv : map (rho8 X zv cpv) (seq 0 7) = map (fun e => wval e zv) (wents wtq8 X).
Proof. rho_map rho8 wtq8. Qed.
Lemma rho18_map X zv cpv : map (rho18 X zv cpv) (seq 0 7) = map (fun e => wval e zv) (wents wtq18 X).
Proof. rho_map rho18 wtq18. Qed.
Lemma rho63_map X zv : map (rho63 X zv) (seq 0 3) = map (fun e => wval e zv) (wents wtq63 X).
Proof. rho_map rho63 wtq63. Qed.
Lemma rho65_map X zv : map (rho65 X zv) (seq 0 3) = map (fun e => wval e zv) (wents wtq65 X).
Proof. rho_map rho65 wtq65. Qed.
Lemma rho67_map X zv : map (rho67 X zv) (seq 0 3) = map (fun e => wval e zv) (wents wtq67 X).
Proof. rho_map rho67 wtq67. Qed.

Lemma rho1_14 X z cpv : rho1 X (zvals z) cpv 14%nat = cpv.
Proof. cbv [rho1 nth app zvals map]. reflexivity. Qed.
Lemma rho8_14 X z cpv : rho8 X (zvals z) cpv 14%nat = cpv.
Proof. cbv [rho8 nth app zvals map]. reflexivity. Qed.
Lemma rho18_14 X z cpv : rho18 X (zvals z) cpv 14%nat = cpv.
Proof. cbv [rho18 nth app zvals map]. reflexivity. Qed.

(** ** The own steps keep [linv] *)

Section Own.
  Variables (w : env) (z r2 : Z) (v : values) (lines : list (fp2 * fp2)) (cp : Z) (mo : value).

  (** Step n's leaf (witness node wn) is (λ, (f1, f2)) with f's 12 values, and it and δ's constants (the term
      kt) match under [stepa_val] (an addition) or [stepdg_val] (a doubling), whatever g_D's value. *)
  Definition own_leaf_a (n : nat) (wn kt : term) : Prop :=
    exists lam f1 f2, eval w wn VUnit = Some (VPair lam (VPair f1 f2)) /\ f12 v n /\
      forall se so s gdv,
        matches (stepa_val z r2 se so gdv s v lines n) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) /\
        forall a d, eval w kt a = Some d -> matches (stepa_val z r2 se so gdv s v lines n) d (els [UB; UB; UB; UB] 40).

  Definition own_leaf_d (n : nat) (wn kt : term) : Prop :=
    exists lam f1 f2, eval w wn VUnit = Some (VPair lam (VPair f1 f2)) /\ f12 v n /\
      forall se so s gdv,
        matches (stepdg_val z r2 se so gdv s v lines n) (VPair lam (VPair f1 f2)) (stepdc_leaf (WORD_MAX, WORD_MAX)) /\
        forall a d, eval w kt a = Some d -> matches (stepdg_val z r2 se so gdv s v lines n) d (els [UB; UB; UB; UB] 38).

  (** An addition with windows: body bt, WIN wint with nw windows of values [rhoF], δ's constants kt. *)
  Lemma own_a_gen n wn bt wint kt nw (rhoF : Z -> list Z -> Z -> nat -> Z) tq X :
    nth n main_loop (LOwn Unit Unit) = LOwn wn bt ->
    nth n STEPS KD = KA -> nth n COMMIT false = true ->
    (forall core so h ra rc cpw xbw ybw mo' lam f1 f2 out,
      eval w bt (VPair (state core so h ra rc (rest cpw xbw ybw mo')) (VPair lam (VPair f1 f2))) = Some out ->
      exists g d r h',
        eval w wint (VPair (state core so h ra rc (rest cpw xbw ybw mo')) (VPair lam (VPair f1 f2))) = Some g /\
        eval w kt (VPair (state core so h ra rc (rest cpw xbw ybw mo')) (VPair lam (VPair f1 f2))) = Some d /\
        eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2)))
                             (VPair (VPair (VPair xbw ybw) g) d)) = Some r /\
        sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo'))) ->
    (forall core so h ra e cpw xbw ybw X' leaf zv cpv g,
      length zv = 6%nat ->
      matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
      matches (fun _ => cpv) cpw (els [GB] 0) ->
      eval w wint (VPair (VPair (VPair (VPair core so) h)
                                (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X'))))) leaf)
        = Some g ->
      matches (fun i => nth i (gd_a nw (rhoF X' zv cpv)) 0) g (els [GB] 0)) ->
    (forall zv cpv, map (rhoF X zv cpv) (seq 0 nw) = map (fun e => wval e zv) (wents tq X)) ->
    (forall cpv, rhoF X (zvals z) cpv 14%nat = cpv) ->
    mo = encode 8 X -> nth n (vwin v) [] = map ent_a (wents tq X) -> own_leaf_a n wn kt ->
    step_ok w z r2 v lines cp mo n.
  Proof.
    intros En Ek Ec Hbody Hwin Hrho H14 Hmo Hw
      (lam & f1 & f2 & Hl & (f0 & f1' & f2' & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & Hf) & Hlk)
      [[s rels] [se so]] ht S S' Hinv Hev.
    rewrite En in Hev. cbn [step_eval] in Hev. rewrite Hl in Hev.
    assert (Hlv : leafv w n = Some (VPair lam (VPair f1 f2))) by (unfold leafv; rewrite En; exact Hl).
    unfold linv in Hinv. cbn [fst snd] in Hinv.
    destruct Hinv as (st & h & ra & rc & cpw & xbw & ybw & -> & -> & Hst & Hrun & Hcp & Hxb & Hyb).
    destruct (matches_pair_inv _ _ _ _ Hst) as (core & so_v & -> & _ & _).
    destruct (Hbody core so_v h ra rc cpw xbw ybw mo lam f1 f2 S' Hev) as (g & d & r & h' & Hg & Hd & Hr & Hh & ->).
    destruct (run_zs _ _ _ _ _ _ _ _ Hrun) as (e & -> & Hzs).
    rewrite Hmo in Hg.
    pose proof (gd_one _ _ (Hwin core so_v h ra e cpw xbw ybw X _ (zvals z) cp g eq_refl Hzs (restv_cp _ _ _ _ Hcp) Hg))
      as Hgd.
    set (gdv := nth 0 (gd_a nw (rhoF X (zvals z) cp)) 0) in Hgd.
    destruct (Hlk se so s gdv) as [Hleaf Hdk].
    assert (Hwf : eqp (wfold z (nth n (vwin v) []) (rmul (num_ring z) (lD _ s) cp)) (lD _ s * gdv)).
    { rewrite Hw.
      pose proof (wfold_gd z (map ent_a (wents tq X)) (map (rhoF X (zvals z) cp) (seq 0 nw)) (lD _ s) cp) as HW.
      rewrite Hrho in HW. specialize (HW (wents_reven z _ (wents_len tq X))).
      unfold eqp in *. rewrite HW. f_equal. unfold gdv, gd_a. cbn [nth]. rewrite H14, wprod_map, Hrho. ring. }
    rewrite Ek.
    destruct (step_aw_ok w z r2 v lines COMMIT cp n s rels se so core so_v ra (rc_val e) xbw ybw lam f1 f2 g d r gdv
                f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Ec Hf Hwf Hst Hrun Hxb Hyb Hgd Hleaf (Hdk _ _ Hd) Hr)
      as (rel & crel & Hrels & Hlo & Hst2).
    rewrite (pstep_two z r2 v lines cp _ _ _ _ _ _ _ _ Hrels Ec).
    split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
    unfold linv. cbn [fst snd]. exists r, h', ra, (rc_val e), cpw, xbw, ybw. split; [reflexivity|].
    split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec; exact Hh|]. split; [exact Hst2|].
    split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | split; [exact Hcp | split; [exact Hxb | exact Hyb]]].
  Qed.

  (** A committing doubling with windows: [STEP_DG] on (g_D, d). *)
  Lemma own_d_gen n wn bt wint kt nw (rhoF : Z -> list Z -> nat -> Z) tq X :
    nth n main_loop (LOwn Unit Unit) = LOwn wn bt ->
    nth n STEPS KD = KD -> nth n COMMIT false = true ->
    (forall core so h ra rc cpw xbw ybw mo' lam f1 f2 out,
      eval w bt (VPair (state core so h ra rc (rest cpw xbw ybw mo')) (VPair lam (VPair f1 f2))) = Some out ->
      exists g d r h',
        eval w wint (VPair (state core so h ra rc (rest cpw xbw ybw mo')) (VPair lam (VPair f1 f2))) = Some g /\
        eval w kt (VPair (state core so h ra rc (rest cpw xbw ybw mo')) (VPair lam (VPair f1 f2))) = Some d /\
        eval w STEP_DG (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d))
          = Some r /\
        sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo'))) ->
    (forall core so h ra e cpw xbw ybw X' leaf zv g,
      length zv = 6%nat ->
      matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
      eval w wint (VPair (VPair (VPair (VPair core so) h)
                                (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X'))))) leaf)
        = Some g ->
      matches (fun i => nth i (gd_d nw (rhoF X' zv)) 0) g (els [GB] 0)) ->
    (forall zv, map (rhoF X zv) (seq 0 nw) = map (fun e => wval e zv) (wents tq X)) ->
    mo = encode 8 X -> nth n (vwin v) [] = map ent_a (wents tq X) -> own_leaf_d n wn kt ->
    step_ok w z r2 v lines cp mo n.
  Proof.
    intros En Ek Ec Hbody Hwin Hrho Hmo Hw
      (lam & f1 & f2 & Hl & (f0 & f1' & f2' & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & Hf) & Hlk)
      [[s rels] [se so]] ht S S' Hinv Hev.
    rewrite En in Hev. cbn [step_eval] in Hev. rewrite Hl in Hev.
    assert (Hlv : leafv w n = Some (VPair lam (VPair f1 f2))) by (unfold leafv; rewrite En; exact Hl).
    unfold linv in Hinv. cbn [fst snd] in Hinv.
    destruct Hinv as (st & h & ra & rc & cpw & xbw & ybw & -> & -> & Hst & Hrun & Hcp & Hxb & Hyb).
    destruct (matches_pair_inv _ _ _ _ Hst) as (core & so_v & -> & _ & _).
    destruct (Hbody core so_v h ra rc cpw xbw ybw mo lam f1 f2 S' Hev) as (g & d & r & h' & Hg & Hd & Hr & Hh & ->).
    destruct (run_zs _ _ _ _ _ _ _ _ Hrun) as (e & -> & Hzs).
    rewrite Hmo in Hg.
    pose proof (gd_one _ _ (Hwin core so_v h ra e cpw xbw ybw X _ (zvals z) g eq_refl Hzs Hg)) as Hgd.
    set (gdv := nth 0 (gd_d nw (rhoF X (zvals z))) 0) in Hgd.
    destruct (Hlk se so s gdv) as [Hleaf Hdk].
    assert (Hwf : eqp (wfold z (nth n (vwin v) []) (rmul (num_ring z) (lD _ s) (lD _ s))) (lD _ s * lD _ s * gdv)).
    { rewrite Hw.
      pose proof (wfold_gd z (map ent_a (wents tq X)) (map (rhoF X (zvals z)) (seq 0 nw)) (lD _ s) (lD _ s)) as HW.
      rewrite Hrho in HW. specialize (HW (wents_reven z _ (wents_len tq X))).
      unfold eqp in *. rewrite HW. f_equal. unfold gdv, gd_d. cbn [nth]. rewrite wprod_map, Hrho. reflexivity. }
    rewrite Ek.
    destruct (step_dgw_ok w z r2 v lines COMMIT cp n s rels se so core so_v ra (rc_val e) lam f1 f2 g d r gdv
                f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Ec Hf Hwf Hst Hrun Hgd Hleaf (Hdk _ _ Hd) Hr)
      as (rel & crel & Hrels & Hlo & Hst2).
    rewrite (pstep_two z r2 v lines cp _ _ _ _ _ _ _ _ Hrels Ec).
    split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
    unfold linv. cbn [fst snd]. exists r, h', ra, (rc_val e), cpw, xbw, ybw. split; [reflexivity|].
    split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec; exact Hh|]. split; [exact Hst2|].
    split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | split; [exact Hcp | split; [exact Hxb | exact Hyb]]].
  Qed.

  (** The five own steps before the last. *)
  Theorem own_step_ok1 X :
    mo = encode 8 X -> nth 1 (vwin v) [] = map ent_a (wents wtq1 X) -> own_leaf_a 1 wl1 k7162 ->
    step_ok w z r2 v lines cp mo 1.
  Proof.
    exact (own_a_gen 1 wl1 _ win1_t k7162 8 rho1 wtq1 X eq_refl ltac:(vm_compute; reflexivity) eq_refl
             (body1 w) (win1_ok w) (rho1_map X) (rho1_14 X z)).
  Qed.

  Theorem own_step_ok8 X :
    mo = encode 8 X -> nth 8 (vwin v) [] = map ent_a (wents wtq8 X) -> own_leaf_a 8 wl8 k11835 ->
    step_ok w z r2 v lines cp mo 8.
  Proof.
    exact (own_a_gen 8 wl8 _ win8_t k11835 7 rho8 wtq8 X eq_refl ltac:(vm_compute; reflexivity) eq_refl
             (body8 w) (win8_ok w) (rho8_map X) (rho8_14 X z)).
  Qed.

  Theorem own_step_ok18 X :
    mo = encode 8 X -> nth 18 (vwin v) [] = map ent_a (wents wtq18 X) -> own_leaf_a 18 wl18 k15925 ->
    step_ok w z r2 v lines cp mo 18.
  Proof.
    exact (own_a_gen 18 wl18 _ win18_t k15925 7 rho18 wtq18 X eq_refl ltac:(vm_compute; reflexivity) eq_refl
             (body18 w) (win18_ok w) (rho18_map X) (rho18_14 X z)).
  Qed.

  Theorem own_step_ok63 X :
    mo = encode 8 X -> nth 63 (vwin v) [] = map ent_a (wents wtq63 X) -> own_leaf_d 63 wl63 k20085 ->
    step_ok w z r2 v lines cp mo 63.
  Proof.
    exact (own_d_gen 63 wl63 _ win63_t k20085 3 rho63 wtq63 X eq_refl ltac:(vm_compute; reflexivity) eq_refl
             (body63 w) (win63_ok w) (rho63_map X)).
  Qed.

  Theorem own_step_ok65 X :
    mo = encode 8 X -> nth 65 (vwin v) [] = map ent_a (wents wtq65 X) -> own_leaf_d 65 wl65 k21783 ->
    step_ok w z r2 v lines cp mo 65.
  Proof.
    exact (own_d_gen 65 wl65 _ win65_t k21783 3 rho65 wtq65 X eq_refl ltac:(vm_compute; reflexivity) eq_refl
             (body65 w) (win65_ok w) (rho65_map X)).
  Qed.

  (** ** The last step *)

  (** After step 67 ([STEP_DGE]): the state is (fe, fo, se, x, y) and so, fe + fo ≡ D and fe − fo ≡ f at −z
      ([rconj_full] of the last committed value); the run and the rest are kept. *)
  Definition linv_last (acc : lacc z) (ht : option value) (S : value) : Prop :=
    let s := fst (fst acc) in let se := fst (snd acc) in let so := snd (snd acc) in
    exists st h ra rc cpw xbw ybw fe fo,
      S = VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw mo)) /\ ht = Some h /\
      eqp (fe + fo) (lD _ s) /\ eqp (fe - fo) (rconj_full (num_ring z) (lfl _ s)) /\
      matches (fun j => nth j [fe; fo; se; lx _ s; ly _ s; so] 0) st step_state_last /\
      matches (sval z r2 se so s v) (VPair ra rc) step_run /\
      matches (restv z cp v) cpw (els [GB] 0) /\ matches (restv z cp v) xbw (els [KB] 1) /\
      matches (restv z cp v) ybw (els [KB] 2).

  Theorem step67_ok X :
    mo = encode 8 X -> nth 67 (vwin v) [] = map ent_a (wents wtq67 X) -> own_leaf_d 67 wl67 k23481 ->
    forall acc ht S S', linv z r2 v cp mo acc ht S ->
      step_eval w (nth 67 main_loop (LOwn Unit Unit)) S = Some S' ->
      linv_last (pstep z r2 v lines cp acc (67%nat, nth 67 STEPS KD)) (tstep w ht (67%nat, nth 67 STEPS KD)) S' /\
      leaf_low w 67.
  Proof.
    intros Hmo Hw (lam & f1 & f2 & Hl & (f0 & f1' & f2' & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & Hf) & Hlk)
      [[s rels] [se so]] ht S S' Hinv Hev.
    assert (En : nth 67 main_loop (LOwn Unit Unit) = LOwn wl67 (body_of n25176)) by reflexivity.
    assert (Ek : nth 67 STEPS KD = KD) by (vm_compute; reflexivity).
    assert (Ec : nth 67 COMMIT false = true) by reflexivity.
    rewrite En in Hev. cbn [step_eval] in Hev. rewrite Hl in Hev.
    assert (Hlv : leafv w 67 = Some (VPair lam (VPair f1 f2))) by (unfold leafv; rewrite En; exact Hl).
    unfold linv in Hinv. cbn [fst snd] in Hinv.
    destruct Hinv as (st & h & ra & rc & cpw & xbw & ybw & -> & -> & Hst & Hrun & Hcp & Hxb & Hyb).
    destruct (matches_pair_inv _ _ _ _ Hst) as (core & so_v & -> & _ & _).
    destruct (body67 w core so_v h ra rc cpw xbw ybw mo lam f1 f2 S' Hev) as (g & d & r & h' & Hg & Hd & Hr & Hh & ->).
    destruct (run_zs _ _ _ _ _ _ _ _ Hrun) as (e & -> & Hzs).
    rewrite Hmo in Hg.
    pose proof (gd_one _ _ (win67_ok w core so_v h ra e cpw xbw ybw X _ (zvals z) g eq_refl Hzs Hg)) as Hgd.
    set (gdv := nth 0 (gd_d 3 (rho67 X (zvals z))) 0) in Hgd.
    destruct (Hlk se so s gdv) as [Hleaf Hdk].
    assert (Hwf : eqp (wfold z (nth 67 (vwin v) []) (rmul (num_ring z) (lD _ s) (lD _ s))) (lD _ s * lD _ s * gdv)).
    { rewrite Hw.
      pose proof (wfold_gd z (map ent_a (wents wtq67 X)) (map (rho67 X (zvals z)) (seq 0 3)) (lD _ s) (lD _ s)) as HW.
      rewrite rho67_map in HW. specialize (HW (wents_reven z _ (wents_len wtq67 X))).
      unfold eqp in *. rewrite HW. apply (f_equal (fun t => t mod p)). unfold gdv, gd_d. cbn [nth]. rewrite wprod_map, rho67_map. reflexivity. }
    rewrite Ek.
    destruct (step_dgew_ok w z r2 v lines COMMIT cp 67 s rels se so core so_v ra (rc_val e) lam f1 f2 g d r gdv
                f0 f1' f2' f3 f4 f5 f6 f7 f8 f9 f10 f11 Ec Hf Hwf Hst Hrun Hgd Hleaf (Hdk _ _ Hd) Hr)
      as (rel & crel & fe & fo & Hrels & Hlo & Hfe & Hfo & Hst2).
    rewrite (pstep_two z r2 v lines cp _ _ _ _ _ _ _ _ Hrels Ec).
    split; [|intros _; eexists _, _; split; [exact Hlv | exact Hlo]].
    unfold linv_last. cbn [fst snd]. exists r, h', ra, (rc_val e), cpw, xbw, ybw, fe, fo. split; [reflexivity|].
    split; [unfold tstep, tabs; cbn [fst]; rewrite Hlv, Ec; exact Hh|].
    split; [exact Hfe|]. split; [exact Hfo|]. split; [exact Hst2|].
    split; [exact (run_keep _ _ _ _ _ _ _ _ _ _ Hrun) | split; [exact Hcp | split; [exact Hxb | exact Hyb]]].
  Qed.

  (** ** The 67 steps before the last, and the whole loop *)

  Theorem steps_ok X :
    mo = encode 8 X ->
    (forall n wn d b, (n < 67)%nat -> nth n main_loop (LOwn Unit Unit) = LShared wn d b ->
                      leaf_ok w z r2 v lines cp n) ->
    nth 1 (vwin v) [] = map ent_a (wents wtq1 X) -> own_leaf_a 1 wl1 k7162 ->
    nth 8 (vwin v) [] = map ent_a (wents wtq8 X) -> own_leaf_a 8 wl8 k11835 ->
    nth 18 (vwin v) [] = map ent_a (wents wtq18 X) -> own_leaf_a 18 wl18 k15925 ->
    nth 63 (vwin v) [] = map ent_a (wents wtq63 X) -> own_leaf_d 63 wl63 k20085 ->
    nth 65 (vwin v) [] = map ent_a (wents wtq65 X) -> own_leaf_d 65 wl65 k21783 ->
    forall n, (n < 67)%nat -> step_ok w z r2 v lines cp mo n.
  Proof.
    intros Hmo Hsh Hw1 Hl1 Hw8 Hl8 Hw18 Hl18 Hw63 Hl63 Hw65 Hl65 n Hn.
    destruct (nth n main_loop (LOwn Unit Unit)) as [wn d b | wn b] eqn:En.
    - exact (shared_step_ok w z r2 v lines cp mo n wn d b ltac:(lia) En (Hsh n wn d b Hn En)).
    - assert (Ho : existsb (Nat.eqb n) [1; 8; 18; 63; 65; 67]%nat = true).
      { pose proof (f_equal (fun l => nth n l false) main_loop_own) as Ho. cbn beta in Ho.
        rewrite (nth_indep _ false (is_own (LOwn Unit Unit))) in Ho by (rewrite length_map, length_main_loop; lia).
        rewrite map_nth, En in Ho. cbn [is_own] in Ho.
        rewrite (nth_indep _ false (existsb (Nat.eqb 0) [1; 8; 18; 63; 65; 67]%nat)) in Ho
          by (rewrite length_map, length_seq; lia).
        rewrite (map_nth (fun k => existsb (Nat.eqb k) [1; 8; 18; 63; 65; 67]%nat) (seq 0 68) 0%nat n) in Ho.
        rewrite seq_nth in Ho by lia. cbn [Nat.add] in Ho. exact (eq_sym Ho). }
      apply existsb_exists in Ho as (k & Hk & Hkn). apply Nat.eqb_eq in Hkn. subst k.
      cbn [In] in Hk. destruct Hk as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]].
      + exact (own_step_ok1 X Hmo Hw1 Hl1).
      + exact (own_step_ok8 X Hmo Hw8 Hl8).
      + exact (own_step_ok18 X Hmo Hw18 Hl18).
      + exact (own_step_ok63 X Hmo Hw63 Hl63).
      + exact (own_step_ok65 X Hmo Hw65 Hl65).
      + lia.
  Qed.

  Theorem loop_last X a S0 acc0 ht0 S :
    (forall n, (n < 67)%nat -> step_ok w z r2 v lines cp mo n) ->
    mo = encode 8 X -> nth 67 (vwin v) [] = map ent_a (wents wtq67 X) -> own_leaf_d 67 wl67 k23481 ->
    eval w (Take (Take Iden)) a = Some S0 -> linv z r2 v cp mo acc0 ht0 S0 ->
    eval w main_loop_last a = Some S ->
    linv_last (fold_left (pstep z r2 v lines cp) ksteps acc0) (fold_left (tstep w) ksteps ht0) S /\
    (forall n, (n < 68)%nat -> leaf_low w n).
  Proof.
    intros Hok Hmo Hw Hlk H0 Hinv0 H. rewrite (main_loop_fold w a S0 H0) in H.
    assert (Hm : main_loop = firstn 67 main_loop ++ [nth 67 main_loop (LOwn Unit Unit)]) by reflexivity.
    assert (Hk : ksteps = firstn 67 ksteps ++ [nth 67 ksteps (0%nat, KD)]).
    { rewrite <- firstn_snoc by (rewrite length_ksteps; lia).
      rewrite firstn_all2 by (rewrite length_ksteps; lia). reflexivity. }
    rewrite Hm, fold_left_app in H. cbn [fold_left] in H.
    destruct (fold_left (obind w) (firstn 67 main_loop) (Some S0)) as [S1|] eqn:E1; [|discriminate H].
    destruct (loop_upto w z r2 v lines cp mo 67 ltac:(lia) Hok S0 acc0 ht0 S1 Hinv0 E1) as [HI HL].
    rewrite Hk, !fold_left_app. cbn [fold_left]. rewrite nth_ksteps by lia.
    destruct (step67_ok X Hmo Hw Hlk _ _ _ _ HI H) as [Hl Hlow]. split; [exact Hl|].
    intros m Hm'. destruct (Nat.eq_dec m 67) as [->|]; [exact Hlow | apply HL; lia].
  Qed.
End Own.

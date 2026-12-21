(** * g_D of a step with windows (A8, box 5)

    Copied in spirit from groth16-bn254/theories/Main/WinStep.v (commit a0290b7).  Changed: BLS12-381's WIN
    ([pairing.py: win_factors]): env, then the windows ([Main/Windows.v]: [wcall_ok]), then PROD
    ([Main/WinProd.v]).

    WIN runs on the step's input (S, leaf), S the loop's state (((core, so), h), ((ra, rc), rest)) with rest
    = ((c_p, X_B), (Y_B, X)) and rc the run's z, .., z^11.  Its env is ((X, zs), c_p) at an addition, zs = (z,
    z^2, z^4, z^6, z^8, z^10) cut from rc.  [win1_ok]: step 1's g_D is within [GB] and its value in F_q is the
    product of its 8 windows' a(z) − z and c_p. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.Functions Generated.MainLoop Main.Steps Functions.Tighten Functions.Eval.
From BLS12381 Require Import Main.Windows Main.WinProd.
Import ListNotations.
Open Scope Z_scope.

(** ** env *)

(** z, z^2, z^4, z^6, z^8, z^10 from rc (z, .., z^11, a balanced tree of 11). *)
Definition zs_t (prc : list bool) : term :=
  Pair (Pair (Pair (at_path (prc ++ [false; false; false; false]) Iden) (at_path (prc ++ [false; false; false; true]) Iden))
             (at_path (prc ++ [false; true; false; false]) Iden))
       (Pair (Pair (at_path (prc ++ [false; true; true]) Iden) (at_path (prc ++ [true; false; false; true]) Iden))
             (at_path (prc ++ [true; true; false]) Iden)).

(** The path to rc in (S, leaf), and to X and c_p. *)
Definition p_rc : list bool := [false; true; false; true].
Definition p_X : list bool := [false; true; true; true; true].
Definition p_cp : list bool := [false; true; true; false; false].

Definition env_a : term := Pair (Pair (at_path p_X Iden) (zs_t p_rc)) (at_path p_cp Iden).

(** The step's input, with rc's 11 elements given. *)
Definition rc_val (e : list value) : value :=
  let g i := nth i e VUnit in
  VPair (VPair (VPair (VPair (g 0%nat) (g 1%nat)) (g 2%nat)) (VPair (VPair (g 3%nat) (g 4%nat)) (g 5%nat)))
        (VPair (VPair (VPair (g 6%nat) (g 7%nat)) (g 8%nat)) (VPair (g 9%nat) (g 10%nat))).

Definition zs_val (e : list value) : value :=
  let g i := nth i e VUnit in
  VPair (VPair (VPair (g 0%nat) (g 1%nat)) (g 3%nat)) (VPair (VPair (g 5%nat) (g 7%nat)) (g 9%nat)).

Lemma env_a_eval w core so h ra e cpw xbw ybw X leaf :
  eval w env_a (VPair (VPair (VPair (VPair core so) h) (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
  = Some (VPair (VPair (encode 8 X) (zs_val e)) cpw).
Proof. reflexivity. Qed.

(** ** Step 1's WIN *)

Definition win1_t : term := Eval cbv delta [n11814 body_of] beta iota in
  match body_of n11814 with Pair (Pair (Comp (Pair _ (Pair (Pair _ W) _)) _) _) _ => W | _ => Unit end.

Definition pxa : list bool := [false; false].
Definition pza : list bool := [false; true].

Definition wins1 : term :=
  Pair (Pair (Pair (wcall pxa pza [true; true; true; true; true] n7691) (wcall pxa pza [true; true; true; true; false] n8220))
             (Pair (wcall pxa pza [true; true; true; false; true] n8749) (wcall pxa pza [true; true; true; false; false] n9278)))
       (Pair (Pair (wcall pxa pza [true; true; false; true; true] n9807) (wcall pxa pza [true; true; false; true; false] n10336))
             (Pair (wcall pxa pza [true; true; false; false; true] n10865) (wcall pxa pza [true; true; false; false; false] n11394))).

Lemma win1_shape : win1_t = Comp env_a (Comp (Pair wins1 Iden) prod1_t).
Proof. reflexivity. Qed.

(** A window's value: a(z) − z for the entry the byte of X at q selects in tbl. *)
Definition wv (tbl : term) (q : list bool) (X : Z) (zv : list Z) : Z :=
  wval (ent (fst (tleaf6 8 tbl (wdig X q))) (snd (tleaf6 8 tbl (wdig X q)))) zv.

(** PROD's valuation at step 1: the 8 window values, z, .., z^10 at 8 to 13, c_p at 14. *)
Definition rho1 (X : Z) (zv : list Z) (cpv : Z) : nat -> Z :=
  fun i => nth i ([wv n7691 [true; true; true; true; true] X zv; wv n8220 [true; true; true; true; false] X zv;
                   wv n8749 [true; true; true; false; true] X zv; wv n9278 [true; true; true; false; false] X zv;
                   wv n9807 [true; true; false; true; true] X zv; wv n10336 [true; true; false; true; false] X zv;
                   wv n10865 [true; true; false; false; true] X zv; wv n11394 [true; true; false; false; false] X zv]
                  ++ zv ++ [cpv]) 0.

(** A window's result, read under PROD's valuation. *)
Lemma win_into rho i b vi r :
  rho i = vi -> matches (fun _ => vi) r (els [b] 0) -> matches rho r (AElem (fst b) (snd b) (PVar i)).
Proof.
  intros Hi Hr. eapply (matches_weaken _ _ (els [b] 0)); [exact Hr|].
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
  split; [lia|]. split; [lia|]. cbn [pden]. rewrite Hi. reflexivity.
Qed.

Theorem win1_ok w core so h ra e cpw xbw ybw X leaf zv cpv g :
  length zv = 6%nat ->
  matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
  matches (fun _ => cpv) cpw (els [GB] 0) ->
  eval w win1_t (VPair (VPair (VPair (VPair core so) h)
                              (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
    = Some g ->
  matches (fun i => nth i (gd_a 8 (rho1 X zv cpv)) 0) g (els [GB] 0).
Proof.
  intros Hz Hzs Hcp H.
  destruct zv as [|z1 [|z2 [|z4 [|z6 [|z8 [|z10 [|]]]]]]]; try discriminate Hz.
  rewrite win1_shape in H. cbn [eval] in H. rewrite env_a_eval in H.
  set (env := VPair (VPair (encode 8 X) (zs_val e)) cpw) in H.
  assert (Hx : get_path pxa env = Some (encode 8 X)) by reflexivity.
  assert (Hzz : get_path pza env = Some (zs_val e)) by reflexivity.
  unfold wins1 in H. cbn [eval] in H.
  repeat match type of H with
         | context [eval w (wcall ?px ?pz ?q ?tbl) env] =>
             let r := fresh "r" in let E := fresh "E" in
             destruct (eval w (wcall px pz q tbl) env) as [r|] eqn:E; cbn beta iota in H; [|discriminate H];
             apply (wcall_ok w px pz q tbl env X (zs_val e) [z1; z2; z4; z6; z8; z10] r Hx Hzz eq_refl ltac:(vm_compute; reflexivity) Hzs)
               in E
         end.
  cbn beta iota in H.
  refine (prod1_spec w (rho1 X [z1; z2; z4; z6; z8; z10] cpv) _ _ _ H).
  unfold prod_in_a. apply matches_pair_intro.
  - els_cbv. repeat apply matches_pair_intro.
    all: (eapply win_into; [reflexivity | eassumption]).
  - apply matches_pair_intro; [apply matches_pair_intro; [exact I |] |].
    + eapply matches_weaken; [exact Hzs|].
      cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
      repeat match goal with |- _ /\ _ => split end; try lia.
      all: cbn [pden]; unfold rho1; cbn [nth app Nat.sub]; reflexivity.
    + eapply matches_weaken; [exact Hcp|].
      cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
      repeat match goal with |- _ /\ _ => split end; try lia.
      cbn [pden]. unfold rho1. cbn [nth app]. reflexivity.
Qed.

(** ** The other steps with windows, by [win1_ok]'s proof

    Their windows and tables are read from the text by the same Python parse as step 1's (each [winN_shape] is
    checked by [reflexivity]).  At a doubling env = (X, zs). *)

Definition env_d : term := Pair (at_path p_X Iden) (zs_t p_rc).

Lemma env_d_eval w core so h ra e cpw xbw ybw X leaf :
  eval w env_d (VPair (VPair (VPair (VPair core so) h) (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
  = Some (VPair (encode 8 X) (zs_val e)).
Proof. reflexivity. Qed.

Definition pxd : list bool := [false].
Definition pzd : list bool := [true].

(** Each window of H through [wcall_ok]. *)
Ltac win_tac H env X e z1 z2 z4 z6 z8 z10 Hx Hzz Hzs :=
  repeat match type of H with
         | context [eval ?w (wcall ?px ?pz ?q ?tbl) env] =>
             let r := fresh "r" in let E := fresh "E" in
             destruct (eval w (wcall px pz q tbl) env) as [r|] eqn:E; cbn beta iota in H; [|discriminate H];
             apply (wcall_ok w px pz q tbl env X (zs_val e) [z1; z2; z4; z6; z8; z10] r Hx Hzz eq_refl
                      ltac:(vm_compute; reflexivity) Hzs) in E
         end;
  cbn beta iota in H.

Ltac zs_wk rho :=
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat];
  repeat match goal with |- _ /\ _ => split end; try lia;
  cbn [pden]; unfold rho; cbn [nth app Nat.sub]; reflexivity.

Ltac cp_wk rho :=
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok];
  repeat match goal with |- _ /\ _ => split end; try lia;
  cbn [pden]; unfold rho; cbn [nth app]; reflexivity.

(** ** Step 8's WIN (7 windows) *)

Definition win8_t : term := Eval cbv delta [n15906 body_of] beta iota in
  match body_of n15906 with Pair (Pair (Comp (Pair _ (Pair (Pair _ W) _)) _) _) _ => W | _ => Unit end.

Definition wins8 : term :=
  (Pair (Pair (Pair (wcall pxa pza [true; false; false; false; false] n12364) (wcall pxa pza [false; true; true; true; true] n12893)) (Pair (wcall pxa pza [false; true; true; true; false] n13422) (wcall pxa pza [false; true; true; false; true] n13951))) (Pair (Pair (wcall pxa pza [false; true; true; false; false] n14480) (wcall pxa pza [false; true; false; true; true] n15009)) (wcall pxa pza [false; true; false; true; false] n15538))).

Lemma win8_shape : win8_t = Comp env_a (Comp (Pair wins8 Iden) prod8_t).
Proof. reflexivity. Qed.

Definition rho8 (X : Z) (zv : list Z) (cpv : Z) : nat -> Z :=
  fun i => nth i ([wv n12364 [true; false; false; false; false] X zv; wv n12893 [false; true; true; true; true] X zv; wv n13422 [false; true; true; true; false] X zv; wv n13951 [false; true; true; false; true] X zv; wv n14480 [false; true; true; false; false] X zv; wv n15009 [false; true; false; true; true] X zv; wv n15538 [false; true; false; true; false] X zv; 0] ++ zv ++ [cpv]) 0.

Theorem win8_ok w core so h ra e cpw xbw ybw X leaf zv cpv g :
  length zv = 6%nat ->
  matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
  matches (fun _ => cpv) cpw (els [GB] 0) ->
  eval w win8_t (VPair (VPair (VPair (VPair core so) h)
                              (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
    = Some g ->
  matches (fun i => nth i (gd_a 7 (rho8 X zv cpv)) 0) g (els [GB] 0).
Proof.
  intros Hz Hzs Hcp H.
  destruct zv as [|z1 [|z2 [|z4 [|z6 [|z8 [|z10 [|]]]]]]]; try discriminate Hz.
  rewrite win8_shape in H. cbn [eval] in H. rewrite env_a_eval in H.
  set (env := VPair (VPair (encode 8 X) (zs_val e)) cpw) in H.
  assert (Hx : get_path pxa env = Some (encode 8 X)) by reflexivity.
  assert (Hzz : get_path pza env = Some (zs_val e)) by reflexivity.
  unfold wins8 in H. cbn [eval] in H.
  win_tac H env X e z1 z2 z4 z6 z8 z10 Hx Hzz Hzs.
  refine (prod8_spec w (rho8 X [z1; z2; z4; z6; z8; z10] cpv) _ _ _ H).
  unfold prod_in_a. apply matches_pair_intro.
  - els_cbv. repeat apply matches_pair_intro.
    all: (eapply win_into; [reflexivity | eassumption]).
  - apply matches_pair_intro; [apply matches_pair_intro; [exact I |] |].
    + eapply matches_weaken; [exact Hzs|]. zs_wk rho8.
    + eapply matches_weaken; [exact Hcp|]. cp_wk rho8.
Qed.

(** ** Step 18's WIN (7 windows) *)

Definition win18_t : term := Eval cbv delta [n19996 body_of] beta iota in
  match body_of n19996 with Pair (Pair (Comp (Pair _ (Pair (Pair _ W) _)) _) _) _ => W | _ => Unit end.

Definition wins18 : term :=
  (Pair (Pair (Pair (wcall pxa pza [true; false; true; true; true] n16454) (wcall pxa pza [true; false; true; true; false] n16983)) (Pair (wcall pxa pza [true; false; true; false; true] n17512) (wcall pxa pza [true; false; true; false; false] n18041))) (Pair (Pair (wcall pxa pza [true; false; false; true; true] n18570) (wcall pxa pza [true; false; false; true; false] n19099)) (wcall pxa pza [true; false; false; false; true] n19628))).

Lemma win18_shape : win18_t = Comp env_a (Comp (Pair wins18 Iden) prod18_t).
Proof. reflexivity. Qed.

Definition rho18 (X : Z) (zv : list Z) (cpv : Z) : nat -> Z :=
  fun i => nth i ([wv n16454 [true; false; true; true; true] X zv; wv n16983 [true; false; true; true; false] X zv; wv n17512 [true; false; true; false; true] X zv; wv n18041 [true; false; true; false; false] X zv; wv n18570 [true; false; false; true; true] X zv; wv n19099 [true; false; false; true; false] X zv; wv n19628 [true; false; false; false; true] X zv; 0] ++ zv ++ [cpv]) 0.

Theorem win18_ok w core so h ra e cpw xbw ybw X leaf zv cpv g :
  length zv = 6%nat ->
  matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
  matches (fun _ => cpv) cpw (els [GB] 0) ->
  eval w win18_t (VPair (VPair (VPair (VPair core so) h)
                              (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
    = Some g ->
  matches (fun i => nth i (gd_a 7 (rho18 X zv cpv)) 0) g (els [GB] 0).
Proof.
  intros Hz Hzs Hcp H.
  destruct zv as [|z1 [|z2 [|z4 [|z6 [|z8 [|z10 [|]]]]]]]; try discriminate Hz.
  rewrite win18_shape in H. cbn [eval] in H. rewrite env_a_eval in H.
  set (env := VPair (VPair (encode 8 X) (zs_val e)) cpw) in H.
  assert (Hx : get_path pxa env = Some (encode 8 X)) by reflexivity.
  assert (Hzz : get_path pza env = Some (zs_val e)) by reflexivity.
  unfold wins18 in H. cbn [eval] in H.
  win_tac H env X e z1 z2 z4 z6 z8 z10 Hx Hzz Hzs.
  refine (prod18_spec w (rho18 X [z1; z2; z4; z6; z8; z10] cpv) _ _ _ H).
  unfold prod_in_a. apply matches_pair_intro.
  - els_cbv. repeat apply matches_pair_intro.
    all: (eapply win_into; [reflexivity | eassumption]).
  - apply matches_pair_intro; [apply matches_pair_intro; [exact I |] |].
    + eapply matches_weaken; [exact Hzs|]. zs_wk rho18.
    + eapply matches_weaken; [exact Hcp|]. cp_wk rho18.
Qed.

(** ** Step 63's WIN (3 windows) *)

Definition win63_t : term := Eval cbv delta [n21780 body_of] beta iota in
  match body_of n21780 with Pair (Pair (Comp (Pair _ (Pair W _)) _) _) _ => W | _ => Unit end.

Definition wins63 : term :=
  (Pair (Pair (wcall pxd pzd [false; false; false; true; true] n20614) (wcall pxd pzd [false; false; false; true; false] n21143)) (wcall pxd pzd [false; false; false; false; true] n21672)).

Lemma win63_shape : win63_t = Comp env_d (Comp (Pair wins63 Iden) prod63_t).
Proof. reflexivity. Qed.

Definition rho63 (X : Z) (zv : list Z) : nat -> Z :=
  fun i => nth i ([wv n20614 [false; false; false; true; true] X zv; wv n21143 [false; false; false; true; false] X zv; wv n21672 [false; false; false; false; true] X zv; 0; 0; 0; 0; 0] ++ zv) 0.

Theorem win63_ok w core so h ra e cpw xbw ybw X leaf zv g :
  length zv = 6%nat ->
  matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
  eval w win63_t (VPair (VPair (VPair (VPair core so) h)
                              (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
    = Some g ->
  matches (fun i => nth i (gd_d 3 (rho63 X zv)) 0) g (els [GB] 0).
Proof.
  intros Hz Hzs H.
  destruct zv as [|z1 [|z2 [|z4 [|z6 [|z8 [|z10 [|]]]]]]]; try discriminate Hz.
  rewrite win63_shape in H. cbn [eval] in H. rewrite env_d_eval in H.
  set (env := VPair (encode 8 X) (zs_val e)) in H.
  assert (Hx : get_path pxd env = Some (encode 8 X)) by reflexivity.
  assert (Hzz : get_path pzd env = Some (zs_val e)) by reflexivity.
  unfold wins63 in H. cbn [eval] in H.
  win_tac H env X e z1 z2 z4 z6 z8 z10 Hx Hzz Hzs.
  refine (prod63_spec w (rho63 X [z1; z2; z4; z6; z8; z10]) _ _ _ H).
  unfold prod_in_d. apply matches_pair_intro.
  - els_cbv. repeat apply matches_pair_intro.
    all: (eapply win_into; [reflexivity | eassumption]).
  - apply matches_pair_intro; [exact I |].
    eapply matches_weaken; [exact Hzs|]. zs_wk rho63.
Qed.

(** ** Step 65's WIN (3 windows) *)

Definition win65_t : term := Eval cbv delta [n23478 body_of] beta iota in
  match body_of n23478 with Pair (Pair (Comp (Pair _ (Pair W _)) _) _) _ => W | _ => Unit end.

Definition wins65 : term :=
  (Pair (Pair (wcall pxd pzd [false; false; true; true; false] n22312) (wcall pxd pzd [false; false; true; false; true] n22841)) (wcall pxd pzd [false; false; true; false; false] n23370)).

Lemma win65_shape : win65_t = Comp env_d (Comp (Pair wins65 Iden) prod65_t).
Proof. reflexivity. Qed.

Definition rho65 (X : Z) (zv : list Z) : nat -> Z :=
  fun i => nth i ([wv n22312 [false; false; true; true; false] X zv; wv n22841 [false; false; true; false; true] X zv; wv n23370 [false; false; true; false; false] X zv; 0; 0; 0; 0; 0] ++ zv) 0.

Theorem win65_ok w core so h ra e cpw xbw ybw X leaf zv g :
  length zv = 6%nat ->
  matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
  eval w win65_t (VPair (VPair (VPair (VPair core so) h)
                              (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
    = Some g ->
  matches (fun i => nth i (gd_d 3 (rho65 X zv)) 0) g (els [GB] 0).
Proof.
  intros Hz Hzs H.
  destruct zv as [|z1 [|z2 [|z4 [|z6 [|z8 [|z10 [|]]]]]]]; try discriminate Hz.
  rewrite win65_shape in H. cbn [eval] in H. rewrite env_d_eval in H.
  set (env := VPair (encode 8 X) (zs_val e)) in H.
  assert (Hx : get_path pxd env = Some (encode 8 X)) by reflexivity.
  assert (Hzz : get_path pzd env = Some (zs_val e)) by reflexivity.
  unfold wins65 in H. cbn [eval] in H.
  win_tac H env X e z1 z2 z4 z6 z8 z10 Hx Hzz Hzs.
  refine (prod65_spec w (rho65 X [z1; z2; z4; z6; z8; z10]) _ _ _ H).
  unfold prod_in_d. apply matches_pair_intro.
  - els_cbv. repeat apply matches_pair_intro.
    all: (eapply win_into; [reflexivity | eassumption]).
  - apply matches_pair_intro; [exact I |].
    eapply matches_weaken; [exact Hzs|]. zs_wk rho65.
Qed.

(** ** Step 67's WIN (3 windows) *)

Definition win67_t : term := Eval cbv delta [n25176 body_of] beta iota in
  match body_of n25176 with Pair (Pair (Comp (Pair _ (Pair W _)) _) _) _ => W | _ => Unit end.

Definition wins67 : term :=
  (Pair (Pair (wcall pxd pzd [false; true; false; false; true] n24010) (wcall pxd pzd [false; true; false; false; false] n24539)) (wcall pxd pzd [false; false; true; true; true] n25068)).

Lemma win67_shape : win67_t = Comp env_d (Comp (Pair wins67 Iden) prod67_t).
Proof. reflexivity. Qed.

Definition rho67 (X : Z) (zv : list Z) : nat -> Z :=
  fun i => nth i ([wv n24010 [false; true; false; false; true] X zv; wv n24539 [false; true; false; false; false] X zv; wv n25068 [false; false; true; true; true] X zv; 0; 0; 0; 0; 0] ++ zv) 0.

Theorem win67_ok w core so h ra e cpw xbw ybw X leaf zv g :
  length zv = 6%nat ->
  matches (fun i => nth (i - 6) zv 0) (zs_val e) (els [KB; KB; KB; KB; KB; KB] 6) ->
  eval w win67_t (VPair (VPair (VPair (VPair core so) h)
                              (VPair (VPair ra (rc_val e)) (VPair (VPair cpw xbw) (VPair ybw (encode 8 X))))) leaf)
    = Some g ->
  matches (fun i => nth i (gd_d 3 (rho67 X zv)) 0) g (els [GB] 0).
Proof.
  intros Hz Hzs H.
  destruct zv as [|z1 [|z2 [|z4 [|z6 [|z8 [|z10 [|]]]]]]]; try discriminate Hz.
  rewrite win67_shape in H. cbn [eval] in H. rewrite env_d_eval in H.
  set (env := VPair (encode 8 X) (zs_val e)) in H.
  assert (Hx : get_path pxd env = Some (encode 8 X)) by reflexivity.
  assert (Hzz : get_path pzd env = Some (zs_val e)) by reflexivity.
  unfold wins67 in H. cbn [eval] in H.
  win_tac H env X e z1 z2 z4 z6 z8 z10 Hx Hzz Hzs.
  refine (prod67_spec w (rho67 X [z1; z2; z4; z6; z8; z10]) _ _ _ H).
  unfold prod_in_d. apply matches_pair_intro.
  - els_cbv. repeat apply matches_pair_intro.
    all: (eapply win_into; [reflexivity | eassumption]).
  - apply matches_pair_intro; [exact I |].
    eapply matches_weaken; [exact Hzs|]. zs_wk rho67.
Qed.


(** * The steps with windows: their bodies (A8, box 5)

    Copied in spirit from groth16-bn254/theories/Main/WinSteps.v (commit a0290b7).  Changed: BLS12-381's own
    bodies ([Main/Loop.v]: steps 1, 8, 18, additions with windows, [STEP_A]; 63, 65, committing doublings with
    windows, [STEP_DG]; 67, the last, [STEP_DGE]).

    Each body, on (S, leaf) with S the loop's state, computes g_D by its WIN ([Main/WinStep.v]), calls its step
    function on ((((core, so), (ra, rc)), leaf), args) with args ((X_B, Y_B), g_D) and δ's line constants d at
    an addition, (g_D, d) at a doubling, absorbs the leaf into the transcript ([Bodies.sha_leaf]) and keeps the
    run.  [bodyN]: a run that succeeds is these, as [Bodies.body_a] for the shared ones.  Written from the
    text by a Python parse of [Generated/MainLoop.v]; each is checked by [reflexivity]. *)

From Stdlib Require Import ZArith List.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From BLS12381 Require Import Generated.Functions Generated.MainLoop Main.Steps Main.Bodies Main.WinStep.
Import ListNotations.

(** Step 1. *)
Lemma body1_shape : body_of n11814 =
  Pair (Pair (Comp (Pair (Pair (Pair (Take (Take (Take Iden))) (Take (Drop (Take Iden)))) (Drop Iden))
                         (Pair (Pair (Pair (Take (Drop (Drop (Take (Drop Iden))))) (Take (Drop (Drop (Drop (Take Iden)))))) win1_t) k7162))
                   STEP_A) n11813) (Take (Drop Iden)).
Proof. reflexivity. Qed.

Lemma body1 w core so h ra rc cpw xbw ybw mo lam f1 f2 out :
  eval w (body_of n11814) (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some out ->
  exists g d r h',
    eval w win1_t (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some g /\
    eval w k7162 (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some d /\
    eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair (VPair (VPair xbw ybw) g) d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo)).
Proof.
  rewrite body1_shape. unfold sha_leaf, sha128, sha256, sha512. intros H.
  unfold state, rest in H. cbn [eval n11813 n11812 n11811] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto 10.
Qed.

(** Step 8. *)
Lemma body8_shape : body_of n15906 =
  Pair (Pair (Comp (Pair (Pair (Pair (Take (Take (Take Iden))) (Take (Drop (Take Iden)))) (Drop Iden))
                         (Pair (Pair (Pair (Take (Drop (Drop (Take (Drop Iden))))) (Take (Drop (Drop (Drop (Take Iden)))))) win8_t) k11835))
                   STEP_A) n15905) (Take (Drop Iden)).
Proof. reflexivity. Qed.

Lemma body8 w core so h ra rc cpw xbw ybw mo lam f1 f2 out :
  eval w (body_of n15906) (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some out ->
  exists g d r h',
    eval w win8_t (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some g /\
    eval w k11835 (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some d /\
    eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair (VPair (VPair xbw ybw) g) d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo)).
Proof.
  rewrite body8_shape. unfold sha_leaf, sha128, sha256, sha512. intros H.
  unfold state, rest in H. cbn [eval n15905 n15904 n15903] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto 10.
Qed.

(** Step 18. *)
Lemma body18_shape : body_of n19996 =
  Pair (Pair (Comp (Pair (Pair (Pair (Take (Take (Take Iden))) (Take (Drop (Take Iden)))) (Drop Iden))
                         (Pair (Pair (Pair (Take (Drop (Drop (Take (Drop Iden))))) (Take (Drop (Drop (Drop (Take Iden)))))) win18_t) k15925))
                   STEP_A) n19995) (Take (Drop Iden)).
Proof. reflexivity. Qed.

Lemma body18 w core so h ra rc cpw xbw ybw mo lam f1 f2 out :
  eval w (body_of n19996) (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some out ->
  exists g d r h',
    eval w win18_t (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some g /\
    eval w k15925 (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some d /\
    eval w STEP_A (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair (VPair (VPair xbw ybw) g) d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo)).
Proof.
  rewrite body18_shape. unfold sha_leaf, sha128, sha256, sha512. intros H.
  unfold state, rest in H. cbn [eval n19995 n19994 n19993] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto 10.
Qed.

(** Step 63. *)
Lemma body63_shape : body_of n21780 =
  Pair (Pair (Comp (Pair (Pair (Pair (Take (Take (Take Iden))) (Take (Drop (Take Iden)))) (Drop Iden))
                         (Pair win63_t k20085))
                   STEP_DG) n21779) (Take (Drop Iden)).
Proof. reflexivity. Qed.

Lemma body63 w core so h ra rc cpw xbw ybw mo lam f1 f2 out :
  eval w (body_of n21780) (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some out ->
  exists g d r h',
    eval w win63_t (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some g /\
    eval w k20085 (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some d /\
    eval w STEP_DG (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo)).
Proof.
  rewrite body63_shape. unfold sha_leaf, sha128, sha256, sha512. intros H.
  unfold state, rest in H. cbn [eval n21779 n21778 n21777] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto 10.
Qed.

(** Step 65. *)
Lemma body65_shape : body_of n23478 =
  Pair (Pair (Comp (Pair (Pair (Pair (Take (Take (Take Iden))) (Take (Drop (Take Iden)))) (Drop Iden))
                         (Pair win65_t k21783))
                   STEP_DG) n23477) (Take (Drop Iden)).
Proof. reflexivity. Qed.

Lemma body65 w core so h ra rc cpw xbw ybw mo lam f1 f2 out :
  eval w (body_of n23478) (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some out ->
  exists g d r h',
    eval w win65_t (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some g /\
    eval w k21783 (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some d /\
    eval w STEP_DG (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo)).
Proof.
  rewrite body65_shape. unfold sha_leaf, sha128, sha256, sha512. intros H.
  unfold state, rest in H. cbn [eval n23477 n23476 n23475] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto 10.
Qed.

(** Step 67. *)
Lemma body67_shape : body_of n25176 =
  Pair (Pair (Comp (Pair (Pair (Pair (Take (Take (Take Iden))) (Take (Drop (Take Iden)))) (Drop Iden))
                         (Pair win67_t k23481))
                   STEP_DGE) n25175) (Take (Drop Iden)).
Proof. reflexivity. Qed.

Lemma body67 w core so h ra rc cpw xbw ybw mo lam f1 f2 out :
  eval w (body_of n25176) (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some out ->
  exists g d r h',
    eval w win67_t (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some g /\
    eval w k23481 (VPair (state core so h ra rc (rest cpw xbw ybw mo)) (VPair lam (VPair f1 f2))) = Some d /\
    eval w STEP_DGE (VPair (VPair (VPair (VPair core so) (VPair ra rc)) (VPair lam (VPair f1 f2))) (VPair g d)) = Some r /\
    sha_leaf h lam f1 f2 = Some h' /\ out = VPair (VPair r h') (VPair (VPair ra rc) (rest cpw xbw ybw mo)).
Proof.
  rewrite body67_shape. unfold sha_leaf, sha128, sha256, sha512. intros H.
  unfold state, rest in H. cbn [eval n25175 n25174 n25173] in H. split_runs H.
  injection H as <-. cbn beta iota. eauto 10.
Qed.


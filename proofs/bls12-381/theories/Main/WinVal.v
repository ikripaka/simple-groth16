(** * The window factors' values are [Relations.step]'s (A8, box 5)

    [Relations.step] multiplies D by (reven a − w) for each window's a, in turn ([Bridge.wfold]); the program
    multiplies by g_D, the product of its windows' a(z) − z ([Main/WinStep.v]: [wv], [wprod]) and c_p at an
    addition.  [wval_reven]: a window's value is reven a − z at z, for the entry's values a in F_q and the
    powers z, z^2, z^4, .., z^10.  [wfold_gd]: [wfold] from D·c is D times the product times c, the hypothesis
    of [Bridge.stepa_step] and [stepdg_step] (D-A-16). *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing Setoid Morphisms.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Pairing.Relations Pairing.Bridge.
From BLS12381 Require Import Functions.Eval Main.Windows Main.WinProd.
Import ListNotations.
Open Scope Z_scope.

(** z, z^2, z^4, z^6, z^8, z^10, as the run gives them ([run_commit]'s 1st, 2nd, 4th, .. 10th). *)
Definition zvals (z : Z) : list Z := map (zpow z) [1; 2; 4; 6; 8; 10]%nat.

(** An entry's values in F_q: a's 6 coefficients. *)
Definition ent_a (e : list (Z * Z)) : list Z := map (fun p => fe2 (fst p) (snd p)) e.

(** Outside the section: there [Zp]'s ring would shadow Z's. *)
Lemma fold_left_mul_start ws a : fold_left Z.mul ws a = a * fold_left Z.mul ws 1.
Proof. revert a; induction ws as [|w ws IH]; intros a; cbn [fold_left]; [ring|]. rewrite IH, (IH (1 * w)). ring. Qed.

Section Vals.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma wval_reven z e :
    length e = 6%nat ->
    eqp (wval e (zvals z)) (rsub (num_ring z) (reven (num_ring z) (ent_a e)) (rX (num_ring z))).
  Proof.
    intros He. do 6 (destruct e as [|? e]; [discriminate He|]). destruct e; [|discriminate He].
    unfold wval, az_spec, azv, zvals, ent_a. cbn [map app nth zpow num_ring rsub reven rX peval fold_right].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  (** [wfold] multiplies its start by each factor. *)
  Lemma wfold_mul z wins ws : Forall2 (fun a wv => eqp wv (rsub (num_ring z) (reven (num_ring z) a) (rX (num_ring z)))) wins ws ->
    forall x, eqp (wfold z wins x) (x * fold_left Z.mul ws 1).
  Proof.
    induction 1 as [|a wv wins ws Ha _ IH]; intros x; unfold wfold in *; cbn [fold_left].
    - ring.
    - rewrite IH, (fold_left_mul_start ws (1 * wv)).
      change (rmul (num_ring z) x (rsub (num_ring z) (reven (num_ring z) a) (rX (num_ring z))))
        with ((x * rsub (num_ring z) (reven (num_ring z) a) (rX (num_ring z))) mod p).
      rewrite mod_eqp, <- Ha. ring.
  Qed.

  (** The hypothesis of [stepa_step] (c = c_p) and of [stepdg_step] (c = D): g_D is the product times c. *)
  Lemma wfold_gd z wins ws D0 c :
    Forall2 (fun a wv => eqp wv (rsub (num_ring z) (reven (num_ring z) a) (rX (num_ring z)))) wins ws ->
    eqp (wfold z wins (rmul (num_ring z) D0 c)) (D0 * c * fold_left Z.mul ws 1).
  Proof. intros H. rewrite (wfold_mul z wins ws H). cbn [num_ring rmul]. rewrite mod_eqp. reflexivity. Qed.
End Vals.

(** [WinStep.wprod] is the product of the window values. *)
Lemma fold_left_mul_map (rho : nat -> Z) l : forall a,
  fold_left (fun acc i => acc * rho i) l a = fold_left Z.mul (map rho l) a.
Proof. induction l as [|i l IH]; intros a; cbn [fold_left map]; [reflexivity | apply IH]. Qed.

Lemma wprod_map n rho : wprod n rho = fold_left Z.mul (map rho (seq 0 n)) 1.
Proof. unfold wprod. apply fold_left_mul_map. Qed.

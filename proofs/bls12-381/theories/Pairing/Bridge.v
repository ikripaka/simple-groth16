(** * The step functions are steps of [relations]' loop (A8, level 1 to the spec)

    Copied from groth16-bn254/theories/Pairing/Bridge.v (commit a0290b7).  Changed: BLS12-381's state (D alone,
    no N), run values ([RUN_ANY] = ζ, −xP z^2, xC z^2, xC z^2 ζ, yP z^3, yC z^3, r2; [RUN_COMMIT] = z .. z^11), the
    committed f of 12 coefficients, M-type lines times w^3.

    [STEP_D__spec] and the others give each step function's outputs as polynomials in its inputs' field elements
    ([stepd_spec], [stepdc_spec], ...).  Here they meet the spec: when the inputs are the loop's values at z (the
    state of [Relations.step], the run values, λ, f, the line constants), the outputs are the next state of
    [Relations.step] over [num_ring z], with the step's new relations added to the Horner sums se and so.  The
    loop's induction (box 4) composes these.  The valuations ([stepd_val], ...) list the inputs in the step
    functions' order, as the specs number their variables. *)

From Stdlib Require Import ZArith List Ring ZArithRing Setoid Morphisms.
From BLS12381 Require Import Base.Params Base.Zp Pairing.Relations Functions.StepD Functions.StepA Functions.StepDG.
Import ListNotations.
Open Scope Z_scope.

Lemma mod_eqp a : eqp (a mod p) a.
Proof. unfold eqp. apply Z.mod_mod. exact p_nz. Qed.

(** ** The run values at z *)

(** z^n. *)
Fixpoint zpow (z : Z) (n : nat) : Z := match n with O => 1 | S n' => zpow z n' * z end.

(** [RUN_ANY]: ζ = z^6 − 1, −xP z^2, xC z^2, xC z^2 ζ, yP z^3, yC z^3, r2. *)
Definition run_any (z r2 : Z) (P C : Z * Z) : list Z :=
  let z2 := z * z in let z3 := z2 * z in let zeta := z3 * z3 - 1 in
  [zeta; - fst P * z2; fst C * z2; fst C * z2 * zeta; snd P * z3; snd C * z3; r2].

(** [RUN_COMMIT]: z, z^2, .., z^11. *)
Definition run_commit (z : Z) : list Z := map (zpow z) (seq 1 11).

(** The 4 line constants of a step, as the program reads them: c3 then c4, each (c0, c1). *)
Definition line_words (line : fp2 * fp2) : list Z :=
  [fst (fst line); snd (fst line); fst (snd line); snd (snd line)].

(** ** The valuations: each step function's inputs, at z *)

(** [STEP_D_]: (D, se, x, y), [RUN_ANY], λ, d. *)
Definition stepd_val (z r2 se : Z) (s : lstate (num_ring z)) (v : values) (lines : list (fp2 * fp2)) (i : nat)
    : nat -> Z :=
  fun j => nth j ([lD _ s; se; lx _ s; ly _ s] ++ run_any z r2 (vP v) (vC v)
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))]
                  ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.

(** [STEP_D]: (D, se, x, y), so, [RUN_ANY], [RUN_COMMIT], λ, f, d. *)
Definition stepdc_val (z r2 se so : Z) (s : lstate (num_ring z)) (v : values) (lines : list (fp2 * fp2))
    (i : nat) : nat -> Z :=
  fun j => nth j ([lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r2 (vP v) (vC v) ++ run_commit z
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))] ++ nth i (vf v) []
                  ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.

(** An F_p2 element at z: c0 + c1 ζ. *)
Definition at_z (z : Z) (a : fp2) : Z := let z3 := z * z * z in fst a + snd a * (z3 * z3 - 1).

(** [STEP_A]: as [STEP_D], with (xB, yB, g_D) before d. *)
Definition stepa_val (z r2 se so gd : Z) (s : lstate (num_ring z)) (v : values) (lines : list (fp2 * fp2))
    (i : nat) : nat -> Z :=
  fun j => nth j ([lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r2 (vP v) (vC v) ++ run_commit z
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))] ++ nth i (vf v) []
                  ++ [at_z z (fst (vB v)); at_z z (snd (vB v)); gd]
                  ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.

(** [STEP_DG], [STEP_DGE]: as [STEP_D], with g_D before d. *)
Definition stepdg_val (z r2 se so gd : Z) (s : lstate (num_ring z)) (v : values) (lines : list (fp2 * fp2))
    (i : nat) : nat -> Z :=
  fun j => nth j ([lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r2 (vP v) (vC v) ++ run_commit z
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))] ++ nth i (vf v) []
                  ++ [gd] ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.

(** [Relations.step]'s product over a step's window factors, from D0: D0 (a_1(z) − z) .. (a_n(z) − z). *)
Definition wfold (z : Z) (wins : list (list Z)) (D0 : Z) : Z :=
  fold_left (fun D a => rmul (num_ring z) D (rsub (num_ring z) (reven (num_ring z) a) (rX (num_ring z)))) wins D0.

(** ** The bridge *)

Section Bridge.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Ltac bridge_ring :=
    repeat (first [apply Forall2_nil | apply Forall2_cons]);
    unfold stepd_val, stepdc_val, stepa_val, stepdg_val, at_z, stepdg_spec, stepdge_spec, stepdg_core, fe_at,
      fo_at, run_any, run_commit, line_words, phi, line, U, X2, X3, fz_at, peval;
    cbn [stepd_spec stepdc_spec stepa_spec nth app rconj_full Z.opp num_ring radd rsub rmul rk rX reven rfull fold_right map seq zpow fst snd
         Nat.add];
    repeat setoid_rewrite mod_eqp.

  (** [STEP_D_]: a doubling step that commits nothing and has no window factors. *)
  Lemma stepd_step z r2 v lines commit cp i s rels se :
    nth i commit false = false -> nth i (vwin v) [] = [] ->
    let st := step (num_ring z) v lines commit cp (s, rels) (i, KD) in
    exists rel, snd st = rels ++ [rel] /\
      Forall2 eqp (stepd_spec (stepd_val z r2 se s v lines i))
                  [lD _ (fst st); se * r2 + rel; lx _ (fst st); ly _ (fst st)].
  Proof.
    intros Hc Hw. cbv zeta. unfold step. cbv beta iota zeta. rewrite Hc, Hw. cbn [fold_left fst snd].
    eexists. split; [reflexivity|]. bridge_ring. all: ring.
  Qed.

  (** [STEP_D]: a doubling step that commits f (12 coefficients), no window factors. *)
  Lemma stepdc_step z r2 v lines commit cp i s rels se so f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth i commit false = true -> nth i (vwin v) [] = [] ->
    nth i (vf v) [] = [f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    let st := step (num_ring z) v lines commit cp (s, rels) (i, KD) in
    exists rel crel, snd st = rels ++ [rel; crel] /\
      Forall2 eqp (stepdc_spec (stepdc_val z r2 se so s v lines i))
                  [lD _ (fst st); se * r2 + rel; lx _ (fst st); ly _ (fst st); so * r2 + crel].
  Proof.
    intros Hc Hw Hf. cbv zeta. unfold step, stepdc_val. cbv beta iota zeta. rewrite Hc, Hw, Hf.
    cbn [fold_left fst snd].
    do 2 eexists. split; [reflexivity|]. bridge_ring. all: ring.
  Qed.

  (** [STEP_A]: an addition step; g_D is c'^-1's factor cp times the step's window factors. *)
  Lemma stepa_step z r2 v lines commit cp i s rels se so gd f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth i commit false = true ->
    nth i (vf v) [] = [f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    eqp (wfold z (nth i (vwin v) []) (rmul (num_ring z) (lD _ s) cp)) (lD _ s * gd) ->
    let st := step (num_ring z) v lines commit cp (s, rels) (i, KA) in
    exists rel crel, snd st = rels ++ [rel; crel] /\
      Forall2 eqp (stepa_spec (stepa_val z r2 se so gd s v lines i))
                  [lD _ (fst st); se * r2 + rel; lx _ (fst st); ly _ (fst st); so * r2 + crel].
  Proof.
    intros Hc Hf Hg. cbv zeta. unfold step, stepa_val. cbv beta iota zeta. rewrite Hc, Hf.
    match goal with |- context [fold_left ?f ?w ?d] => set (G := fold_left f w d) in * end.
    assert (HG : eqp G (lD _ s * gd)) by exact Hg. clearbody G. clear Hg.
    cbn [fst snd]. do 2 eexists. split; [reflexivity|]. bridge_ring. all: try setoid_rewrite HG; ring.
  Qed.

  (** [STEP_DG]: a committing doubling; g_D is the step's window factors' product. *)
  Lemma stepdg_step z r2 v lines commit cp i s rels se so gd f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth i commit false = true ->
    nth i (vf v) [] = [f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    eqp (wfold z (nth i (vwin v) []) (rmul (num_ring z) (lD _ s) (lD _ s))) (lD _ s * lD _ s * gd) ->
    let st := step (num_ring z) v lines commit cp (s, rels) (i, KD) in
    exists rel crel, snd st = rels ++ [rel; crel] /\
      Forall2 eqp (stepdg_spec (stepdg_val z r2 se so gd s v lines i))
                  [lD _ (fst st); se * r2 + rel; lx _ (fst st); ly _ (fst st); so * r2 + crel].
  Proof.
    intros Hc Hf Hg. cbv zeta. unfold step, stepdg_val. cbv beta iota zeta. rewrite Hc, Hf.
    match goal with |- context [fold_left ?f ?w ?d] => set (G := fold_left f w d) in * end.
    assert (HG : eqp G (lD _ s * lD _ s * gd)) by exact Hg. clearbody G. clear Hg.
    cbn [fst snd]. do 2 eexists. split; [reflexivity|]. bridge_ring. all: try setoid_rewrite HG; ring.
  Qed.

  (** [STEP_DGE], the last step: fe + fo is f(z), the new D, and fe − fo is f(−z), the conjugate the end
      relation reads ([rconj_full] of the last committed value). *)
  Lemma stepdge_step z r2 v lines commit cp i s rels se so gd f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 :
    nth i commit false = true ->
    nth i (vf v) [] = [f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; f10; f11] ->
    eqp (wfold z (nth i (vwin v) []) (rmul (num_ring z) (lD _ s) (lD _ s))) (lD _ s * lD _ s * gd) ->
    let st := step (num_ring z) v lines commit cp (s, rels) (i, KD) in
    let o := stepdge_spec (stepdg_val z r2 se so gd s v lines i) in
    exists rel crel, snd st = rels ++ [rel; crel] /\
      Forall2 eqp [nth 0 o 0 + nth 1 o 0; nth 0 o 0 - nth 1 o 0; nth 2 o 0; nth 3 o 0; nth 4 o 0; nth 5 o 0]
                  [lD _ (fst st); rconj_full (num_ring z) (lfl _ (fst st)); se * r2 + rel; lx _ (fst st);
                   ly _ (fst st); so * r2 + crel].
  Proof.
    intros Hc Hf Hg. cbv zeta. unfold step, stepdg_val. cbv beta iota zeta. rewrite Hc, Hf.
    match goal with |- context [fold_left ?f ?w ?d] => set (G := fold_left f w d) in * end.
    assert (HG : eqp G (lD _ s * lD _ s * gd)) by exact Hg. clearbody G. clear Hg.
    cbn [fst snd lfl lD]. do 2 eexists. split; [reflexivity|]. bridge_ring. all: try setoid_rewrite HG; ring.
  Qed.
End Bridge.

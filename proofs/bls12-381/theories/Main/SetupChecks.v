(** * [main]'s setup: the on-curve checks (A9, box 2)

    Copied from groth16-bn254/theories/Main/SetupChecks.v (commit a0290b7).  Changed: the curve equations are
    [Base/OnCurve.v]'s (b = 4, b' = 4ξ); the checks are [BZero] blocks of track A's IR ([Cert/IR.v], D-A-25), read
    by [afacts] on [setup_rest] (BN254: [decompile_ck] on the core's last layer).

    [setup_rest] checks −A, C on E and B on E' ([pairing.py: PairingCheck.on_curve]: [Fp.zero_check] of y^2 − x^3
    − 4, and of B's two parts against 4(1 + u)), on the input's elements (rho 3 .. 10).  [ck_facts]: the 4
    equations, by [afacts] on [y1_in]; [setup_on_curve]: a run of [main_setup] that succeeds has −A, C on E and B
    on E'; [main_on_curve]: the same on main's input words. *)

From Stdlib Require Import List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Base.OnCurve Arith.Constants Arith.Blocks Cert.IR.
From BLS12381 Require Import Pairing.Bridge Generated.MainSetup Generated.IRSetup Main.Setup Main.Start.
Import ListNotations. Open Scope Z_scope.

(* No type annotation here: with [: list (pexpr * pexpr)] this definition takes 197 s, without it 3.6 s. *)
Definition ck_facts := Eval vm_compute in
  match afacts ir_setup_rest y1_in with Some (_, F) => F | None => [] end.

Lemma ck_facts_eq : option_map snd (afacts ir_setup_rest y1_in) = Some ck_facts.
Proof. vm_compute. reflexivity. Qed.

Lemma ck_facts_len : length ck_facts = 4%nat.
Proof. reflexivity. Qed.

(** A run of [main_setup] that succeeds has checked the 4 facts. *)
Theorem setup_checks_spec rho w xs xpa RW ZW s0 :
  matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  eval w main_setup (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
  Forall (fact_ok rho) ck_facts.
Proof.
  intros Hm HR HZ H0 H1 H2 Hs.
  destruct (setup_rest_run rho w xs xpa RW ZW s0 Hm HR HZ H0 H1 H2 Hs) as (y1 & out & h & Hr & Hin & _ & _).
  rewrite <- ir_rest_ok in Hr. pose proof ck_facts_eq as E.
  destruct (afacts ir_setup_rest y1_in) as [[R F]|] eqn:E'; cbn [option_map snd] in E; [|discriminate E].
  injection E as <-. exact (proj2 (afacts_sound rho w _ _ _ _ _ _ E' Hin Hr)).
Qed.

Section OnCurve.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma eqp_zero_diff a b e : eqp e (a - b) -> eqp e 0 -> eqp a b.
  Proof. intros H1 H2. transitivity ((a - b) + b); [ring|]. rewrite <- H1, H2. ring. Qed.

  (** A run of [main_setup] that succeeds has −A, C on E and B on E' (the input's elements, rho 3 .. 10). *)
  Theorem setup_on_curve rho w xs xpa RW ZW s0 :
    matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
    rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
    eval w main_setup (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
    on_g1 (rho 3%nat) (rho 4%nat) /\ on_g2 (rho 5%nat, rho 6%nat) (rho 7%nat, rho 8%nat) /\
    on_g1 (rho 9%nat) (rho 10%nat).
  Proof.
    intros Hm HR HZ H0 H1 H2 Hs.
    pose proof (setup_checks_spec rho w xs xpa RW ZW s0 Hm HR HZ H0 H1 H2 Hs) as HF. unfold ck_facts in HF.
    repeat rewrite Forall_cons_iff in HF. destruct HF as (F1 & F2 & F3 & F4 & _).
    unfold fact_ok in F1, F2, F3, F4. cbn [fst snd] in F1, F2, F3, F4. change q with p in F1, F2, F3, F4.
        unfold on_g1, on_g2, f2mul, TWIST_B. cbv [fst snd].
    split; [|split; [split|]].
    all: repeat setoid_rewrite mod_eqp.
    all: first [ refine (eqp_zero_diff _ _ _ _ F1); cbn [pden]; ring
               | refine (eqp_zero_diff _ _ _ _ F2); cbn [pden]; ring
               | refine (eqp_zero_diff _ _ _ _ F3); cbn [pden]; ring
               | refine (eqp_zero_diff _ _ _ _ F4); cbn [pden]; ring ].
  Qed.
End OnCurve.

(** The same on main's input words ([Start.input_of]): the points are the elements' values [rho_of E RW ZW i]. *)
Corollary main_on_curve E X RW ZW w s0 :
  elems_ok E -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  eval w main_setup (input_of E X RW ZW) = Some s0 ->
  let rho := rho_of E RW ZW in
  on_g1 (rho 3%nat) (rho 4%nat) /\ on_g2 (rho 5%nat, rho 6%nat) (rho 7%nat, rho 8%nat) /\
  on_g1 (rho 9%nat) (rho 10%nat).
Proof.
  intros HE HR HZ Hs rho.
  exact (setup_on_curve rho w _ _ RW ZW s0 (input_matches E RW ZW HE) HR HZ eq_refl eq_refl eq_refl Hs).
Qed.

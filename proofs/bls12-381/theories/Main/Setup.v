(** * [main]'s setup: its part before the loop, through the checker (A9, box 1)

    Copied in spirit from groth16-bn254/theories/Main/Setup.v (commit a0290b7).  Changed: BLS12-381's setup
    ([pairing.py: PairingCheck.setup]) and track A's IR written by [tools/ir2rocq.py] (D-A-11) in place of BN254's
    [decompile]; the first layer by hand; τ's [AZ] call and the END values opaque (D-A-23); the zero checks are [BZero] (D-A-25).

    [main_setup] is [main]'s part before the loop (path 2111121111, [simpl2rocq.py --sub]; the loop runs on
    (its output, (r, z)), so the loop's state S0 is its output's first part).  On its input (the public input's
    word xs, then ((the points, a_c), (r, z))) it is [seq (topz checks) (with_h out h)]: [setup_topz] checks
    that each element's second word is below 2^128; [setup_l1] pushes z, r (each word times 1, [ndot]) and r2
    (r's low 128 bits); [setup_rest] is the rest of the chain, which ends in ((start, run), END); [setup_h] the
    transcript's start; [setup_rep] repacks them into (((start, h), run), END).

    [setup_spec]: a run of [main_setup] that succeeds, on an input whose element words are below 2^256 (any
    valuation rho with the elements' values at 3 .. 16, z, r, r2 at 0 .. 2), ends in (((start, h), run), END)
    with (start, run) matching [sr_out], the checker's output: bounds and field expressions in rho. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds Functions.Tighten.
From BLS12381 Require Import Generated.Functions Generated.MainSetup Generated.IRSetup Generated.IRSetup1.
From BLS12381 Require Import Main.Bodies.
Import ListNotations.
Open Scope Z_scope.

(** ** The setup's parts *)

Definition child (i : nat) (t : term) : term :=
  match i, t with
  | 1%nat, Comp a _ | 2%nat, Comp _ a | 1%nat, Pair a _ | 2%nat, Pair _ a | 1%nat, Case a _ | 2%nat, Case _ a
  | 1%nat, Take a | 1%nat, Drop a | 1%nat, InjL a | 1%nat, InjR a => a
  | _, _ => Unit
  end.
Definition sub_at (p : list nat) (t : term) : term := fold_left (fun t i => child i t) p t.

Definition setup_topz : term := Eval cbv [sub_at child fold_left main_setup] in sub_at [1; 1; 1]%nat main_setup.
Definition setup_l1 : term := Eval cbv [sub_at child fold_left main_setup] in sub_at [1; 2; 1; 1; 1]%nat main_setup.
Definition setup_rest : term := Eval cbv [sub_at child fold_left main_setup] in sub_at [1; 2; 1; 1; 2]%nat main_setup.
Definition setup_h : term := Eval cbv [sub_at child fold_left main_setup] in sub_at [1; 2; 1; 2]%nat main_setup.
Definition setup_rep : term := Eval cbv [sub_at child fold_left main_setup] in sub_at [1; 2; 2]%nat main_setup.

Lemma main_setup_shape :
  main_setup = Comp (Pair (Comp setup_topz Unit) (Comp (Pair (Comp setup_l1 setup_rest) setup_h) setup_rep)) (Drop Iden).
Proof. reflexivity. Qed.

Lemma setup_split w x s0 : eval w main_setup x = Some s0 ->
  exists t y1 out h, eval w setup_topz x = Some t /\ eval w setup_l1 x = Some y1 /\ eval w setup_rest y1 = Some out /\
    eval w setup_h x = Some h /\ eval w setup_rep (VPair out h) = Some s0.
Proof.
  rewrite main_setup_shape. intros H. cbn [eval] in H.
  destruct (eval w setup_topz x) as [t|] eqn:E1; [|discriminate H]. cbn [eval] in H.
  destruct (eval w setup_l1 x) as [y1|] eqn:E2; [|discriminate H].
  destruct (eval w setup_rest y1) as [out|] eqn:E3; [|discriminate H].
  destruct (eval w setup_h x) as [h|] eqn:E4; [|discriminate H].
  destruct (eval w setup_rep (VPair out h)) as [s|] eqn:E5; [|discriminate H].
  cbn [eval] in H. injection H as <-. exists t, y1, out, h. auto.
Qed.

Lemma ir_rest_ok : compile ir_setup_rest = setup_rest.
Proof. reflexivity. Qed.
Lemma ir_l1_ok : compile ir_setup_l1 = setup_l1.
Proof. reflexivity. Qed.

(** ** The first layer: z, r and r2 from the words of (r, z) *)

(** A word times 1 ([Fp.normalize] of [Fp.from_word]): the element (W, 0). *)
Definition ndot : dotp := Eval cbv [ir_setup_l1] in
  match ir_setup_l1 with
  | BPair (BPair (BPair (BComp _ (BDot d)) _) _) _ => d
  | _ => {| dterms := []; doff := (0, 0, 0, 0); dz := None; dfold := false |}
  end.
Definition word_in : aval := AElem WORD_MAX 0 (PVar 0).
Definition zout : aval := Eval vm_compute in match dcheck word_in ndot with Some a => a | None => AUnit end.
Lemma zcheck : acheck (BDot ndot) word_in = Some zout.
Proof. vm_compute. reflexivity. Qed.
Definition zb0 : Z := Eval vm_compute in match zout with AElem b0 _ _ => b0 | _ => 0 end.
Definition zb1 : Z := Eval vm_compute in match zout with AElem _ b1 _ => b1 | _ => 0 end.
Definition zf : pexpr := Eval vm_compute in match zout with AElem _ _ f => f | _ => PConst 0 end.
Lemma zout_eq : zout = AElem zb0 zb1 zf.
Proof. reflexivity. Qed.

(** The value of a word W as the setup reads it (z, r). *)
Definition wval (W : Z) : Z := pden (fun _ => fe2 W 0) zf.

Lemma l1_eval w xs xpa RW ZW y1 :
  eval w setup_l1 (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some y1 ->
  exists zv rv, eval w (compile (BDot ndot)) (elem ZW 0) = Some zv /\ eval w (compile (BDot ndot)) (elem RW 0) = Some rv /\
    y1 = VPair (VPair (VPair zv rv) (VPair (VPair (encode 7 0) (encode 7 RW)) (encode 8 0)))
               (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))).
Proof.
  rewrite <- ir_l1_ok. intros H. unfold ir_setup_l1 in H. cbn [compile at_path] in H.
  rewrite (encode_S 7 RW) in H. cbn [eval k3886 k3992] in H.
  destruct (eval w (dot_t _) (VPair (encode 8 ZW) (encode 8 0))) as [zv|] eqn:Ez; [|discriminate H].
  destruct (eval w (dot_t _) (VPair (VPair (encode 7 (RW / modulus 7)) (encode 7 RW)) (encode 8 0))) as [rv|] eqn:Er;
    [|discriminate H].
  injection H as <-. rewrite <- (encode_S 7 RW) in Er |- *. exists zv, rv. split; [exact Ez|]. split; [exact Er|].
  reflexivity.
Qed.

(** ** The input: the elements' words below 2^256, then below 2^128 by [setup_topz]'s checks *)

Definition WW : Z * Z := (WORD_MAX, WORD_MAX).
(** The points (8 elements, at 3 .. 10) and a_c (6, at 11 .. 16). *)
Definition setup_raw : aval := APair (els (repeat WW 8) 3) (APair (els (repeat WW 4) 11) (els (repeat WW 2) 15)).
Definition setup_tight : aval := APair (els (repeat UB 8) 3) (APair (els (repeat UB 4) 11) (els (repeat UB 2) 15)).

Lemma setup_tighten rho w xs xpa rz t :
  matches rho xpa setup_raw -> eval w setup_topz (VPair xs (VPair xpa rz)) = Some t -> matches rho xpa setup_tight.
Proof.
  intros Hm He. unfold setup_topz in He.
  repeat match goal with Hp : eval _ (Pair _ _) _ = Some _ |- _ => apply eval_pair_some in Hp as ([? ?] & [? ?]) end.
  unfold setup_raw, WW in Hm. els_cbv_in Hm. destr_matches. topz_facts.
  unfold setup_tight. els_cbv. rebuild.
Qed.

(** ** The rest of the chain, through the checker *)

Definition y1_in : aval :=
  APair (APair (APair (AElem zb0 zb1 (PVar 0)) (AElem zb0 zb1 (PVar 1))) (AElem (fst R2B) (snd R2B) (PVar 2)))
        (APair AAny (APair setup_tight AAny)).
(* No type annotation: with [: aval] the definition took 35 s, without it a few (D-A-25). *)
Definition rest_out := Eval vm_compute in match acheck ir_setup_rest y1_in with Some R => R | None => AUnit end.
Lemma rest_check : acheck ir_setup_rest y1_in = Some rest_out.
Proof. vm_compute. reflexivity. Qed.
Definition sr_out : aval := Eval vm_compute in match rest_out with APair a _ => a | _ => AUnit end.
Lemma rest_out_eq : rest_out = APair sr_out AAny.
Proof. vm_compute. reflexivity. Qed.

Lemma word_matches W : 0 <= W < 2 ^ 256 -> matches (fun _ => fe2 W 0) (elem W 0) word_in.
Proof.
  intros HW. cbn [matches]. unfold melem, word_in, WORD_MAX. exists W, 0. split; [reflexivity|].
  repeat split; try lia. cbn [pden]. unfold fe2. rewrite Z.mod_mod by (vm_compute; congruence). reflexivity.
Qed.

Lemma word_at w rho W i : 0 <= W < 2 ^ 256 -> rho i = wval W ->
  forall v, eval w (compile (BDot ndot)) (elem W 0) = Some v -> matches rho v (AElem zb0 zb1 (PVar i)).
Proof.
  intros HW Hr v Ev. pose proof (acheck_sound _ w _ _ _ _ _ zcheck (word_matches W HW) Ev) as H.
  rewrite zout_eq in H. eapply matches_weaken; [exact H|]. cbn [weaken_ok pden].
  split; [lia|]. split; [lia|]. rewrite Hr. reflexivity.
Qed.

Lemma r2_matches rho RW : 0 <= RW < 2 ^ 256 -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  matches rho (VPair (VPair (encode 7 0) (encode 7 RW)) (encode 8 0)) (AElem (fst R2B) (snd R2B) (PVar 2)).
Proof.
  intros HW Hr. cbn [matches]. unfold melem. exists (RW mod 2 ^ 128), 0.
  assert (E : VPair (encode 7 0) (encode 7 RW) = encode 8 (RW mod 2 ^ 128)).
  { rewrite (encode_S 7). change (2 ^ 128) with (modulus 7). rewrite encode_mod.
    rewrite Z.div_small by (apply Z.mod_pos_bound; reflexivity). reflexivity. }
  rewrite E. split; [reflexivity|].
  pose proof (Z.mod_pos_bound RW (2 ^ 128) ltac:(lia)). unfold R2B, K128. cbn [fst snd].
  repeat split; try lia. cbn [pden]. rewrite Hr. unfold fe2. rewrite Z.mod_mod by (vm_compute; congruence).
  reflexivity.
Qed.

(** ** The setup's output *)

(** A run of the setup that succeeds runs [setup_rest] on an input y1 matching [y1_in]. *)
Lemma setup_rest_run rho w xs xpa RW ZW s0 :
  matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  eval w main_setup (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
  exists y1 out h, eval w setup_rest y1 = Some out /\ matches rho y1 y1_in /\
    eval w setup_h (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some h /\
    eval w setup_rep (VPair out h) = Some s0.
Proof.
  intros Hm HR HZ H0 H1 H2 Hs.
  destruct (setup_split w _ s0 Hs) as (t & y1 & out & h & Ht & H1e & Hr & Hh & Hp).
  pose proof (setup_tighten rho w xs xpa _ t Hm Ht) as Htight.
  destruct (l1_eval w xs xpa RW ZW y1 H1e) as (zv & rv & Ez & Er & ->).
  exists (VPair (VPair (VPair zv rv) (VPair (VPair (encode 7 0) (encode 7 RW)) (encode 8 0)))
                (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW))))), out, h.
  split; [exact Hr|]. split; [|split; [exact Hh | exact Hp]].
  unfold y1_in. apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
  - exact (word_at w rho ZW 0 HZ H0 zv Ez).
  - exact (word_at w rho RW 1 HR H1 rv Er).
  - exact (r2_matches rho RW HR H2).
  - apply matches_pair_intro; [exact I | apply matches_pair_intro; [exact Htight | exact I]].
Qed.

Theorem setup_spec rho w xs xpa RW ZW s0 :
  matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  eval w main_setup (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
  exists start h run en, s0 = VPair (VPair (VPair start h) run) en /\
    eval w setup_h (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some h /\
    matches rho (VPair start run) sr_out.
Proof.
  intros Hm HR HZ H0 H1 H2 Hs.
  destruct (setup_rest_run rho w xs xpa RW ZW s0 Hm HR HZ H0 H1 H2 Hs) as (y1 & out & h & Hr & Hin & Hh & Hp).
  rewrite <- ir_rest_ok in Hr. pose proof (acheck_sound rho w _ _ _ _ _ rest_check Hin Hr) as HO.
  rewrite rest_out_eq in HO. apply matches_pair_inv in HO as (sr & en & -> & Hsr & _).
  destruct (matches_pair_inv _ _ _ _ Hsr) as (start & run & -> & _ & _).
  unfold setup_rep in Hp. cbn [eval] in Hp. injection Hp as <-.
  exists start, h, run, en. auto.
Qed.

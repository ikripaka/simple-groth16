(** * [main]'s final on main's input: the identity is [combine_relations]' sum (A10, box 2)

    Copied in spirit from groth16-bn254/theories/Main/FinalMain.v (commit a0290b7).  Changed: Q is 19 chunks of 8
    elements ([q_value], from the witness [wq] in A11), Q(z) is [peval] of its 152 coefficients ([qzv_peval]); the
    final's input is matched by [rho_f] directly from [Start.loop_end] and [SetupEnd.main_end]; S(z) is
    [combine_relations]' sum with the G2 check against −ψ(B) and the last relation as N pn − D pd ([final_s]).

    [main_final_ok]: after the setup and the loop on main's input ([Start.main_start_ok], [SetupEnd.main_end]), a
    run of [main_final] on ((S, END), (Q, (r, z))) that succeeds has [combine_rels] of the relations at z equal to
    Q(z) (z^12 − 2 z^6 + 2) in F_p, every element of Q with its second word below 2^128, r = SHA(h) for the
    transcript h after the loop's 68 leaves, and z = SHA(r, Q) ([zctx]). *)

From Stdlib Require Import List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR.
From BLS12381 Require Import Pairing.Bounds Pairing.Relations Pairing.Bridge Functions.Tighten Functions.StepD.
From BLS12381 Require Import Functions.StepDG Functions.QChunk.
From BLS12381 Require Import Generated.MainSetup Generated.MainLoop Generated.MainSteps Generated.MainFinal.
From BLS12381 Require Import Main.Bodies Main.StepOk Main.LoopInv Main.WinLoop Main.Values Main.Setup Main.Start.
From BLS12381 Require Import Main.SetupEnd Main.Horner Main.Final.
Import ListNotations. Open Scope Z_scope.

(** ** Q: 19 chunks of 8 elements, Q's coefficients j + 8 k *)

Definition qchunk (Qe : nat -> Z * Z) (k : nat) : value :=
  balanced VPair VUnit (map (fun j => elem (fst (Qe (j + 8 * k)%nat)) (snd (Qe (j + 8 * k)%nat))) (seq 0 8)).
Definition q_value (Qe : nat -> Z * Z) : value := balanced VPair VUnit (map (qchunk Qe) (seq 0 19)).
Definition qs_ok (Qe : nat -> Z * Z) : Prop :=
  forall i, (i < 152)%nat -> 0 <= fst (Qe i) < 2 ^ 256 /\ 0 <= snd (Qe i) < 2 ^ 256.
Definition qcoef (Qe : nat -> Z * Z) (i : nat) : Z := fe2 (fst (Qe i)) (snd (Qe i)).
Definition q_coefs (Qe : nat -> Z * Z) : list Z := map (qcoef Qe) (seq 0 152).

Lemma q_path Qe k : (k < 19)%nat -> get_path (nth k CPS []) (q_value Qe) = Some (qchunk Qe k).
Proof. intros Hk. do 19 (destruct k as [|k]; [reflexivity|]). lia. Qed.

Lemma elem_m rho i X0 X1 :
  0 <= X0 < 2 ^ 256 -> 0 <= X1 < 2 ^ 256 -> rho i = fe2 X0 X1 -> melem rho (elem X0 X1) WORD_MAX WORD_MAX (PVar i).
Proof.
  intros H0 H1 Hr. exists X0, X1. cbn [pden]. rewrite Hr, fe2_mod. unfold WORD_MAX. repeat split; lia.
Qed.

Lemma elem_inj X0 X1 Y0 Y1 :
  0 <= X0 < 2 ^ 256 -> 0 <= X1 < 2 ^ 256 -> 0 <= Y0 < 2 ^ 256 -> 0 <= Y1 < 2 ^ 256 ->
  elem X0 X1 = elem Y0 Y1 -> X0 = Y0 /\ X1 = Y1.
Proof.
  intros HX0 HX1 HY0 HY1 H. unfold elem in H.
  apply (f_equal (fun v => match v with VPair a b => (decode 8 a, decode 8 b) | _ => (None, None) end)) in H.
  cbv beta iota in H. rewrite !decode_encode_small in H by (rewrite modulus_8; lia).
  injection H as -> ->. split; reflexivity.
Qed.

Lemma melem_hi rho A B b0 b1 f :
  0 <= A < 2 ^ 256 -> 0 <= B < 2 ^ 256 -> melem rho (elem A B) b0 b1 f -> B <= b1.
Proof.
  intros HA HB (X0 & X1 & HX & H0 & H1 & H0w & H1w & _). apply elem_inj in HX as [_ ->]; lia.
Qed.

Lemma melem_hi' rho A B b0 b1 f :
  melem rho (elem A B) b0 b1 f -> 0 <= A < 2 ^ 256 -> 0 <= B < 2 ^ 256 -> B <= b1.
Proof. intros H HA HB. exact (melem_hi rho A B b0 b1 f HA HB H). Qed.

Lemma chunk_w_gen (A B : nat -> Z) :
  (forall j, (j < 8)%nat -> 0 <= A j < 2 ^ 256 /\ 0 <= B j < 2 ^ 256) ->
  matches (fun i => fe2 (A (i - 9)%nat) (B (i - 9)%nat)) (balanced VPair VUnit (map (fun j => elem (A j) (B j)) (seq 0 8))) QW.
Proof.
  intros Hw. unfold QW. cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat].
  cbn [matches]. repeat match goal with |- _ /\ _ => split end.
  all: apply elem_m; [apply Hw; lia | apply Hw; lia | reflexivity].
Qed.

Lemma chunk_u_gen rho (A B : nat -> Z) :
  (forall j, (j < 8)%nat -> 0 <= A j < 2 ^ 256 /\ 0 <= B j < 2 ^ 256) ->
  matches rho (balanced VPair VUnit (map (fun j => elem (A j) (B j)) (seq 0 8))) QU ->
  forall j, (j < 8)%nat -> B j <= TOP.
Proof.
  intros Hw Hm. unfold QU in Hm.
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat] in Hm.
  cbn [matches] in Hm.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  intros j Hj. do 8 (try (destruct j as [|j])).
  all: try lia.
  all: eapply melem_hi'; [eassumption | apply Hw; lia | apply Hw; lia].
Qed.

Lemma chunk_w Qe k : qs_ok Qe -> (k < 19)%nat -> matches (qrho (qcoef Qe) k) (qchunk Qe k) QW.
Proof.
  intros HQ Hk. exact (chunk_w_gen (fun j => fst (Qe (j + 8 * k)%nat)) (fun j => snd (Qe (j + 8 * k)%nat))
                                  (fun j Hj => HQ (j + 8 * k)%nat ltac:(lia))).
Qed.

Lemma chunk_u Qe k : qs_ok Qe -> (k < 19)%nat -> matches (qrho (qcoef Qe) k) (qchunk Qe k) QU ->
  forall j, (j < 8)%nat -> snd (Qe (j + 8 * k)%nat) <= TOP.
Proof.
  intros HQ Hk. exact (chunk_u_gen _ (fun j => fst (Qe (j + 8 * k)%nat)) (fun j => snd (Qe (j + 8 * k)%nat))
                                  (fun j Hj => HQ (j + 8 * k)%nat ltac:(lia))).
Qed.

Lemma get_path_q p S en Q rz : get_path (true :: false :: p) (VPair (VPair S en) (VPair Q rz)) = get_path p Q.
Proof. reflexivity. Qed.

(** The final's input reads chunk k of Q at [QP k] (for any S, END and (r, z)).  Not by [cbn]: the kernel's check of
    that cast expands Q's value ([encode] of each word) and does not finish. *)
Lemma q_chunks Qe S en rz : qs_ok Qe -> forall k, In k (seq 0 19) -> exists qk,
  get_path (QP k) (VPair (VPair S en) (VPair (q_value Qe) rz)) = Some qk /\ matches (qrho (qcoef Qe) k) qk QW.
Proof.
  intros HQ k Hk. apply in_seq in Hk. exists (qchunk Qe k). split.
  - unfold QP. rewrite get_path_q. apply q_path. lia.
  - apply chunk_w; [exact HQ | lia].
Qed.

(** ** Q(z) is [peval] of Q's coefficients *)

Lemma zpow_pow z n : zpow z n = z ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [zpow]. rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma peval_cons c l x : peval (c :: l) x = (peval l x * x + c) mod p.
Proof. reflexivity. Qed.

Section Peval.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma peval_app l1 l2 x : eqp (peval (l1 ++ l2) x) (peval l1 x + x ^ Z.of_nat (length l1) * peval l2 x).
  Proof.
    induction l1 as [|c l1 IH]; cbn [app length].
    - change (peval [] x) with 0. change (x ^ Z.of_nat 0) with 1. ring.
    - rewrite !peval_cons, !mod_eqp, IH.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
  Qed.

  (** z^8 and z .. z^7 as the chain reads them. *)
  Definition zv8 (z : Z) (i : nat) : Z := if Nat.eqb i 1 then zpow z 8 else zpow z (i - 1).

  Lemma qzv_peval z qv : forall n a,
    eqp (qzv (zv8 z) qv (seq a n)) (peval (map qv (seq (8 * a) (8 * n))) z).
  Proof.
    induction n as [|n IH]; intros a; [reflexivity|].
    replace (8 * S n)%nat with (8 + 8 * n)%nat by lia. rewrite seq_app, map_app, peval_app, length_map, length_seq.
    replace (8 * a + 8)%nat with (8 * S a)%nat by lia. rewrite <- IH.
    change (qzv (zv8 z) qv (seq a (S n))) with (qzv (zv8 z) qv (seq (S a) n) * zv8 z 1 + cval (zv8 z) qv a).
    generalize (qzv (zv8 z) qv (seq (S a) n)). intros Q.
    unfold cval, qrho, zv8. cbn [seq map fold_right Nat.eqb Nat.sub Nat.add zpow]. rewrite !peval_cons.
    change (peval [] z) with 0. rewrite !mod_eqp.
    change (z ^ Z.of_nat 8) with (z ^ 8). cbn [Z.pow Z.pow_pos Pos.iter]. ring.
  Qed.
End Peval.

(** ** The z powers the chain reads, through the checker *)

Fixpoint tpath (t : term) : option (list bool) :=
  match t with
  | Iden => Some []
  | Take t' => option_map (cons false) (tpath t')
  | Drop t' => option_map (cons true) (tpath t')
  | _ => None
  end.
Fixpoint tblk (t : term) : blk :=
  match t with
  | Pair a b => BPair (tblk a) (tblk b)
  | _ => match tpath t with Some p => BPath p | None => BAny t end
  end.

Definition z_blk : blk := Eval vm_compute in tblk (Pair Z8T ZST).
Lemma z_blk_ok : compile z_blk = Pair Z8T ZST.
Proof. reflexivity. Qed.
Definition z_out : aval := Eval vm_compute in match acheck z_blk fin_av with Some R => R | None => AUnit end.
Lemma z_check : acheck z_blk fin_av = Some z_out.
Proof. vm_compute. reflexivity. Qed.

Lemma eval_zz w x a b : eval w Z8T x = Some a -> eval w ZST x = Some b -> eval w (Pair Z8T ZST) x = Some (VPair a b).
Proof. intros Ha Hb. cbn [eval]. rewrite Ha, Hb. reflexivity. Qed.

(** The chain's outer level reads z^8 and z .. z^7. *)
Lemma qz_outer w x p ps r : eval w (qz_t (p :: ps)) x = Some r ->
  exists z8v zsv, eval w Z8T x = Some z8v /\ eval w ZST x = Some zsv.
Proof.
  cbn [qz_t eval]. destruct (eval w (qz_t ps) x); [|discriminate].
  destruct (eval w Z8T x) as [a|]; [|discriminate]. destruct (eval w ZST x) as [b|]; [|discriminate].
  intros _. exists a, b. split; reflexivity.
Qed.

Definition ID_2 : term := match ID_t with Comp (Pair (Pair _ a) _) _ => a | _ => Unit end.
Definition ID_3 : term := match ID_t with Comp (Pair _ b) _ => b | _ => Unit end.
Definition ID_4 : term := match ID_t with Comp _ c => c | _ => Unit end.
Lemma id_shape : ID_t = Comp (Pair (Pair QZ_t ID_2) ID_3) ID_4.
Proof. reflexivity. Qed.

Lemma id_qz w x r : eval w ID_t x = Some r -> exists qzv, eval w QZ_t x = Some qzv.
Proof.
  rewrite id_shape. cbn [eval]. destruct (eval w QZ_t x) as [q|]; [intros _; exists q; reflexivity | discriminate].
Qed.

(** ** The final's input: its valuation *)

Definition rho_f (z r2 fe fo se so : Z) (s : lstate (num_ring z)) (v : values) (cp : Z) (en : nat -> Z) (qz : Z)
  (i : nat) : Z :=
  if (i <? 6)%nat then nth i [fe; fo; se; lx _ s; ly _ s; so] 0
  else if (i <? 24)%nat then sval z r2 se so s v (i - 1)
  else if (i <? 27)%nat then restv z cp v (i - 24)
  else if (i <? 34)%nat then en (i - 27)%nat
  else qz.

Lemma rho_f_34 z r2 fe fo se so s v cp en qz : rho_f z r2 fe fo se so s v cp en qz 34 = qz.
Proof. reflexivity. Qed.

(** The z powers the chain reads are [zv8 z]'s (for any z: on a concrete z the kernel reduces it at [Qed]). *)
Lemma z_weak z r2 fe fo se so s v cp en qz : weaken_ok (rho_f z r2 fe fo se so s v cp en qz) (zv8 z) z_out ZA.
Proof.
  unfold z_out, ZA. cbv [weaken_ok]. repeat match goal with |- _ /\ _ => split end; first [apply Z.le_refl | reflexivity].
Qed.

Ltac wk_f :=
  cbv [weaken_ok els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat
       step_state_last step_run run_av END_B];
  repeat match goal with |- _ /\ _ => split end;
  first [apply Z.le_refl | exact I | reflexivity].

Lemma fin_matches (z r2 fe fo se so : Z) (s : lstate (num_ring z)) (v : values) (cp : Z) (en : nat -> Z) (qz : Z)
  (st h ra rc cpw xbw ybw mo enw Q : value) :
  matches (fun j => nth j [fe; fo; se; lx _ s; ly _ s; so] 0) st step_state_last ->
  matches (sval z r2 se so s v) (VPair ra rc) step_run ->
  matches (restv z cp v) cpw (els [GB] 0) -> matches (restv z cp v) xbw (els [KB] 1) ->
  matches (restv z cp v) ybw (els [KB] 2) -> matches en enw (els END_B 0) ->
  matches (rho_f z r2 fe fo se so s v cp en qz)
    (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw mo))) enw) Q) fin_av.
Proof.
  intros Hst Hrun Hcp Hxb Hyb Hen. unfold step_run in Hrun. apply matches_pair in Hrun as [Hra Hrc].
  unfold fin_av, s_av, run_av, rest.
  repeat (apply matches_pair_intro); try exact I.
  all: eapply matches_weaken; [eassumption | wk_f].
Qed.

(** ** S(z) is [combine_relations]' sum *)

Section Math.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma last_rel_eq z v N D :
    eqp (last_relation (num_ring z) v N D) (N * end_pn z (vac v) (vtau v) - D * end_pd z (vac v) (vtau v)).
  Proof.
    cbv [last_relation end_pn end_pd]. cbn [num_ring rsub radd rmul rconj_sub rk rX].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  (** fe pe + fo po = N pn − D pd for N = fe − fo, D = fe + fo (pe = pn − pd, po = −pd − pn). *)
  Lemma final_s_core C so se fe fo x y r r2 pn pd XE YE N D R1 R2 R3 :
    eqp C (so * r2 + R3 + r * ((se * r2 + R1) * r2 + R2)) -> eqp R3 (N * pn - D * pd) ->
    eqp N (fe - fo) -> eqp D (fe + fo) -> eqp R1 (x - XE) -> eqp R2 (y - YE) ->
    eqp (so * r2 + fe * (pn - pd) + fo * (- pd - pn) + (se * (r2 * r2) + x * r2 - XE * r2 + y - YE) * r) C.
  Proof. intros HC H3 HN HD H1 H2. rewrite HC, H3, HN, HD, H1, H2. ring. Qed.

  Lemma mz_core z6 z12 z : eqp z6 (z ^ 6) -> eqp z12 (z ^ 12) -> eqp (z12 - 2 * z6 + 2) (z ^ 12 - 2 * z ^ 6 + 2).
  Proof. intros H6 H12. rewrite H6, H12. reflexivity. Qed.

  (** END's values as [end_vals_main] spells them, in the terms of z, r, r2 and the values v. *)
  Definition end_list z r r2 v : list Z :=
    let R := num_ring z in let pn := end_pn z (vac v) (vtau v) in let pd := end_pd z (vac v) (vtau v) in
    [rsub R pn pd; rsub R (rsub R (rk R 0) pd) pn; rmul R (rk R r2) (rk R r2); rk R r; z ^ 12 mod p;
     phi R (fst (end_point (vB v))); phi R (snd (end_point (vB v)))].

  (** The identity in [rho_f]'s variables is [combine_relations]' sum = Q(z) M(z). *)
  Lemma final_alg z r r2 v (s : lstate (num_ring z)) se so fe fo cp qz C :
    let R := num_ring z in
    let RF := rho_f z r2 fe fo se so s v cp (fun j => nth j (end_list z r r2 v) 0) qz in
    eqp C (so * r2 + last_relation R v (rconj_full R (lfl _ s)) (lD _ s) +
           r * ((se * r2 + rsub R (lx _ s) (phi R (fst (end_point (vB v))))) * r2 +
                rsub R (ly _ s) (phi R (snd (end_point (vB v)))))) ->
    eqp (fe + fo) (lD _ s) -> eqp (fe - fo) (rconj_full R (lfl _ s)) ->
    eqp (s_val RF) (RF 34%nat * mz_val RF) ->
    eqp C (qz * (z ^ 12 - 2 * zpow z 6 + 2)).
  Proof.
    intros R RF HC HD HN HI. subst R.
    assert (HS : eqp (s_val RF) C).
    { etransitivity; [| symmetry; exact HC]. setoid_rewrite last_rel_eq. setoid_rewrite <- HN. setoid_rewrite <- HD.
      unfold s_val, RF, rho_f, sval, end_list. cbn [Nat.ltb Nat.leb Nat.sub nth app run_any].
      cbn [num_ring rsub rmul rk]. repeat setoid_rewrite mod_eqp. ring. }
    rewrite <- HS, HI. unfold mz_val, RF, rho_f, sval, end_list, run_commit.
    cbn [Nat.ltb Nat.leb Nat.sub nth app run_any map seq]. rewrite mod_eqp. reflexivity.
  Qed.
End Math.

(** ** On main's input *)

Definition main_values (E : nat -> Z * Z) (X RW ZW : Z) (w : env) : values :=
  let rho := rho_of E RW ZW in
  values_of (rho 3%nat, rho 4%nat) ((rho 5%nat, rho 6%nat), (rho 7%nat, rho 8%nat)) (rho 9%nat, rho 10%nat)
            [rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat; rho 15%nat; rho 16%nat] (tau_vals X) w X.

(** END's values ([SetupEnd.end_vals] at [rho_tau]) in the values' terms, as [combine_relations] has them. *)
Lemma rt_lt E X RW ZW i : (i < 17)%nat -> rho_tau E X RW ZW i = rho_of E RW ZW i.
Proof. intros Hi. unfold rho_tau. rewrite (proj2 (Nat.ltb_lt i 17) Hi). reflexivity. Qed.

Lemma end_vals_main E X RW ZW w :
  let z := rho_of E RW ZW 0 in let v := (values_of (rho_of E RW ZW 3, rho_of E RW ZW 4) ((rho_of E RW ZW 5, rho_of E RW ZW 6), (rho_of E RW ZW 7, rho_of E RW ZW 8)) (rho_of E RW ZW 9, rho_of E RW ZW 10) [rho_of E RW ZW 11; rho_of E RW ZW 12; rho_of E RW ZW 13; rho_of E RW ZW 14; rho_of E RW ZW 15; rho_of E RW ZW 16] (tau_vals X) w X) in let R := num_ring z in
  let pn := end_pn z (vac v) (vtau v) in let pd := end_pd z (vac v) (vtau v) in
  end_vals (rho_tau E X RW ZW) =
    [rsub R pn pd; rsub R (rsub R (rk R 0) pd) pn; rmul R (rk R (rho_of E RW ZW 2)) (rk R (rho_of E RW ZW 2));
     rk R (rho_of E RW ZW 1); z ^ 12 mod p; phi R (fst (end_point (vB v))); phi R (snd (end_point (vB v)))].
Proof.
  cbv zeta. unfold end_vals. cbv zeta. rewrite !rt_lt by lia.
  change (ac_of (rho_tau E X RW ZW)) with (vac (values_of (rho_of E RW ZW 3, rho_of E RW ZW 4) ((rho_of E RW ZW 5, rho_of E RW ZW 6), (rho_of E RW ZW 7, rho_of E RW ZW 8)) (rho_of E RW ZW 9, rho_of E RW ZW 10) [rho_of E RW ZW 11; rho_of E RW ZW 12; rho_of E RW ZW 13; rho_of E RW ZW 14; rho_of E RW ZW 15; rho_of E RW ZW 16] (tau_vals X) w X)).
  change (tau_of (rho_tau E X RW ZW)) with (vtau (values_of (rho_of E RW ZW 3, rho_of E RW ZW 4) ((rho_of E RW ZW 5, rho_of E RW ZW 6), (rho_of E RW ZW 7, rho_of E RW ZW 8)) (rho_of E RW ZW 9, rho_of E RW ZW 10) [rho_of E RW ZW 11; rho_of E RW ZW 12; rho_of E RW ZW 13; rho_of E RW ZW 14; rho_of E RW ZW 15; rho_of E RW ZW 16] (tau_vals X) w X)).
  reflexivity.
Qed.

(** z = [wval ZW], r = [wval RW], r2 = r's low 128 bits ([rho_of] at 0, 1, 2). *)
Theorem main_final_ok E X RW ZW w s1 en S Qe u :
  elems_ok E -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 -> leaves_typed w -> qs_ok Qe ->
  eval w main_setup (input_of E X RW ZW) = Some (VPair s1 en) ->
  eval w main_loop_last (VPair (VPair s1 en) (VPair (encode 8 RW) (encode 8 ZW))) = Some S ->
  eval w main_final (VPair (VPair S en) (VPair (q_value Qe) (VPair (encode 8 RW) (encode 8 ZW)))) = Some u ->
  let z := rho_of E RW ZW 0 in let r := rho_of E RW ZW 1 in let r2 := rho_of E RW ZW 2 in
  eqp (combine_rels (num_ring z) (relations (num_ring z) (main_values E X RW ZW w) LINES COMMIT) (parities COMMIT) r r2)
      (peval (q_coefs Qe) z * (z ^ 12 - 2 * z ^ 6 + 2)) /\
  (forall i, (i < 152)%nat -> snd (Qe i) <= TOP) /\
  (exists h0 h, eval w setup_h (input_of E X RW ZW) = Some h0 /\ fold_left (tstep w) ksteps (Some h0) = Some h /\
     sha_finalize h = Some (encode 8 RW)) /\
  match zctx RW (q_value Qe) with Some c => sha_finalize c | None => None end = Some (encode 8 ZW) /\
  (forall n, (n < 68)%nat -> leaf_low w n).
Proof.
  intros HE HR HZ Ht HQ Hs HS Hu. cbv zeta. unfold main_values. cbv zeta.
  pose proof (main_start_ok E X RW ZW (tau_vals X) w _ _ _ HE HR HZ Ht Hs HS) as HL.
  destruct (main_end E X RW ZW w _ HE HR HZ Hs) as (start & h' & run & en' & Hs0 & Hen).
  injection Hs0 as _ Hee. subst en'.
  unfold end_val in Hen. rewrite (end_vals_main E X RW ZW w) in Hen. cbv zeta in Hen.
  unfold loop_end in HL. cbv zeta in HL. destruct HL as (h0 & Hh0 & Hl & Hlow).
  pose proof (combine_relations (rho_of E RW ZW 0) (rho_of E RW ZW 1) (rho_of E RW ZW 2)
    (values_of (rho_of E RW ZW 3, rho_of E RW ZW 4) ((rho_of E RW ZW 5, rho_of E RW ZW 6), (rho_of E RW ZW 7, rho_of E RW ZW 8))
       (rho_of E RW ZW 9, rho_of E RW ZW 10)
       [rho_of E RW ZW 11; rho_of E RW ZW 12; rho_of E RW ZW 13; rho_of E RW ZW 14; rho_of E RW ZW 15; rho_of E RW ZW 16]
       (tau_vals X) w X) LINES) as HC.
  cbv zeta in HC.
  set (acc := fold_left (pstep _ _ _ _ _) ksteps _) in HC, Hl.
  clearbody acc.
  unfold linv_last in Hl. cbv zeta in Hl.
  destruct Hl as (st & h & ra & rc & cpw & xbw & ybw & fe & fo & -> & Hht & HD & HN & Hst & Hrun & Hcp & Hxb & Hyb).
  destruct (final_hashes w st h _ en (q_value Qe) RW ZW u HR HZ Hu) as [Hr Hz].
  split; [| split; [| split; [exists h0, h; split; [exact Hh0 | split; [exact Hht | exact Hr]] | split; [exact Hz | exact Hlow]]]].
  all: destruct (final_id_run w _ u Hu) as [r0 EI].
  all: destruct (id_qz w _ r0 EI) as [qzr Eq].
  all: pose proof Eq as Eq'; rewrite qz_t_ok in Eq'.
  all: destruct (qz_outer w _ (QP 0) (map QP (seq 1 18)) qzr Eq') as (z8v & zsv & Ez8 & Ezs).
  all: set (zv := zv8 (rho_of E RW ZW 0)).
  all: set (QZ := qzv zv (qcoef Qe) (seq 0 19)).
  all: pose proof (fin_matches _ _ fe fo _ _ _ _ _ _ QZ st h ra rc cpw xbw ybw (encode 8 X) en
                    (VPair (q_value Qe) (VPair (encode 8 RW) (encode 8 ZW))) Hst Hrun Hcp Hxb Hyb Hen) as HM.
  all: match type of HM with matches ?R _ _ => set (RF := R) in HM end.
  all: assert (HZZ : matches zv (VPair z8v zsv) ZA)
         by (assert (Ez : eval w (compile z_blk) (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw (encode 8 X)))) en) (VPair (q_value Qe) (VPair (encode 8 RW) (encode 8 ZW))))
                            = Some (VPair z8v zsv)) by (rewrite z_blk_ok; exact (eval_zz w _ _ _ Ez8 Ezs));
             exact (matches_weaken _ _ _ _ _ (acheck_sound _ w _ _ _ _ _ z_check HM Ez) (z_weak _ _ _ _ _ _ _ _ _ _ _))).
  all: pose proof (q_chunks Qe (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw (encode 8 X)))) en
                     (VPair (encode 8 RW) (encode 8 ZW)) HQ) as HQk.
  all: destruct (qz_chain w (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw (encode 8 X)))) en) (VPair (q_value Qe) (VPair (encode 8 RW) (encode 8 ZW)))) zv (qcoef Qe) (ex_intro _ z8v (ex_intro _ zsv (conj Ez8 (conj Ezs HZZ)))) (seq 0 19) qzr HQk Eq')
         as [Hqz Htight].
  - (* the identity *)
    assert (Hm : matches RF (VPair qzr (VPair (VPair (VPair (VPair st h) (VPair (VPair ra rc) (rest cpw xbw ybw (encode 8 X)))) en)
                                          (VPair (q_value Qe) (VPair (encode 8 RW) (encode 8 ZW))))) id_in).
    { unfold id_in. apply matches_pair_intro; [|exact HM].
      eapply matches_weaken; [exact Hqz|].
      cbv [weaken_ok els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add].
      split; [apply Z.le_refl|]. split; [apply Z.le_refl|].
      cbn [pden nth]. unfold RF. rewrite rho_f_34. reflexivity. }
    pose proof (id_identity RF w _ qzr r0 Hm Eq EI) as HI.
    pose proof (final_alg _ _ _ _ _ _ _ fe fo _ QZ _ HC HD HN HI) as HF.
    etransitivity; [exact HF|]. unfold QZ, zv. rewrite (qzv_peval (rho_of E RW ZW 0) (qcoef Qe) 19 0).
    change (map (qcoef Qe) (seq (8 * 0) (8 * 19))) with (q_coefs Qe).
    rewrite zpow_pow. reflexivity.
  - (* Q's elements below 2^384 *)
    intros i Hi. destruct (Htight (i / 8)%nat ltac:(apply in_seq; split; [lia | apply Nat.Div0.div_lt_upper_bound; lia]))
      as (qk & Eqk & Hqk).
    unfold QP in Eqk. rewrite get_path_q, q_path in Eqk by (apply Nat.Div0.div_lt_upper_bound; lia). injection Eqk as <-.
    pose proof (chunk_u Qe (i / 8) HQ ltac:(apply Nat.Div0.div_lt_upper_bound; lia) Hqk (i mod 8) ltac:(apply Nat.mod_upper_bound; lia)) as Hb.
    rewrite (Nat.div_mod_eq i 8). rewrite Nat.add_comm. exact Hb.
Qed.

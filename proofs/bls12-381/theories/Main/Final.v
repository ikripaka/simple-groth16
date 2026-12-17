(** * [main]'s final: the identity, Q(z) and the two hashes (A10, box 2)

    Copied in spirit from groth16-bn254/theories/Main/Final.v (commit a0290b7).  Changed: BLS12-381's final
    ([pairing.py: PairingCheck.final]); track A's IR ([tools/ir2rocq.py], D-A-11) with the Q(z) chain opaque and
    read from the input ([SetupEnd.bshp], D-A-26) in place of BN254's [decompile] and [guardsp]; Q(z) by an
    induction over the chain's 19 [QCHUNK] calls with [QCHUNK_spec] (D-A-28); the hashes as BN254's.

    [main_final] (main's path 2111121122, [Generated/MainFinal.v]) runs after the loop on ((S, END), (Q, (r, z))):
    S the loop's end (((st, h), ((run_any, run_commit), rest))), END the setup's 7 values, Q the witness [wq] (19
    chunks of 8 elements), r and z the input's words.  It is [Comp (Pair ID_t (Pair n25889 n25891)) Unit]:

    - [ID_t]: Q(z) by [QCHUNK] from the top chunk down ([QZ_t]), then S(z) = so r2 + fe pe + fo po + (se r4 + x r2
      − XE r2 + y − YE) r and the zero check of S(z) − Q(z) M(z), M(z) = z^12 − 2 z^6 + 2.  [id_identity]: a run
      that succeeds has [s_val] ≡ [rho 34] [mz_val] in the variables of [id_in] (34: Q(z)).  [qz_chain]: Q(z) is
      [qzv] of Q's chunks (each [cval]), and every element of Q has its second word below 2^128.
    - [n25889]: r = SHA(h) ([sha_finalize] of the transcript); [n25891]: z = SHA(r, Q) ([zctx]). *)

From Stdlib Require Import ZArith List Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Pairing.Bridge Generated.Functions Generated.MainFinal Generated.IRFinal.
From BLS12381 Require Import Functions.Tighten Functions.QChunk Functions.StepDG Main.Setup Main.SetupEnd.
Import ListNotations.
Open Scope Z_scope.

Definition ID_t : term := Eval cbv [sub_at child fold_left main_final] in sub_at [1; 1]%nat main_final.

Lemma main_final_shape : main_final = Comp (Pair ID_t (Pair n25889 n25891)) Unit.
Proof. reflexivity. Qed.

Lemma id_ir_ok : compile ir_final_id = ID_t.
Proof. reflexivity. Qed.

(** A run of [main_final] that succeeds runs [ID_t] (for any input: the kernel never evaluates the program). *)
Lemma final_id_run w x u : eval w main_final x = Some u -> exists r0, eval w ID_t x = Some r0.
Proof.
  rewrite main_final_shape. cbn [eval]. destruct (eval w ID_t x) as [r0|]; [intros _; exists r0; reflexivity | discriminate].
Qed.

(** ** The identity, through the checker

    The input's variables: st's fe, fo, se, x, y, so (0 .. 5, [step_state_last]); the run's [RUN_ANY] (6 .. 12,
    r2 at 12) and z .. z^11 (13 .. 23); c_p, X_B, Y_B (24 .. 26); END's pe, po, r4, r, z^12, XE, YE (27 .. 33);
    Q(z) (34), read from the input's first part in place of the chain ([bshp QZP]).  h, the rest's last part, Q
    and (r, z) are not read. *)
Definition run_av : aval := APair (els [KB; KB; KB; KB; KB; KB; R2B] 6) (els (repeat KB 11) 13).
Definition s_av : aval := APair (APair step_state_last AAny)
  (APair run_av (APair (APair (els [GB] 24) (els [KB] 25)) (APair (els [KB] 26) AAny))).
Definition fin_av : aval := APair (APair s_av (els END_B 27)) AAny.
Definition id_in : aval := APair (els [bqz] 34) fin_av.

Definition QZP : list nat := [1; 1; 1]%nat.
Definition QZ_t : term := Eval cbv [bsub ir_final_id] in match bsub QZP ir_final_id with BAny t => t | _ => Unit end.

Lemma qz_sub : bsub QZP ir_final_id = BAny QZ_t.
Proof. reflexivity. Qed.

Definition id_fact : pexpr := Eval vm_compute in
  match afacts (bshp QZP ir_final_id) id_in with Some (_, [(f, _)]) => f | _ => PConst 1 end.

Lemma id_facts_eq : exists R, afacts (bshp QZP ir_final_id) id_in = Some (R, [(id_fact, PConst 0)]).
Proof. eexists. vm_compute. reflexivity. Qed.

Theorem id_spec rho w x qzv r :
  matches rho (VPair qzv x) id_in -> eval w QZ_t x = Some qzv -> eval w ID_t x = Some r ->
  eqp (pden rho id_fact) 0.
Proof.
  intros Hm Hq He.
  assert (Hs : eval w (compile (bsub QZP ir_final_id)) x = Some qzv) by (rewrite qz_sub; exact Hq).
  pose proof (eval_bshp w QZP ir_final_id x qzv Hs) as Hb. rewrite id_ir_ok, He in Hb.
  destruct id_facts_eq as [R HR].
  destruct (afacts_sound rho w _ _ _ _ _ _ HR Hm Hb) as [_ HF].
  apply Forall_cons_iff in HF as [HF _]. exact HF.
Qed.

(** S(z) = so r2 + fe pe + fo po + (se r4 + x r2 − XE r2 + y − YE) r ([pairing.py: s_at_z]), and M(z). *)
Definition s_val (rho : nat -> Z) : Z :=
  rho 5%nat * rho 12%nat + rho 0%nat * rho 27%nat + rho 1%nat * rho 28%nat +
  (rho 2%nat * rho 29%nat + rho 3%nat * rho 12%nat - rho 32%nat * rho 12%nat + rho 4%nat - rho 33%nat) * rho 30%nat.
Definition mz_val (rho : nat -> Z) : Z := rho 31%nat - 2 * rho 18%nat + 2.

Section Fact.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma id_fact_val rho : eqp (pden rho id_fact) (s_val rho - rho 34%nat * mz_val rho).
  Proof. cbv [id_fact s_val mz_val]. cbn [pden]. ring. Qed.

  (** A run of [ID_t] that succeeds has S(z) = Q(z) M(z) in F_p. *)
  Corollary id_identity rho w x qzv r :
    matches rho (VPair qzv x) id_in -> eval w QZ_t x = Some qzv -> eval w ID_t x = Some r ->
    eqp (s_val rho) (rho 34%nat * mz_val rho).
  Proof.
    intros Hm Hq He. pose proof (id_spec rho w x qzv r Hm Hq He) as H. rewrite id_fact_val in H.
    transitivity ((s_val rho - rho 34%nat * mz_val rho) + rho 34%nat * mz_val rho); [ring|]. rewrite H. ring.
  Qed.
End Fact.

(** ** Q(z): the chain of 19 [QCHUNK] calls

    Chunk k of Q is at [CPS k] in Q (a balanced tree of 19), so at [QP k] in the final's input.  The chain from
    the top chunk down: [qz_t [QP 0; ..; QP 18]], each level [QCHUNK] on (((the level below, z^8), z .. z^7),
    chunk), the innermost the constant 0. *)
Definition CPS : list (list bool) :=
  [[false; false; false; false; false]; [false; false; false; false; true]; [false; false; false; true];
   [false; false; true; false]; [false; false; true; true];
   [false; true; false; false; false]; [false; true; false; false; true]; [false; true; false; true];
   [false; true; true; false]; [false; true; true; true];
   [true; false; false; false; false]; [true; false; false; false; true]; [true; false; false; true];
   [true; false; true; false]; [true; false; true; true];
   [true; true; false; false]; [true; true; false; true]; [true; true; true; false]; [true; true; true; true]].
Definition QP (k : nat) : list bool := true :: false :: nth k CPS [].

Definition Z8T : term := Eval cbv [QZ_t] in match QZ_t with Comp (Pair (Pair (Pair _ a) _) _) _ => a | _ => Unit end.
Definition ZST : term := Eval cbv [QZ_t] in match QZ_t with Comp (Pair (Pair (Pair _ _) b) _) _ => b | _ => Unit end.

Fixpoint qz_t (ps : list (list bool)) : term :=
  match ps with
  | [] => k25177
  | p :: ps' => Comp (Pair (Pair (Pair (qz_t ps') Z8T) ZST) (at_path p Iden)) QCHUNK
  end.

Lemma qz_t_ok : QZ_t = qz_t (map QP (seq 0 19)).
Proof. reflexivity. Qed.

(** z^8, z .. z^7 as [qchunk_raw] reads them (variables 1 .. 8), and a chunk (9 .. 16). *)
Definition ZA : aval := Eval vm_compute in
  match qchunk_raw with APair (APair (APair _ a) b) _ => APair a b | _ => AUnit end.
Definition QW : aval := els (repeat (WORD_MAX, WORD_MAX) 8) 9.
Definition QU : aval := els (repeat UB 8) 9.

Lemma qchunk_raw_eq : qchunk_raw = APair (APair (APair (els [bqz] 0) (match ZA with APair a _ => a | _ => AUnit end))
                                                (match ZA with APair _ b => b | _ => AUnit end)) QW.
Proof. reflexivity. Qed.

Lemma qchunk_in_eq : qchunk_in = APair (APair (APair (els [bqz] 0) (match ZA with APair a _ => a | _ => AUnit end))
                                              (match ZA with APair _ b => b | _ => AUnit end)) QU.
Proof. reflexivity. Qed.

Section Chain.
  Variables (w : env) (x : value) (zv qv : nat -> Z).

  (** Chunk k's 8 values, as [qchunk_raw]'s variables 9 .. 16. *)
  Definition qrho (k : nat) (i : nat) : Z := qv (i - 9 + 8 * k)%nat.
  (** Chunk k at z: q_0 + q_1 z + .. + q_7 z^7, z^j the variable 1 + j of [ZA]. *)
  Definition cval (k : nat) : Z :=
    qrho k 9 + fold_right Z.add 0 (map (fun j => qrho k (9 + j) * zv (1 + j)%nat) (seq 1 7)).
  (** Horner from the last chunk of ks, in z^8. *)
  Definition qzv (ks : list nat) : Z := fold_right (fun k acc => acc * zv 1%nat + cval k) 0 ks.

  Hypothesis HZ : exists z8v zsv, eval w Z8T x = Some z8v /\ eval w ZST x = Some zsv /\ matches zv (VPair z8v zsv) ZA.

  (** The valuation of level k's [QCHUNK]: qz below it, then z^8, z .. z^7, then chunk k. *)
  Definition rho_k (qz : Z) (k : nat) (i : nat) : Z :=
    if Nat.eqb i 0 then qz else if Nat.leb i 8 then zv i else qrho k i.

  (** [weaken_ok] between two copies of one aval whose valuations agree on its variables. *)
  Ltac wk_same :=
    cbv [weaken_ok els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat];
    repeat match goal with |- _ /\ _ => split end;
    first [apply Z.le_refl | exact I | cbn [pden]; cbv [rho_k qrho Nat.eqb Nat.leb]; reflexivity].

  Lemma chain_in qz k r' z8v zsv qk :
    matches (fun i => nth i [qz] 0) r' (els [bqz] 0) -> matches zv (VPair z8v zsv) ZA -> matches (qrho k) qk QW ->
    matches (rho_k qz k) (VPair (VPair (VPair r' z8v) zsv) qk) qchunk_raw.
  Proof.
    intros Hr Hz Hq. rewrite qchunk_raw_eq.
    unfold ZA in Hz |- *. cbv beta iota. apply matches_pair in Hz as [Hz8 Hzs].
    apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro|]|].
    - eapply matches_weaken; [exact Hr|]. wk_same.
    - eapply matches_weaken; [exact Hz8|]. wk_same.
    - eapply matches_weaken; [exact Hzs|]. wk_same.
    - eapply matches_weaken; [exact Hq|]. unfold QW. wk_same.
  Qed.

  Lemma chain_tight qz k v : matches (rho_k qz k) v qchunk_in ->
    match v with VPair _ qk => matches (qrho k) qk QU | _ => False end.
  Proof.
    rewrite qchunk_in_eq. destruct v as [| | | a qk]; cbn [matches]; try contradiction. intros [_ Hq].
    eapply matches_weaken; [exact Hq|]. unfold QU. wk_same.
  Qed.

  Section Ring.
    Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
    Lemma chain_val qz k :
      eqp (nth 0 (qchunk_spec (rho_k qz k)) 0) (qz * zv 1%nat + cval k).
    Proof. cbv [qchunk_spec cval rho_k qrho nth seq map fold_right Nat.eqb Nat.leb Nat.add]. ring. Qed.
  End Ring.

  Theorem qz_chain ks : forall r,
    (forall k, In k ks -> exists qk, get_path (QP k) x = Some qk /\ matches (qrho k) qk QW) ->
    eval w (qz_t (map QP ks)) x = Some r ->
    matches (fun i => nth i [qzv ks] 0) r (els [bqz] 0) /\
    (forall k, In k ks -> exists qk, get_path (QP k) x = Some qk /\ matches (qrho k) qk QU).
  Proof.
    induction ks as [|k ks IH]; intros r HQ He.
    - split; [|intros k []]. cbn [map qz_t] in He.
      change k25177 with (konst_t 0 0) in He. rewrite konst_eval in He by lia. injection He as <-.
      cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add]. cbn [matches].
      exists 0, 0. repeat split; try lia; vm_compute; first [congruence | reflexivity].
    - cbn [map qz_t] in He. cbn [eval] in He.
      destruct (eval w (qz_t (map QP ks)) x) as [r'|] eqn:E1; [|discriminate He].
      destruct HZ as (z8v & zsv & Ez8 & Ezs & Hz). rewrite Ez8, Ezs in He.
      rewrite eval_at_path in He. destruct (HQ k (or_introl eq_refl)) as (qk & Eq & Hq). rewrite Eq in He.
      cbn [eval] in He.
      destruct (IH r' (fun k' H => HQ k' (or_intror H)) eq_refl) as [Hr' Hall].
      pose proof (chain_in (qzv ks) k r' z8v zsv qk Hr' Hz Hq) as Hin.
      pose proof (qchunk_tighten w _ _ r Hin He) as Ht.
      pose proof (QCHUNK_spec w _ _ r Hin He) as Hs.
      split.
      + eapply matches_weaken; [exact Hs|]. unfold qchunk_state.
        cbv [weaken_ok els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add].
        split; [apply Z.le_refl|]. split; [apply Z.le_refl|]. cbn [pden].
        pose proof (chain_val (qzv ks) k) as Hv. cbn [qzv fold_right nth]. exact Hv.
      + intros k' [<-|Hk'].
        * exists qk. split; [exact Eq|]. exact (chain_tight _ _ _ Ht).
        * exact (Hall k' Hk').
  Qed.
End Chain.

(** ** The two hashes: r = SHA(h), z = SHA(r, Q) *)

(** A 256-bit equality check, [verify (t == s)]: if it succeeds and s is the word R, t is R. *)
Lemma eqv_ok w t s x u R :
  eval w (Comp (Comp (Pair t s) (Jet Eq256)) (Jet Verify)) x = Some u -> eval w s x = Some (encode 8 R) -> 0 <= R < 2 ^ 256 ->
  (forall d, eval w t x = Some d -> exists D, d = encode 8 D) -> eval w t x = Some (encode 8 R).
Proof.
  intros H Hs HR Ht. cbn [eval] in H. destruct (eval w t x) as [d|]; [|discriminate H].
  destruct (Ht d eq_refl) as [D ->]. rewrite Hs in H. rewrite <- (encode_mod 8 D) in H |- *.
  pose proof (modulus_8) as Hm. pose proof (Z.mod_pos_bound D (modulus 8) ltac:(rewrite Hm; lia)) as HD.
  rewrite eq_256_words in H by (rewrite <- Hm; lia). rewrite verify_bit in H.
  destruct (Z.eqb_spec (D mod modulus 8) R) as [<-|]; [reflexivity | discriminate H].
Qed.

Lemma finalize_word c d : sha_finalize c = Some d -> exists D, d = encode 8 D.
Proof. unfold sha_finalize. destruct (ctx_read c) as [[[[? ?] ?] ?]|]; intros H; [injection H as <-; eauto | discriminate]. Qed.

(** z's context: init, r's 32 bytes, then Q's 19 chunks of 512 bytes. *)
Definition sadd (n : nat) (c : option value) (d : option value) : option value :=
  match c, d with Some c, Some d => sha_add n (VPair c d) | _, _ => None end.
Definition zctx (R : Z) (Q : value) : option value :=
  fold_left (fun c k => sadd 9 c (get_path (nth k CPS []) Q)) (seq 0 19) (sadd 5 (sha_init VUnit) (Some (encode 8 R))).

Definition hctx_t (ps : list (list bool)) (t0 : term) : term :=
  fold_left (fun t p => Comp (Pair t (at_path p Iden)) (Jet (Sha256Ctx8Add 9))) ps t0.

Lemma n25886_eq : n25886 = hctx_t (map QP (seq 0 19)) n25867.
Proof. reflexivity. Qed.

Lemma eval_hctx w x ps : forall t0,
  eval w (hctx_t ps t0) x = fold_left (fun c p => sadd 9 c (get_path p x)) ps (eval w t0 x).
Proof.
  induction ps as [|p ps IH]; intros t0; [reflexivity|]. cbn [hctx_t fold_left]. fold (hctx_t ps). rewrite IH. f_equal.
  cbn [eval]. rewrite eval_at_path. unfold sadd. destruct (eval w t0 x); [|reflexivity].
  destruct (get_path p x); reflexivity.
Qed.

Lemma fold_left_map' {A B C} (f : A -> B -> A) (g : C -> B) l : forall a,
  fold_left f (map g l) a = fold_left (fun a x => f a (g x)) l a.
Proof. induction l as [|x l IH]; intros a; [reflexivity|]. cbn [map fold_left]. apply IH. Qed.

Lemma n25887_ctx w S en Q RZ R :
  get_path [false] RZ = Some (encode 8 R) ->
  eval w n25887 (VPair (VPair S en) (VPair Q RZ)) = match zctx R Q with Some c => sha_finalize c | None => None end.
Proof.
  intros HR. unfold n25887. cbn [eval]. rewrite n25886_eq, eval_hctx. unfold zctx.
  rewrite fold_left_map'. cbn [jet_sem].
  replace (eval w n25867 (VPair (VPair S en) (VPair Q RZ))) with (sadd 5 (sha_init VUnit) (Some (encode 8 R))).
  - destruct (fold_left _ (seq 0 19) _); reflexivity.
  - unfold n25867, n25866. cbn [eval jet_sem]. destruct RZ as [| | | rw zw]; cbn [get_path] in HR; try discriminate HR.
    injection HR as ->. reflexivity.
Qed.

(** A run of [main_final] that succeeds checks r = SHA(h), h the transcript in S, and z = SHA(r, Q). *)
Theorem final_hashes w st h run en Q RW ZW u :
  0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  eval w main_final (VPair (VPair (VPair (VPair st h) run) en) (VPair Q (VPair (encode 8 RW) (encode 8 ZW)))) = Some u ->
  sha_finalize h = Some (encode 8 RW) /\
  match zctx RW Q with Some c => sha_finalize c | None => None end = Some (encode 8 ZW).
Proof.
  intros HR HZ Hu. rewrite main_final_shape in Hu. cbn [eval] in Hu.
  destruct (eval w ID_t _) as [r0|]; [|discriminate Hu].
  destruct (eval w n25889 _) as [u1|] eqn:E1; [|discriminate Hu].
  destruct (eval w n25891 _) as [u2|] eqn:E2; [|discriminate Hu].
  split.
  - apply (eqv_ok w n25865 (Drop (Drop (Take Iden))) _ _ RW) in E1; [| reflexivity | exact HR |].
    + cbv [n25865] in E1. cbn [eval jet_sem get_path] in E1. exact E1.
    + intros d Hd. cbv [n25865] in Hd. cbn [eval jet_sem] in Hd. exact (finalize_word _ _ Hd).
  - apply (eqv_ok w n25887 (Drop (Drop (Drop Iden))) _ _ ZW) in E2; [| reflexivity | exact HZ |].
    + rewrite (n25887_ctx w _ _ _ (VPair (encode 8 RW) (encode 8 ZW)) RW eq_refl) in E2. exact E2.
    + intros d Hd. rewrite (n25887_ctx w _ _ _ (VPair (encode 8 RW) (encode 8 ZW)) RW eq_refl) in Hd.
      destruct (zctx RW Q) as [c|]; [exact (finalize_word _ _ Hd) | discriminate Hd].
Qed.

(** * [main]'s run: what acceptance implies

    Copied from groth16-bn254/theories/Main/Impl.v (commit 76f11f9 of this branch).  What changed: main is
    [Generated.MainTop.main_top], main's own text (tools/top2rocq.py) with its setup, loop, final and range parts
    the constants of the modules proven about them, not a term written by hand ([main_with B]); the binding is
    proven ([main_bind_spec], the model has [sig_all_hash] as the section variable sighash, D-A-01) and the
    padding is part of the term ([main_pad], [pad_indep]).

    main = comp w_in (comp (pair (comp (pair (comp (take iden) [main_check]) [main_bind]) unit) [main_pad]) unit).
    w_in's value is (main's input, e): the input [input_of E X RW ZW] (the public input X, the 14 elements −A, B,
    C, a_c, r's and z's words) and a word e, the sibling of the binding's Merkle path.  [main_impl]: a run of
    main that succeeds has the facts of [impl_spec]. *)

From Stdlib Require Import List ZArith Lia String.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets Simplicity.Term.
From BLS12381 Require Import Generated.MainTop.
Import ListNotations. Open Scope Z_scope.

(** ** main's parts *)

Definition main_check : term :=
  Comp (Pair (Comp (Pair Generated.MainSetup.main_setup (Drop (Drop Iden)))
                   (Comp (Pair (Pair Generated.MainLoop.n25176 (Take (Drop Iden))) (Pair wq (Drop Iden)))
                         Generated.MainFinal.main_final))
             Generated.MainRange.n25909) Unit.

Definition main_bind (sighash : Z) : term := Comp (Pair (n25914 sighash) (Take (Take Iden))) n25918.

Definition pad_part (sel : term) (wpad pad : term) : term :=
  Comp (Pair sel Unit) (Case (Drop Unit) (Drop (Comp wpad pad))).

Definition main_pad : term :=
  Comp wpsel (Comp (Pair (pad_part (Drop (Drop (Drop (Drop Iden)))) wpad0 PAD0)
    (Pair (pad_part (Drop (Drop (Drop (Take Iden)))) wpad1 PAD1)
    (Pair (pad_part (Drop (Drop (Take (Drop Iden)))) wpad2 PAD2)
    (Pair (pad_part (Drop (Drop (Take (Take Iden)))) wpad3 PAD3)
    (Pair (pad_part (Drop (Take (Drop (Drop Iden)))) wpad4 PAD4)
    (Pair (pad_part (Drop (Take (Drop (Take Iden)))) wpad5 PAD5)
    (Pair (pad_part (Drop (Take (Take (Drop Iden)))) wpad6 PAD6)
    (Pair (pad_part (Drop (Take (Take (Take Iden)))) wpad7 PAD7)
    (Pair (pad_part (Take (Drop (Drop (Drop Iden)))) wpad8 PAD8)
    (Pair n25923 (Pair n25925 (Pair n25927 (Pair n25929 (Pair n25931 (Pair n25933 n25935))))))))))))))) Unit).

Lemma main_top_shape sighash :
  main_top sighash =
    Comp w_in (Comp (Pair (Comp (Pair (Comp (Take Iden) main_check) (main_bind sighash)) Unit) main_pad) Unit).
Proof. reflexivity. Qed.

(** ** The padding (A11 box 1)

    The padding ([fflonk.verifier.Padding]) checks the witness nodes wpsel and wpad0 .. wpad8 only: its run does
    not read main's input ([pad_indep], its first step is the witness wpsel) nor any other witness node
    ([pad_names]); its result is dropped (the [unit] after the pair).  So it succeeds or fails independently of
    the check, and changes no value the check reads. *)

Fixpoint wnames (t : term) : list string :=
  match t with
  | Witness n => [n]
  | InjL s | InjR s | Take s | Drop s => wnames s
  | Comp s u | Case s u | Pair s u => wnames s ++ wnames u
  | _ => []
  end.

Lemma eval_names (w w' : env) t :
  (forall n, In n (wnames t) -> w n = w' n) -> forall a, eval w t a = eval w' t a.
Proof.
  induction t as [| |s IH|s IH|s IH|s IH|s IHs u IHu|s IHs u IHu|s IHs u IHu| | |n]; cbn [wnames]; intros H a;
    try reflexivity.
  1-4: specialize (IH H); cbn [eval]; destruct a; try reflexivity; rewrite ?IH; reflexivity.
  1-3: assert (Hs : forall n, In n (wnames s) -> w n = w' n) by (intros n Hn; apply H, in_or_app; tauto);
       assert (Hu : forall n, In n (wnames u) -> w n = w' n) by (intros n Hn; apply H, in_or_app; tauto).
  - cbn [eval]. rewrite (IHs Hs). destruct (eval w' s a); [apply (IHu Hu)|reflexivity].
  - cbn [eval]. destruct a as [| | |x c]; try reflexivity.
    destruct x; try reflexivity; [apply (IHs Hs) | apply (IHu Hu)].
  - cbn [eval]. rewrite (IHs Hs), (IHu Hu). reflexivity.
  - cbn [eval]. apply H. left. reflexivity.
Qed.

Definition PAD_NAMES : list string :=
  ["wpsel"; "wpad0"; "wpad1"; "wpad2"; "wpad3"; "wpad4"; "wpad5"; "wpad6"; "wpad7"; "wpad8"]%string.

Lemma pad_wnames : forall n, In n (wnames main_pad) -> In n PAD_NAMES.
Proof.
  intros n Hn.
  assert (Hc : forallb (fun m => existsb (String.eqb m) PAD_NAMES) (wnames main_pad) = true) by (vm_compute; reflexivity).
  apply (proj1 (forallb_forall _ _) Hc) in Hn.
  apply existsb_exists in Hn. destruct Hn as (m & Hm & Hmn). apply String.eqb_eq in Hmn. subst m. exact Hm.
Qed.

Lemma pad_names (w w' : env) :
  (forall n, In n PAD_NAMES -> w n = w' n) -> forall a, eval w main_pad a = eval w' main_pad a.
Proof. intros H. apply eval_names. intros n Hn. apply H, pad_wnames, Hn. Qed.

Lemma pad_indep w a a' : eval w main_pad a = eval w main_pad a'.
Proof. reflexivity. Qed.

(** A run of main that succeeds: w_in's value V, the check on its input part, and the binding on V, succeed. *)
Lemma main_top_run sighash w u :
  eval w (main_top sighash) VUnit = Some u ->
  exists V, w "w_in"%string = Some V /\
    (exists c, eval w (Comp (Take Iden) main_check) V = Some c) /\
    (exists b, eval w (main_bind sighash) V = Some b) /\ (exists d, eval w main_pad V = Some d).
Proof.
  rewrite main_top_shape. intros H.
  apply eval_comp_some in H as (V & HV & H). cbn [eval w_in] in HV.
  apply eval_comp_some in H as (P & HP & _).
  apply eval_pair_some in HP as (c & d & Hc & Hd & _).
  apply eval_comp_some in Hc as (cb & Hcb & _).
  apply eval_pair_some in Hcb as (c1 & b & Hc1 & Hb & _).
  exists V. split; [exact HV|]. split; [eauto|]. split; eauto.
Qed.

(** ** The binding (A11 box 2)

    [main_bind] = comp (pair n25914 (take (take iden))) n25918 on w_in's value (input, e), as
    [core.binding.root_check] with one sibling: n25914 is SHA-256 of the 64 bytes sighash ‖ e (the
    [sha_256_iv] midstate, a [sha_256_block] of the two words, a second of the padding block [PAD64]), n25918
    compares the input's first word X with it, its top 3 bits cleared by [and_8] with 0x1f on its top byte
    ([mask_eval]).  So X = [bound_x sighash e] = SHA-256(sighash ‖ e) mod 2^253 ([main_bind_spec]), the
    public signal of [binding.bound_signal]. *)

Ltac bits_tac :=
  apply Z.bits_inj'; intros ?i ?Hi;
  repeat first [rewrite Z.testbit_mod_pow2 by lia | rewrite Z.div_pow2_bits by lia | rewrite Z.land_spec
               | rewrite Z.testbit_ones by lia];
  repeat match goal with |- context [?x <? ?y] => destruct (Z.ltb_spec x y) end;
  repeat match goal with |- context [?x <=? ?y] => destruct (Z.leb_spec x y) end;
  cbn [andb]; rewrite ?Bool.andb_true_r, ?Bool.andb_false_r; try reflexivity; try lia; try (f_equal; lia).

Lemma m3 : modulus 3 = 2 ^ 8. Proof. reflexivity. Qed.
Lemma m4 : modulus 4 = 2 ^ 16. Proof. reflexivity. Qed.
Lemma m5 : modulus 5 = 2 ^ 32. Proof. reflexivity. Qed.
Lemma m6 : modulus 6 = 2 ^ 64. Proof. reflexivity. Qed.
Lemma m7 : modulus 7 = 2 ^ 128. Proof. reflexivity. Qed.

(** A 256-bit word as main's binding reads it: its top byte, the next byte, 16, 32, 64 and 128 bits. *)
Lemma encode8_tree a :
  encode 8 a =
    VPair (VPair (VPair (VPair (VPair (encode 3 ((a / 2 ^ 248) mod 2 ^ 8)) (encode 3 (a / 2 ^ 240)))
      (encode 4 (a / 2 ^ 224))) (encode 5 (a / 2 ^ 192))) (encode 6 (a / 2 ^ 128))) (encode 7 a).
Proof.
  rewrite (encode_S 7 a), (encode_S 6 (a / modulus 7)), (encode_S 5 (a / modulus 7 / modulus 6)),
    (encode_S 4 (a / modulus 7 / modulus 6 / modulus 5)), (encode_S 3 (a / modulus 7 / modulus 6 / modulus 5 / modulus 4)).
  rewrite m3, m4, m5, m6, m7, !Z.div_div by lia. rewrite <- m3, encode_mod. reflexivity.
Qed.

Lemma enc_low k a j n :
  0 <= j -> j + bits k <= n -> encode k (a / 2 ^ j) = encode k ((a mod 2 ^ n) / 2 ^ j).
Proof.
  intros Hj Hn. rewrite <- (encode_mod k (a / 2 ^ j)), <- (encode_mod k ((a mod 2 ^ n) / 2 ^ j)).
  unfold modulus. pose proof (bits_pos k). apply (f_equal (encode k)). bits_tac.
Qed.

Lemma mask_eval w a X :
  0 <= X < 2 ^ 256 -> eval w n25917 (VPair (encode 8 a) (encode 8 X)) = Some (bit (X =? a mod 2 ^ 253)).
Proof.
  intros HX. unfold n25917, n25916, k25915. rewrite encode8_tree. cbn [eval].
  pose proof (Z.mod_pos_bound (a / 2 ^ 248) (2 ^ 8) ltac:(lia)).
  rewrite and_8_words by lia.
  assert (Hb : 0 <= a mod 2 ^ 253 < 2 ^ 256) by (pose proof (Z.mod_pos_bound a (2 ^ 253)); lia).
  rewrite <- (eq_256_words X (a mod 2 ^ 253) HX Hb), (encode8_tree (a mod 2 ^ 253)).
  apply (f_equal (jet_sem Eq256)).
  repeat match goal with |- VPair _ _ = VPair _ _ => apply f_equal2 end; [reflexivity|..].
  - rewrite <- (encode_mod 3 (Z.land _ _)), <- (encode_mod 3 ((a mod _ / _) mod _)). rewrite m3. apply (f_equal (encode 3)). change 31 with (Z.ones 5). bits_tac.
  - apply enc_low; cbn; lia.
  - apply enc_low; cbn; lia.
  - apply enc_low; cbn; lia.
  - apply enc_low; cbn; lia.
  - rewrite <- (Z.div_1_r a) at 1. rewrite <- (Z.div_1_r (a mod 2 ^ 253)). change 1 with (2 ^ 0). apply enc_low; cbn; lia.
Qed.

(** ** SHA-256 of 64 bytes is two compressions *)

Lemma words_mod h : words 8 (h mod 2 ^ 256) = words 8 h.
Proof.
  unfold words. apply map_ext_in. intros i Hi. apply in_seq in Hi.
  change mask32 with (Z.ones 32). rewrite !Z.land_ones, !Z.shiftr_div_pow2 by lia. bits_tac.
Qed.

Lemma compress_mod h b : compress (h mod 2 ^ 256) b = compress h b.
Proof. unfold compress. rewrite words_mod. reflexivity. Qed.

Definition PAD64 : Z :=
  0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200.

Lemma sha256_64 m : sha256 m 64 = compress (compress IV m) PAD64.
Proof.
  unfold sha256, absorb_all. change (Z.to_nat (64 / 64)) with 1%nat. cbn [absorb].
  change (64 <? 64) with false. cbv beta iota zeta. change (8 * (64 - 64)) with 0.
  rewrite Z.shiftr_0_r. change (Z.ones 0) with 0. rewrite Z.land_0_r. change (Z.to_nat (0 / 64)) with 0%nat.
  cbn [absorb]. unfold finish. cbv beta iota zeta.
  match goal with |- context [absorb_all ?h ?d ?l] => change d with PAD64; change l with 64 end.
  unfold absorb_all. change (Z.to_nat (64 / 64)) with 1%nat. cbn [absorb].
  change (64 <? 64) with false. cbv beta iota zeta. change (8 * (64 - 64)) with 0.
  rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma sha_block_words h x y :
  jet_sem Sha256Block (VPair (encode 8 h) (VPair (encode 8 x) (encode 8 y))) =
    Some (encode 8 (compress (h mod 2 ^ 256) ((x mod 2 ^ 256) * 2 ^ 256 + y mod 2 ^ 256))).
Proof.
  cbn [jet_sem]. rewrite decode_encode, (decode_S 8), !decode_encode, modulus_8. reflexivity.
Qed.

Lemma sha_block_pad h :
  jet_sem Sha256Block (VPair (encode 8 h) (encode 9 PAD64)) = Some (encode 8 (compress (h mod 2 ^ 256) PAD64)).
Proof. cbn [jet_sem]. rewrite !decode_encode, modulus_8. reflexivity. Qed.

(** ** The binding (A11 box 2) *)

Definition bound_x (sighash e : Z) : Z := Z.land (sha256 ((sighash mod 2 ^ 256) * 2 ^ 256 + e) 64) (Z.ones 253).

Theorem main_bind_spec sighash w X R e b :
  0 <= X < 2 ^ 256 -> 0 <= e < 2 ^ 256 ->
  eval w (main_bind sighash) (VPair (VPair (encode 8 X) R) (encode 8 e)) = Some b -> X = bound_x sighash e.
Proof.
  intros HX He H. unfold main_bind, n25918, n25914, n25912, n25911, n25910, k25913 in H. cbn [eval] in H.
  rewrite sha_256_iv_unit, sha_block_words in H. fold PAD64 in H. rewrite sha_block_pad, mask_eval in H by exact HX.
  destruct (Z.eqb_spec X ((compress (compress (IV mod 2 ^ 256) ((sighash mod 2 ^ 256) * 2 ^ 256 + e mod 2 ^ 256)
                             mod 2 ^ 256) PAD64) mod 2 ^ 253)) as [E|E]; [|discriminate H].
  rewrite E, !compress_mod, (Z.mod_small e) by exact He. unfold bound_x. rewrite sha256_64, Z.land_ones by lia.
  reflexivity.
Qed.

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

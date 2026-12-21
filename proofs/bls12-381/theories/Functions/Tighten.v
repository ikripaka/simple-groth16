(** * The checks at the head of a body: from a successful run to the input's tighter bounds (A8, D-A-13)

    A step body (and [QCHUNK]) begins with the 2^384 checks of its witness elements ([PairingCheck.topz]): in the
    IR, [BComp (BPair (BComp checks BUnit) X) Y] with [checks] a tree of [BAny] check terms.  The checker
    ([Cert/IR.v]) assumes their result: the input [stepX_in] gives those elements a second word below 2^128.
    [tighten]: if the body succeeds on [stepX_raw] (the same input, those words only below 2^256), the input
    matches [stepX_in].  The tactics find each check's word by evaluating the check's selectors on the input, so
    no path is written by hand. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
Import ListNotations.
Open Scope Z_scope.

Lemma matches_pair_inv rho v A B :
  matches rho v (APair A B) -> exists a b, v = VPair a b /\ matches rho a A /\ matches rho b B.
Proof. destruct v; cbn [matches]; try contradiction. intros [H1 H2]. eauto. Qed.

Lemma matches_pair_intro rho a b A B : matches rho a A -> matches rho b B -> matches rho (VPair a b) (APair A B).
Proof. intros H1 H2. split; assumption. Qed.

(** Split a pair's [matches] through these lemmas, never by [destruct] or [cbn [matches]] on it: then the parts'
    types keep the constant [matches], and the kernel does not compare the unfolded fixpoint with it at [Qed]
    (100 s against 0.006 s for [StepOk.run_keep], D-A-17). *)
Lemma matches_pair rho a b A B : matches rho (VPair a b) (APair A B) -> matches rho a A /\ matches rho b B.
Proof. exact (fun H => H). Qed.

(** The checks of a run [He : eval w (compile ir) v = Some r] succeeded: one hypothesis per check term. *)
Ltac checks_of He :=
  let H := fresh "Hk" in
  destruct (eval_first _ _ _ _ _ _ He) as [? H]; cbn [compile] in H;
  apply eval_comp_some in H as (? & H & _);
  repeat match goal with Hp : eval _ (Pair _ _) _ = Some _ |- _ => apply eval_pair_some in Hp as ([? ?] & [? ?]) end.

(** Unfold an input's [els] into its elements. *)
Ltac els_cbv :=
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 Nat.add repeat]; cbn [fst snd].
Ltac els_cbv_in H :=
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 Nat.add repeat] in H; cbn [fst snd] in H.

(** Destructure [matches] of a value into its elements: the value becomes a tree of [elem X0 X1]. *)
Ltac destr_matches :=
  repeat match goal with
  | H : matches _ ?v (APair _ _) |- _ =>
      is_var v; let a := fresh "v" in let b := fresh "v" in let H1 := fresh "Hm" in let H2 := fresh "Hm" in
      apply matches_pair_inv in H as (a & b & -> & H1 & H2)
  | H : matches _ ?v (AElem _ _ _) |- _ =>
      is_var v; cbn [matches] in H; unfold melem in H;
      let X0 := fresh "X" in let X1 := fresh "X" in destruct H as (X0 & X1 & -> & ? & ? & ? & ? & ?)
  end.

(** From a check's success [E : eval w n v = Some u], the bound of its word: [Y < 2^128]. *)
Ltac topz_fact E :=
  match type of E with
  | eval ?w ?n ?v = Some ?u =>
      let t := eval cbv delta [n] in n in
      let t := eval cbv delta in t in
      match t with
      | Comp (Comp (Pair (Comp ?s1 _) (Comp ?s2 _)) _) _ =>
          let a := eval cbn [eval elem] in (eval w s1 v) in
          match a with
          | context [encode 8 ?Y] =>
              assert (Y < 2 ^ 128);
              [ refine (topz_ok2 w s1 s2 v Y u _ _ _ E);
                [ lia
                | cbn [eval elem]; rewrite (encode_S 7 Y), (encode_S 6 (Y / modulus 7)); cbn [eval]; reflexivity
                | cbn [eval elem]; rewrite (encode_S 7 Y), (encode_S 6 (Y / modulus 7)); cbn [eval]; reflexivity ]
              | clear E ]
          end
      end
  end.

Ltac topz_facts :=
  repeat match goal with E : eval _ ?n _ = Some _ |- _ => progress (topz_fact E) end.

(** The goal [matches rho (tree of elem) A], each element's facts in the context. *)
Ltac rebuild :=
  unfold UB, TOP in *; cbn [fst snd] in *;
  repeat apply matches_pair_intro; cbn [matches];
  match goal with
  | |- melem _ (elem ?X0 ?X1) _ _ _ =>
      unfold melem; exists X0, X1; split; [reflexivity |];
      repeat match goal with |- _ /\ _ => split end;
      first [ assumption
            | match goal with H : X1 < 2 ^ 128 |- X1 <= _ => clear - H; lia end
            | lia ]
  end.

(** The whole tightening: [He] the run, [Hm] the raw input's [matches]; the goal the tight input's. *)
Ltac tighten He Hm raw tight :=
  checks_of He; unfold raw in Hm; els_cbv_in Hm; destr_matches; topz_facts; clear He;
  unfold tight; els_cbv; rebuild.

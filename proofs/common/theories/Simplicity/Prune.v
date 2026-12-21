(** * A spend's program: what it computes, pruning, witness names, and its CMR

    A Simplicity contract commits to a CMR.  The program a spend carries ([MerkleRoot.rterm]) may differ from
    the committed one: branches of [case] the run does not take are pruned to [assertl]/[assertr] with their
    CMR, sharing may differ, and each witness node carries its own value.  This file relates such a program
    to a program of the model ([Term.term], whose witness nodes are looked up by name), in three steps:

    - [cmr_prunes]: if the spend's program P has the CMR of a program Q of the model, then P is Q pruned
      ([pr P Q]), or the walk [coll] down P and Q stops at two nodes with different headers and the same CMR:
      a collision of the CMR's node hash, found from P (a SHA-256 collision, as every node hash is a SHA-256
      compression of its header; labelled axiom 4 of the roadmaps is that nobody can produce one).
    - [prt_eval]: a pruned program that succeeds gives the same result as the unpruned one, with the witness
      environment [wenv] read off the spend's values by name, provided each name occurs once in the unpruned
      program's tree ([tnames] has no duplicate): then a value per occurrence is a value per name.
    - [spend_sound]: both, for a program of the model whose one [sig_all_hash] node sits at a known path (the
      model writes that node as the constant [sighash], [Jets.v]).

    [reval] is Simplicity's semantics for the spend's program, untyped as [Term.eval]: [assertl]/[assertr] fail
    on the pruned side, [fail] fails, [sig_all_hash] is the transaction's hash [sh], and the nodes the model
    leaves out (disconnect, the jets [Jets.v] does not model) behave as any [ox] says.  Every statement holds
    for every [ox] and every table [ocmr] of the other jets' CMRs. *)

From Stdlib Require Import ZArith List String Uint63.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.MerkleRoot.
Import ListNotations.

(** ** What a spend's program computes *)

Section Reval.
Variable ox : rterm -> value -> option value.
Variable sh : Z.

Fixpoint reval (t : rterm) (a : value) {struct t} : option value :=
  match t with
  | RIden => Some a
  | RUnit => Some VUnit
  | RInjL s => option_map VInl (reval s a)
  | RInjR s => option_map VInr (reval s a)
  | RTake s => match a with VPair x _ => reval s x | _ => None end
  | RDrop s => match a with VPair _ y => reval s y | _ => None end
  | RComp s u => match reval s a with Some b => reval u b | None => None end
  | RCase s u =>
      match a with
      | VPair (VInl x) c => reval s (VPair x c)
      | VPair (VInr y) c => reval u (VPair y c)
      | _ => None
      end
  | RPair s u =>
      match reval s a, reval u a with
      | Some b, Some c => Some (VPair b c)
      | _, _ => None
      end
  | RAssertL s _ => match a with VPair (VInl x) c => reval s (VPair x c) | _ => None end
  | RAssertR _ u => match a with VPair (VInr y) c => reval u (VPair y c) | _ => None end
  | RFail _ _ => None
  | RDisconnect _ _ => ox t a
  | RWitness v => Some v
  | RJet j => jet_sem j a
  | RSig => match a with VUnit => Some (encode 8 sh) | _ => None end
  | RXJet _ => ox t a
  | RWord k x => match a with VUnit => Some (encode k x) | _ => None end
  end.
End Reval.

(** ** Pruning, against a program of the model *)

(** [prt sh P t]: the spend's program P is t with some branches of case pruned, its witness values filled in,
    and t's constant [sh] at [Const 8 sh] possibly as the jet sig_all_hash. *)
Inductive prt (sh : Z) : rterm -> term -> Prop :=
| prt_iden : prt sh RIden Iden
| prt_unit : prt sh RUnit Unit
| prt_injl p s : prt sh p s -> prt sh (RInjL p) (InjL s)
| prt_injr p s : prt sh p s -> prt sh (RInjR p) (InjR s)
| prt_take p s : prt sh p s -> prt sh (RTake p) (Take s)
| prt_drop p s : prt sh p s -> prt sh (RDrop p) (Drop s)
| prt_comp p q s u : prt sh p s -> prt sh q u -> prt sh (RComp p q) (Comp s u)
| prt_case p q s u : prt sh p s -> prt sh q u -> prt sh (RCase p q) (Case s u)
| prt_pair p q s u : prt sh p s -> prt sh q u -> prt sh (RPair p q) (Pair s u)
| prt_assertl p h s u : prt sh p s -> prt sh (RAssertL p h) (Case s u)
| prt_assertr h q s u : prt sh q u -> prt sh (RAssertR h q) (Case s u)
| prt_wit v n : prt sh (RWitness v) (Witness n)
| prt_jet j : prt sh (RJet j) (Jet j)
| prt_word k x : prt sh (RWord k x) (Const k x)
| prt_sig : prt sh RSig (Const 8 sh).

(** The spend's witness values, with the names of the nodes they stand at. *)
Fixpoint wits (P : rterm) (t : term) : list (string * value) :=
  match P, t with
  | RWitness v, Witness n => [(n, v)]
  | RInjL p, InjL s | RInjR p, InjR s | RTake p, Take s | RDrop p, Drop s => wits p s
  | RComp p q, Comp s u | RCase p q, Case s u | RPair p q, Pair s u => wits p s ++ wits q u
  | RAssertL p _, Case s _ => wits p s
  | RAssertR _ q, Case _ u => wits q u
  | _, _ => []
  end.

(** The names of t's witness nodes, one per occurrence in t's tree. *)
Fixpoint tnames (t : term) : list string :=
  match t with
  | Witness n => [n]
  | InjL s | InjR s | Take s | Drop s => tnames s
  | Comp s u | Case s u | Pair s u => tnames s ++ tnames u
  | _ => []
  end.

Fixpoint lookup (n : string) (l : list (string * value)) : option value :=
  match l with
  | [] => None
  | (m, v) :: l' => if String.eqb n m then Some v else lookup n l'
  end.

(** The witness environment a spend gives: each name's value at its occurrence. *)
Definition wenv (P : rterm) (t : term) : env := fun n => lookup n (wits P t).

Lemma in_app_l {A} (l l' : list A) x : In x l -> In x (l ++ l').
Proof. intro; apply in_or_app; left; assumption. Qed.
Lemma in_app_r {A} (l l' : list A) x : In x l' -> In x (l ++ l').
Proof. intro; apply in_or_app; right; assumption. Qed.

Lemma prt_eval ox sh w P t :
  prt sh P t -> (forall n v, In (n, v) (wits P t) -> w n = Some v) ->
  forall a b, reval ox sh P a = Some b -> eval w t a = Some b.
Proof.
  induction 1 as [| | p s _ IH | p s _ IH | p s _ IH | p s _ IH | p q s u _ IH1 _ IH2
                  | p q s u _ IH1 _ IH2 | p q s u _ IH1 _ IH2 | p h s u _ IH | h q s u _ IH | v n | j | k x |];
    cbn [wits]; intros Hw a b Hr; cbn [reval] in Hr; cbn [eval].
  - exact Hr.
  - exact Hr.
  - destruct (reval ox sh p a) as [c|] eqn:E; [|discriminate].
    rewrite (IH Hw _ _ E). exact Hr.
  - destruct (reval ox sh p a) as [c|] eqn:E; [|discriminate].
    rewrite (IH Hw _ _ E). exact Hr.
  - destruct a; try discriminate. exact (IH Hw _ _ Hr).
  - destruct a; try discriminate. exact (IH Hw _ _ Hr).
  - destruct (reval ox sh p a) as [c|] eqn:E; [|discriminate].
    rewrite (IH1 (fun n v H => Hw n v (in_app_l _ _ _ H)) _ _ E).
    exact (IH2 (fun n v H => Hw n v (in_app_r _ _ _ H)) _ _ Hr).
  - destruct a as [| | |x c]; try discriminate. destruct x; try discriminate.
    + exact (IH1 (fun n v H => Hw n v (in_app_l _ _ _ H)) _ _ Hr).
    + exact (IH2 (fun n v H => Hw n v (in_app_r _ _ _ H)) _ _ Hr).
  - destruct (reval ox sh p a) as [c|] eqn:E1; [|discriminate].
    destruct (reval ox sh q a) as [d|] eqn:E2; [|discriminate].
    rewrite (IH1 (fun n v H => Hw n v (in_app_l _ _ _ H)) _ _ E1).
    rewrite (IH2 (fun n v H => Hw n v (in_app_r _ _ _ H)) _ _ E2). exact Hr.
  - destruct a as [| | |x c]; try discriminate. destruct x; try discriminate. exact (IH Hw _ _ Hr).
  - destruct a as [| | |x c]; try discriminate. destruct x; try discriminate. exact (IH Hw _ _ Hr).
  - rewrite (Hw n v (or_introl eq_refl)). exact Hr.
  - exact Hr.
  - exact Hr.
  - exact Hr.
Qed.

(** ** Each name once: a value per occurrence is a value per name *)

Lemma NoDup_app_disj {A} (l l' : list A) x : NoDup (l ++ l') -> In x l -> ~ In x l'.
Proof.
  induction l as [|y l IH]; cbn; [tauto|].
  intros Hn [<-|Hx] Hx'; inversion Hn as [|? ? Hy Hn']; subst.
  - apply Hy, in_app_r, Hx'.
  - exact (IH Hn' Hx Hx').
Qed.

Lemma prt_names sh P t :
  prt sh P t -> incl (map fst (wits P t)) (tnames t) /\ (NoDup (tnames t) -> NoDup (map fst (wits P t))).
Proof.
  induction 1; cbn [wits tnames map fst];
    try solve [split; [intros ? []|constructor] | assumption].
  all: try (rewrite map_app; destruct IHprt1 as [I1 N1], IHprt2 as [I2 N2]; split;
    [ intros y Hy; apply in_app_or in Hy as [Hy|Hy]; [apply in_app_l, I1, Hy | apply in_app_r, I2, Hy]
    | intros Hn; apply NoDup_app;
      [ apply N1, (NoDup_app_remove_r _ _ Hn) | apply N2, (NoDup_app_remove_l _ _ Hn)
      | intros y Hy Hy'; exact (NoDup_app_disj _ _ _ Hn (I1 _ Hy) (I2 _ Hy')) ] ]).
  - destruct IHprt as [I N]. split; [intros y Hy; apply in_app_l, I, Hy|].
    intros Hn; apply N, (NoDup_app_remove_r _ _ Hn).
  - destruct IHprt as [I N]. split; [intros y Hy; apply in_app_r, I, Hy|].
    intros Hn; apply N, (NoDup_app_remove_l _ _ Hn).
  - split; [intros y [<-|[]]; left; reflexivity | intros _; constructor; [intros []|constructor]].
Qed.

Lemma lookup_in n v l : NoDup (map fst l) -> In (n, v) l -> lookup n l = Some v.
Proof.
  induction l as [|[m x] l IH]; cbn; [intros _ []|].
  intros Hn [E|Hi].
  - injection E as -> ->. rewrite String.eqb_refl. reflexivity.
  - inversion Hn as [|? ? Hm Hn']; subst.
    destruct (String.eqb_spec n m) as [->|_]; [|exact (IH Hn' Hi)].
    exfalso; apply Hm. change m with (fst (m, v)). apply in_map, Hi.
Qed.

Theorem prt_eval_names ox sh P t :
  prt sh P t -> NoDup (tnames t) ->
  forall a b, reval ox sh P a = Some b -> eval (wenv P t) t a = Some b.
Proof.
  intros Hp Hn. apply (prt_eval ox sh _ _ _ Hp).
  intros n v Hi. apply lookup_in; [apply (proj2 (prt_names _ _ _ Hp) Hn) | exact Hi].
Qed.

(** A boolean check of [NoDup], to run on a program's names. *)
Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | n :: l' => negb (existsb (String.eqb n) l') && nodupb l'
  end.
Lemma nodupb_ok l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|n l IH]; cbn; [constructor|].
  intros H. apply andb_prop in H as [H1 H2]. constructor; [|exact (IH H2)].
  intros Hi. destruct (existsb (String.eqb n) l) eqn:E; [discriminate|].
  rewrite <- Bool.not_true_iff_false, existsb_exists in E. apply E.
  exists n. split; [exact Hi | apply String.eqb_refl].
Qed.

(** ** The model's programs as a spend carries them *)

(** A program of the model, unpruned, with no witness value (the CMR does not read it). *)
Fixpoint lift (t : term) : rterm :=
  match t with
  | Iden => RIden
  | Unit => RUnit
  | InjL s => RInjL (lift s)
  | InjR s => RInjR (lift s)
  | Take s => RTake (lift s)
  | Drop s => RDrop (lift s)
  | Comp s u => RComp (lift s) (lift u)
  | Case s u => RCase (lift s) (lift u)
  | Pair s u => RPair (lift s) (lift u)
  | Jet j => RJet j
  | Const k x => RWord k x
  | Witness _ => RWitness VUnit
  end.

(** Paths in a tree: [false] for the only or the left child, [true] for the right one. *)
Fixpoint at_path (p : list bool) (t : term) : option term :=
  match p, t with
  | [], _ => Some t
  | false :: p', (InjL s | InjR s | Take s | Drop s) => at_path p' s
  | false :: p', (Comp s _ | Case s _ | Pair s _) => at_path p' s
  | true :: p', (Comp _ u | Case _ u | Pair _ u) => at_path p' u
  | _, _ => None
  end.

(** [subst p r P]: P with its subterm at p replaced by r. *)
Fixpoint subst (p : list bool) (r P : rterm) : rterm :=
  match p, P with
  | [], _ => r
  | false :: p', RInjL s => RInjL (subst p' r s)
  | false :: p', RInjR s => RInjR (subst p' r s)
  | false :: p', RTake s => RTake (subst p' r s)
  | false :: p', RDrop s => RDrop (subst p' r s)
  | false :: p', RComp s u => RComp (subst p' r s) u
  | false :: p', RCase s u => RCase (subst p' r s) u
  | false :: p', RPair s u => RPair (subst p' r s) u
  | true :: p', RComp s u => RComp s (subst p' r u)
  | true :: p', RCase s u => RCase s (subst p' r u)
  | true :: p', RPair s u => RPair s (subst p' r u)
  | _, _ => P
  end.

(** The committed program of a model's program t whose node at p is sig_all_hash. *)
Definition commit (p : list bool) (t : term) : rterm := subst p RSig (lift t).

(** [pr P Q]: the spend's program P is Q pruned, with any witness values. *)
Inductive pr : rterm -> rterm -> Prop :=
| pr_iden : pr RIden RIden
| pr_unit : pr RUnit RUnit
| pr_injl p q : pr p q -> pr (RInjL p) (RInjL q)
| pr_injr p q : pr p q -> pr (RInjR p) (RInjR q)
| pr_take p q : pr p q -> pr (RTake p) (RTake q)
| pr_drop p q : pr p q -> pr (RDrop p) (RDrop q)
| pr_comp p q p' q' : pr p p' -> pr q q' -> pr (RComp p q) (RComp p' q')
| pr_case p q p' q' : pr p p' -> pr q q' -> pr (RCase p q) (RCase p' q')
| pr_pair p q p' q' : pr p p' -> pr q q' -> pr (RPair p q) (RPair p' q')
| pr_assertl p h p' q' : pr p p' -> pr (RAssertL p h) (RCase p' q')
| pr_assertr h q p' q' : pr q q' -> pr (RAssertR h q) (RCase p' q')
| pr_wit v v' : pr (RWitness v) (RWitness v')
| pr_jet j : pr (RJet j) (RJet j)
| pr_sig : pr RSig RSig
| pr_word k x : pr (RWord k x) (RWord k x).

Lemma pr_lift sh P t : pr P (lift t) -> prt sh P t.
Proof.
  revert P; induction t; cbn [lift]; intros P H; inversion H; subst; constructor; auto.
Qed.

Lemma pr_commit sh p t P :
  at_path p t = Some (Const 8 sh) -> pr P (commit p t) -> prt sh P t.
Proof.
  unfold commit. revert p P; induction t; intros [|[|] p] P Ha H; cbn [at_path] in Ha;
    try discriminate Ha; cbn [subst lift] in H.
  all: try (injection Ha as -> ->; inversion H; constructor).
  all: inversion H; subst; constructor; eauto using pr_lift.
Qed.

(** ** Equal CMRs: pruned, or a collision *)

Definition hash_eq_dec (a b : hash) : {a = b} + {a <> b}.
Proof. decide equality; apply Uint63.eqs. Defined.
Definition jet_eq_dec (a b : jet) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition header_eq_dec (a b : header) : {a = b} + {a <> b}.
Proof.
  decide equality; first [apply hash_eq_dec | apply jet_eq_dec | apply N.eq_dec | apply Nat.eq_dec
                         | apply Z.eq_dec].
Defined.

Section Coll.
Variable ocmr : N -> hash.

(** Walk P and Q together while their headers agree; at the first two nodes that differ, return their
    headers. *)
Fixpoint coll (P Q : rterm) : option (header * header) :=
  if header_eq_dec (header_of ocmr P) (header_of ocmr Q) then
    match P, Q with
    | RInjL p, RInjL q | RInjR p, RInjR q | RTake p, RTake q | RDrop p, RDrop q => coll p q
    | RComp p1 p2, RComp q1 q2 | RCase p1 p2, RCase q1 q2 | RPair p1 p2, RPair q1 q2 =>
        match coll p1 q1 with Some c => Some c | None => coll p2 q2 end
    | RAssertL p _, RCase q _ => coll p q
    | RAssertR _ p, RCase _ q => coll p q
    | _, _ => None
    end
  else Some (header_of ocmr P, header_of ocmr Q).

(** [full Q]: Q has no pruned branch, fail, disconnect or jet outside the model. *)
Fixpoint full (Q : rterm) : Prop :=
  match Q with
  | RIden | RUnit | RWitness _ | RJet _ | RSig | RWord _ _ => True
  | RInjL q | RInjR q | RTake q | RDrop q => full q
  | RComp q1 q2 | RCase q1 q2 | RPair q1 q2 => full q1 /\ full q2
  | _ => False
  end.

Definition collision (P Q : rterm) : Prop :=
  exists h1 h2, coll P Q = Some (h1, h2) /\ h1 <> h2 /\ nh ocmr h1 = nh ocmr h2.

Lemma coll_some P Q h1 h2 :
  coll P Q = Some (h1, h2) -> cmr ocmr P = cmr ocmr Q -> h1 <> h2 /\ nh ocmr h1 = nh ocmr h2.
Proof.
  revert Q; induction P; intros Q Hc Hm; cbn [coll] in Hc;
    (destruct (header_eq_dec (header_of ocmr _) (header_of ocmr Q)) as [He|Hne];
     [| injection Hc as <- <-; rewrite <- !cmr_header; split; [exact Hne | exact Hm]]);
    destruct Q; try discriminate Hc; cbn [header_of] in He; try discriminate He.
  all: try (injection He as Hs; exact (IHP _ Hc Hs)).
  all: try (injection He as Hs1 Hs2;
            destruct (coll P1 Q1) as [[c1 c2]|] eqn:E;
            [ injection Hc as <- <-; exact (IHP1 _ E Hs1) | exact (IHP2 _ Hc Hs2) ]).
  all: try (injection He as Hs1 Hs2; first [exact (IHP _ Hc Hs1) | exact (IHP _ Hc Hs2)]).
Qed.

Lemma coll_none P Q : coll P Q = None -> full Q -> cmr ocmr P = cmr ocmr Q -> pr P Q.
Proof.
  revert Q; induction P; intros Q Hc HQ Hm; cbn [coll] in Hc;
    (destruct (header_eq_dec (header_of ocmr _) (header_of ocmr Q)) as [He|Hne]; [|discriminate Hc]);
    destruct Q; cbn [full] in HQ; try contradiction; cbn [header_of] in He; try discriminate He.
  all: try (injection He as Hs; constructor; exact (IHP _ Hc HQ Hs)).
  all: try (injection He as Hs1 Hs2; case HQ; intros HQ1 HQ2;
            destruct (coll P1 Q1) eqn:E; [discriminate Hc|];
            constructor; [exact (IHP1 _ E HQ1 Hs1) | exact (IHP2 _ Hc HQ2 Hs2)]).
  all: try (injection He as Hs1 Hs2; case HQ; intros HQ1 HQ2; constructor;
            first [exact (IHP _ Hc HQ1 Hs1) | exact (IHP _ Hc HQ2 Hs2)]).
  all: try (injection He as <-; constructor).
  all: try (injection He as <- <-; constructor).
  all: constructor.
Qed.

Theorem cmr_prunes P Q : full Q -> cmr ocmr P = cmr ocmr Q -> pr P Q \/ collision P Q.
Proof.
  intros HQ Hm. unfold collision. destruct (coll P Q) as [[h1 h2]|] eqn:E.
  - right. exists h1, h2. split; [reflexivity | exact (coll_some _ _ _ _ E Hm)].
  - left. exact (coll_none _ _ E HQ Hm).
Qed.
End Coll.

Lemma full_lift t : full (lift t).
Proof. induction t; cbn; tauto. Qed.

Lemma full_subst p r Q : full r -> full Q -> full (subst p r Q).
Proof.
  revert Q; induction p as [|[|] p IH]; intros Q Hr HQ; cbn [subst]; [exact Hr| |];
    destruct Q; cbn [full] in HQ |- *; try exact HQ; try (apply IH; assumption);
    destruct HQ; split; try assumption; apply IH; assumption.
Qed.

Lemma full_commit p t : full (commit p t).
Proof. apply full_subst; [exact I | apply full_lift]. Qed.


(** ** A spend of a model's program *)

(** If a spend's program P has the CMR of t committed with its sig_all_hash node at p, and runs on the
    transaction whose hash is sh, then t runs with the spend's witness values, by name, to the same result;
    or P and t's commitment hold a collision of the CMR's node hash. *)
Theorem spend_sound ox ocmr sh p t P a b :
  at_path p t = Some (Const 8 sh) -> NoDup (tnames t) ->
  cmr ocmr P = cmr ocmr (commit p t) -> reval ox sh P a = Some b ->
  eval (wenv P t) t a = Some b \/ collision ocmr P (commit p t).
Proof.
  intros Ha Hn Hm Hr.
  destruct (cmr_prunes ocmr P _ (full_commit p t) Hm) as [Hp|Hc]; [left|right; exact Hc].
  exact (prt_eval_names ox sh P t (pr_commit sh p t P Ha Hp) Hn a b Hr).
Qed.

(** * The spec commutes with morphisms of its field operations (B9)

    New.  [fmor o o' ok i]: on the elements that satisfy [ok], i carries the operations of o to those of o', and the
    equality tests agree.  Then everything the spec builds from them agrees too: the group law, the lines, the
    Miller loop, the powers ([gadd_mor] .. [final_mor]), and over a morphism of towers [tmor] the whole [verify]
    ([verify_mor]).  [Spec/ZMorph.v] applies it to the Z tower and F_p12: a computed [verify] is a fact about the
    MathComp spec.  No algebra here: it is the spec's text, read twice. *)

From Stdlib Require Import ZArith List Bool.
From BLS12381 Require Import Base.Params Spec.BLS12381 Spec.Groth16.
Import ListNotations.

Section Mor.
Context {K L : Type} (o : fops K) (o' : fops L) (ok : K -> Prop) (i : K -> L).

Record fmor : Prop := FMor {
  ok_0 : ok (f0 o); ok_1 : ok (f1 o);
  ok_add : forall a b, ok a -> ok b -> ok (fadd o a b);
  ok_sub : forall a b, ok a -> ok b -> ok (fsub o a b);
  ok_mul : forall a b, ok a -> ok b -> ok (fmul o a b);
  ok_opp : forall a, ok a -> ok (fopp o a);
  ok_inv : forall a, ok a -> ok (finv o a);
  i_0 : i (f0 o) = f0 o'; i_1 : i (f1 o) = f1 o';
  i_add : forall a b, ok a -> ok b -> i (fadd o a b) = fadd o' (i a) (i b);
  i_sub : forall a b, ok a -> ok b -> i (fsub o a b) = fsub o' (i a) (i b);
  i_mul : forall a b, ok a -> ok b -> i (fmul o a b) = fmul o' (i a) (i b);
  i_opp : forall a, ok a -> i (fopp o a) = fopp o' (i a);
  i_inv : forall a, ok a -> i (finv o a) = finv o' (i a);
  i_eqb : forall a b, ok a -> ok b -> feqb o a b = feqb o' (i a) (i b) }.

Hypothesis M : fmor.

(** [rel a a']: a is ok and a' is its image. *)
Definition rel (a : K) (a' : L) : Prop := ok a /\ i a = a'.
Definition rel2 (p : K * K) (p' : L * L) : Prop := rel (fst p) (fst p') /\ rel (snd p) (snd p').
Definition relp (P : gpt K) (P' : gpt L) : Prop :=
  match P, P' with Some p, Some p' => rel2 p p' | None, None => True | _, _ => False end.

Lemma r_1 : rel (f1 o) (f1 o'). Proof. split; [apply (ok_1 M) | apply (i_1 M)]. Qed.
Lemma r_add a b a' b' : rel a a' -> rel b b' -> rel (fadd o a b) (fadd o' a' b').
Proof. intros [Ha <-] [Hb <-]. split; [now apply (ok_add M) | now apply (i_add M)]. Qed.
Lemma r_sub a b a' b' : rel a a' -> rel b b' -> rel (fsub o a b) (fsub o' a' b').
Proof. intros [Ha <-] [Hb <-]. split; [now apply (ok_sub M) | now apply (i_sub M)]. Qed.
Lemma r_mul a b a' b' : rel a a' -> rel b b' -> rel (fmul o a b) (fmul o' a' b').
Proof. intros [Ha <-] [Hb <-]. split; [now apply (ok_mul M) | now apply (i_mul M)]. Qed.
Lemma r_opp a a' : rel a a' -> rel (fopp o a) (fopp o' a').
Proof. intros [Ha <-]. split; [now apply (ok_opp M) | now apply (i_opp M)]. Qed.
Lemma r_inv a a' : rel a a' -> rel (finv o a) (finv o' a').
Proof. intros [Ha <-]. split; [now apply (ok_inv M) | now apply (i_inv M)]. Qed.
Lemma r_eqb a b a' b' : rel a a' -> rel b b' -> feqb o a b = feqb o' a' b'.
Proof. intros [Ha <-] [Hb <-]. now apply (i_eqb M). Qed.

Local Hint Resolve r_1 r_add r_sub r_mul r_opp r_inv : frel.

Lemma r_sq a a' : rel a a' -> rel (sq o a) (sq o' a').
Proof. intros H. unfold sq. auto with frel. Qed.
Lemma r_cube a a' : rel a a' -> rel (cube o a) (cube o' a').
Proof. intros H. unfold cube, sq. auto with frel. Qed.
Lemma r_two : rel (two o) (two o'). Proof. unfold two. auto with frel. Qed.
Lemma r_three : rel (three o) (three o'). Proof. unfold three, two. auto with frel. Qed.
Local Hint Resolve r_sq r_cube r_two r_three : frel.

Lemma r_add_l p q p' q' : rel2 p p' -> rel2 q q' -> rel (gadd_l o p q) (gadd_l o' p' q').
Proof. intros [? ?] [? ?]. unfold gadd_l. auto with frel. Qed.
Lemma r_dbl_l p p' : rel2 p p' -> rel (gdbl_l o p) (gdbl_l o' p').
Proof. intros [? ?]. unfold gdbl_l. auto with frel. Qed.
Local Hint Resolve r_add_l r_dbl_l : frel.

Lemma r_aff_add p q p' q' : rel2 p p' -> rel2 q q' -> rel2 (gaff_add o p q) (gaff_add o' p' q').
Proof.
  intros Hp Hq. assert (Hl := r_add_l _ _ _ _ Hp Hq). destruct Hp, Hq.
  assert (Hx : rel (gadd_x o p q) (gadd_x o' p' q')) by (unfold gadd_x; auto with frel).
  split; cbn [fst snd gaff_add]; auto 6 with frel.
Qed.
Lemma r_aff_dbl p p' : rel2 p p' -> rel2 (gaff_dbl o p) (gaff_dbl o' p').
Proof.
  intros Hp. assert (Hl := r_dbl_l _ _ Hp). destruct Hp.
  assert (Hx : rel (gdbl_x o p) (gdbl_x o' p')) by (unfold gdbl_x; auto with frel).
  split; cbn [fst snd gaff_dbl]; auto 6 with frel.
Qed.

Lemma gneg_mor P P' : relp P P' -> relp (gneg o P) (gneg o' P').
Proof. destruct P, P'; cbn; auto. intros [? ?]. split; cbn [fst snd]; auto with frel. Qed.

Lemma gadd_mor P Q P' Q' : relp P P' -> relp Q Q' -> relp (gadd o P Q) (gadd o' P' Q').
Proof.
  destruct P as [p|], P' as [p'|]; cbn [relp]; try tauto.
  destruct Q as [q|], Q' as [q'|]; cbn [relp]; try tauto. intros Hp Hq. cbn [gadd].
  rewrite <- (r_eqb _ _ _ _ (proj1 Hp) (proj1 Hq)), <- (r_eqb _ _ _ _ (proj2 Hp) (r_opp _ _ (proj2 Hq))).
  destruct (feqb o (fst p) (fst q)); [destruct (feqb o (snd p) _)|]; cbn [relp];
    [exact I | now apply r_aff_dbl | now apply r_aff_add].
Qed.

Lemma gbmul_mor k P P' : relp P P' -> relp (gbmul o k P) (gbmul o' k P').
Proof. intros H. induction k as [k IH|k IH|]; cbn [gbmul]; auto using gadd_mor. Qed.

Lemma gzmul_mor k P P' : relp P P' -> relp (gzmul o k P) (gzmul o' k P').
Proof. intros H. destruct k; cbn [gzmul relp]; auto using gbmul_mor. Qed.

Lemma gon_mor b b' P P' : rel b b' -> relp P P' -> gon o b P = gon o' b' P'.
Proof.
  intros Hb. destruct P, P'; cbn [relp gon]; try tauto. intros [? ?]. apply r_eqb; auto with frel.
Qed.

Lemma r_line_at T l P T' l' P' : rel2 T T' -> rel l l' -> rel2 P P' ->
  rel (gline_at o T l P) (gline_at o' T' l' P').
Proof. intros [? ?] ? [? ?]. unfold gline_at. auto 6 with frel. Qed.

Lemma gline_mor T R P T' R' P' : relp T T' -> relp R R' -> rel2 P P' -> rel (gline o T R P) (gline o' T' R' P').
Proof.
  destruct T as [t|], T' as [t'|]; cbn [relp]; try tauto; [|intros; apply r_1].
  destruct R as [s|], R' as [s'|]; cbn [relp]; try tauto; [|intros; apply r_1].
  intros Ht Hs HP. cbn [gline].
  rewrite <- (r_eqb _ _ _ _ (proj1 Ht) (proj1 Hs)), <- (r_eqb _ _ _ _ (proj2 Ht) (r_opp _ _ (proj2 Hs))).
  destruct (feqb o (fst t) (fst s)); [destruct (feqb o (snd t) _)|].
  - apply r_sub; [apply HP | apply Ht].
  - apply r_line_at; auto with frel.
  - apply r_line_at; auto with frel.
Qed.

Lemma gpow_mor a a' k : rel a a' -> rel (gpow o a k) (gpow o' a' k).
Proof. intros H. induction k as [k IH|k IH|]; cbn [gpow]; auto with frel. Qed.

Lemma mloop_mor P Q P' Q' : rel2 P P' -> rel2 Q Q' ->
  rel (fst (mloop o P Q)) (fst (mloop o' P' Q')) /\ relp (snd (mloop o P Q)) (snd (mloop o' P' Q')).
Proof.
  intros HP HQ. unfold mloop. generalize STEPS as ks.
  assert (H : rel (fst (f1 o, Some Q)) (fst (f1 o', Some Q')) /\ relp (snd (f1 o, Some Q)) (snd (f1 o', Some Q')))
    by (split; [apply r_1 | exact HQ]).
  revert H. generalize (f1 o, Some Q) as st. generalize (f1 o', Some Q') as st'.
  intros st' st H ks. revert st st' H. induction ks as [|k ks IH]; intros st st' H; [exact H|].
  cbn [fold_left]. apply IH. destruct st as [f T], st' as [f' T'], H as [Hf HT]. cbn [fst snd] in Hf, HT.
  destruct k; cbn [mstep fst snd]; split.
  - apply r_mul; [now apply r_sq | now apply gline_mor].
  - now apply gadd_mor.
  - apply r_mul; [assumption | now apply gline_mor].
  - now apply gadd_mor.
Qed.

Lemma miller_mor P Q P' Q' : relp P P' -> relp Q Q' -> rel (miller o P Q) (miller o' P' Q').
Proof.
  (* do not try [r_1] on the loop's goal: unification would run the loop *)
  destruct P as [p|], P' as [p'|]; cbn [relp]; try tauto; [|intros; apply r_1].
  destruct Q as [q|], Q' as [q'|]; cbn [relp]; try tauto; [|intros; apply r_1].
  intros HP HQ. exact (proj1 (mloop_mor _ _ _ _ HP HQ)).
Qed.

Lemma final_mor f f' : rel f f' -> rel (final o f) (final o' f').
Proof. intros H. unfold final. apply gpow_mor. now apply r_inv. Qed.

Lemma prod_one_mor ps ps' : Forall2 (fun a b => relp (fst a) (fst b) /\ relp (snd a) (snd b)) ps ps' ->
  prod_one o ps = prod_one o' ps'.
Proof.
  intros H. unfold prod_one. apply r_eqb; [|apply r_1]. apply final_mor. unfold miller_prod.
  assert (H1 := r_1). revert H1. generalize (f1 o) as f. generalize (f1 o') as f'.
  induction H as [|a b ps ps' [Ha Hb] _ IH]; intros f' f Hf; [exact Hf|].
  cbn [fold_left]. apply IH. apply r_mul; [exact Hf | now apply miller_mor].
Qed.
End Mor.

(** ** Morphisms of towers *)
Record tmor (t t' : tower) (ok1 : Kp t -> Prop) (ok2 : K2 t -> Prop) (ok12 : K12 t -> Prop)
    (i1 : Kp t -> Kp t') (i2 : K2 t -> K2 t') (i12 : K12 t -> K12 t') : Prop := TMor {
  m_p : fmor (op t) (op t') ok1 i1;
  m_2 : fmor (o2 t) (o2 t') ok2 i2;
  m_12 : fmor (o12 t) (o12 t') ok12 i12;
  m_ofZ : forall z, rel ok1 i1 (ofZ t z) (ofZ t' z);
  m_of2 : forall z, rel ok2 i2 (of2 t z) (of2 t' z);
  m_e1 : forall a a', rel ok1 i1 a a' -> rel ok12 i12 (e1 t a) (e1 t' a');
  m_e2 : forall a a', rel ok2 i2 a a' -> rel ok12 i12 (e2 t a) (e2 t' a');
  m_winv : rel ok12 i12 (winv t) (winv t') }.

Section TMor.
Context {t t' : tower} {ok1 : Kp t -> Prop} {ok2 : K2 t -> Prop} {ok12 : K12 t -> Prop}.
Context {i1 : Kp t -> Kp t'} {i2 : K2 t -> K2 t'} {i12 : K12 t -> K12 t'}.
Hypothesis T : tmor t t' ok1 ok2 ok12 i1 i2 i12.

Lemma g1_of_mor P : relp ok1 i1 (g1_of t P) (g1_of t' P).
Proof. split; apply (m_ofZ _ _ _ _ _ _ _ _ T). Qed.
Lemma g2_of_mor Q : relp ok2 i2 (g2_of t Q) (g2_of t' Q).
Proof. split; apply (m_of2 _ _ _ _ _ _ _ _ T). Qed.

Lemma lift1_mor P P' : relp ok1 i1 P P' -> relp ok12 i12 (lift1 t P) (lift1 t' P').
Proof. destruct P, P'; cbn [relp lift1]; try tauto. intros [? ?]. split; now apply (m_e1 _ _ _ _ _ _ _ _ T). Qed.

Lemma untwist_mor Q Q' : relp ok2 i2 Q Q' -> relp ok12 i12 (untwist t Q) (untwist t' Q').
Proof.
  destruct Q, Q'; cbn [relp untwist]; try tauto. intros [H1 H2].
  assert (M := m_12 _ _ _ _ _ _ _ _ T). assert (W := m_winv _ _ _ _ _ _ _ _ T).
  split; cbn [fst snd]; apply (r_mul _ _ _ _ M); try now apply (m_e2 _ _ _ _ _ _ _ _ T).
  - now apply (r_sq _ _ _ _ M).
  - now apply (r_cube _ _ _ _ M).
Qed.

Lemma lin_comb_mor ic xs : relp ok1 i1 (lin_comb t ic xs) (lin_comb t' ic xs).
Proof.
  assert (M := m_p _ _ _ _ _ _ _ _ T). destruct ic as [|ic0 ics]; [exact I|]. unfold lin_comb.
  assert (H := g1_of_mor ic0). revert H. generalize (g1_of t ic0) as l. generalize (g1_of t' ic0) as l'.
  generalize (combine xs ics) as axs. induction axs as [|ax axs IH]; intros l' l H; [exact H|].
  cbn [fold_left]. apply IH. apply (gadd_mor _ _ _ _ M); [exact H|].
  apply (gzmul_mor _ _ _ _ M). apply g1_of_mor.
Qed.

Theorem verify_mor vk pf xs : verify t vk pf xs = verify t' vk pf xs.
Proof.
  assert (Mp := m_p _ _ _ _ _ _ _ _ T). assert (M2 := m_2 _ _ _ _ _ _ _ _ T).
  assert (M12 := m_12 _ _ _ _ _ _ _ _ T).
  assert (E1 : forall P, on_E t (g1_of t P) = on_E t' (g1_of t' P)).
  { intros P. apply (gon_mor _ _ _ _ Mp); [apply (m_ofZ _ _ _ _ _ _ _ _ T) | apply g1_of_mor]. }
  assert (E2 : forall Q, on_E' t (g2_of t Q) = on_E' t' (g2_of t' Q)).
  { intros Q. apply (gon_mor _ _ _ _ M2); [apply (m_of2 _ _ _ _ _ _ _ _ T) | apply g2_of_mor]. }
  assert (E3 : forall Q, in_G2 t (g2_of t Q) = in_G2 t' (g2_of t' Q)).
  { intros Q. unfold in_G2. assert (H := gzmul_mor _ _ _ _ M2 r _ _ (g2_of_mor Q)). revert H.
    generalize (gzmul (o2 t) r (g2_of t Q)) as a. generalize (gzmul (o2 t') r (g2_of t' Q)) as b.
    intros [b|] [a|]; cbn [relp]; tauto. }
  unfold verify. rewrite !E1, E2, E3. f_equal. unfold e_prod_one. apply (prod_one_mor _ _ _ _ M12).
  apply Forall2_cons; [split|apply Forall2_cons; [split|apply Forall2_cons; [split|apply Forall2_cons; [split|]]]];
    [..|apply Forall2_nil]; cbn [fst snd].
  - apply lift1_mor, (gneg_mor _ _ _ _ Mp), g1_of_mor.
  - apply untwist_mor, g2_of_mor.
  - apply lift1_mor, g1_of_mor.
  - apply untwist_mor, g2_of_mor.
  - apply lift1_mor, lin_comb_mor.
  - apply untwist_mor, g2_of_mor.
  - apply lift1_mor, g1_of_mor.
  - apply untwist_mor, g2_of_mor.
Qed.
End TMor.

(** * The witness's values and the program's line constants (A8, box 6)

    Copied from groth16-bn254/theories/Main/Values.v (commit a0290b7).  Changed: BLS12-381's elements of two
    words (a leaf's λ is 2 elements, its f 12; a line constant is one 2048-bit word, 4 elements), 68 steps, the
    own steps' δ constants inside their bodies ([kd_of]), the windows' entries [WinLoop.wents], and the end
    in [WinLoop.linv_last] (step 67, D-A-19).

    [LINES]: each step's line constants, read off the program: its constant (the shared steps' d, the own steps'
    inside the body) is [Const 11 x], 4 elements ([lel]); the line is their values in F_q ([lentry]); each
    element's second word is below 2^128 ([lines_low], by computation), as the steps' bound [UB] asks.
    [values_of]: the values that [Relations] takes, from the witness: λ and f are the values of the leaves'
    elements ([efe]), the window entries those of the tables at X's digits; −A, B, C, a_c, τ are parameters
    (from the setup, A9).  [leaves_typed]: each leaf has its declared type, a tree of elements of two 256-bit
    words (Simplicity's type check; the model is untyped).  [leaf_ok_all], [own_a_ok], [own_d_ok]: so the step
    lemmas' premises hold; [main_steps_ok]: the 67 steps before the last keep [linv], and [main_loop_ok]: a run
    of the loop that succeeds ends in [linv_last] of [Relations]' fold over [STEPS]. *)

From Stdlib Require Import ZArith List Bool Lia.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Pairing.Relations Pairing.Bridge.
From BLS12381 Require Import Generated.Functions Functions.Tighten Functions.StepD.
From BLS12381 Require Import Main.Steps Generated.MainLoop Generated.MainSteps Main.Loop Main.Bodies Main.StepOk.
From BLS12381 Require Import Main.LoopInv Main.Windows Main.WinVal Main.WinLoop.
Import ListNotations.
Open Scope Z_scope.

(** ** The line constants *)

(** An own body's δ constant: the last argument of its step function. *)
Definition kd_of (b : term) : term :=
  match b with Pair (Pair (Comp (Pair _ (Pair _ K)) _) _) _ => K | _ => Unit end.
Definition lconst (s : lstep) : term := match s with LShared _ d _ => d | LOwn _ b => kd_of b end.
Definition LCONSTS := Eval cbv [map lconst kd_of main_loop body_of n11814 n15906 n19996 n21780 n23478 n25176]
  in map lconst main_loop.
Definition cval (t : term) : Z := match t with Comp Unit (Const 11 x) => x | _ => 0 end.
Definition LINEXS := Eval vm_compute in map cval LCONSTS.

(** A constant's 4 elements, most significant first, as [Windows.ent]'s first four. *)
Definition lel (x : Z) (i : nat) : Z * Z := nth i (ent x 0) (0, 0).
Definition lentry (x : Z) : fp2 * fp2 :=
  ((fe2 (fst (lel x 0)) (snd (lel x 0)), fe2 (fst (lel x 1)) (snd (lel x 1))),
   (fe2 (fst (lel x 2)) (snd (lel x 2)), fe2 (fst (lel x 3)) (snd (lel x 3)))).
Definition LINES : list (fp2 * fp2) := map lentry LINEXS.

Lemma lconsts_eq : map lconst main_loop = LCONSTS. Proof. reflexivity. Qed.
Lemma lconsts_shape : Forall2 (fun d x => d = Comp Unit (Const 11 x)) LCONSTS LINEXS.
Proof. repeat (constructor; [reflexivity|]). constructor. Qed.
Lemma lines_low : forallb (fun x => forallb (fun i => snd (lel x i) <=? TOP) [0; 1; 2; 3]%nat) LINEXS = true.
Proof. vm_compute. reflexivity. Qed.

Lemma length_LCONSTS : length LCONSTS = 68%nat. Proof. reflexivity. Qed.
Lemma length_LINEXS : length LINEXS = 68%nat. Proof. reflexivity. Qed.

Lemma step_const n : (n < 68)%nat -> lconst (nth n main_loop (LOwn Unit Unit)) = Comp Unit (Const 11 (nth n LINEXS 0)).
Proof.
  intros Hn. rewrite <- map_nth, lconsts_eq.
  rewrite nth_indep with (d' := Unit) by (rewrite length_LCONSTS; exact Hn).
  exact (Forall2_nth' _ _ _ Unit 0 lconsts_shape n ltac:(rewrite length_LCONSTS; exact Hn)).
Qed.

Lemma line_low n : (n < 68)%nat -> forall i, (i < 4)%nat -> snd (lel (nth n LINEXS 0) i) <= TOP.
Proof.
  intros Hn i Hi. pose proof lines_low as H. rewrite forallb_forall in H.
  specialize (H _ (nth_In LINEXS 0 ltac:(rewrite length_LINEXS; exact Hn))). rewrite forallb_forall in H.
  apply Z.leb_le, H. do 4 (destruct i as [|i]; [cbn; tauto|]). lia.
Qed.

Lemma nth_lines n d : (n < 68)%nat -> nth n LINES d = lentry (nth n LINEXS 0).
Proof.
  intros Hn. rewrite nth_indep with (d' := lentry 0) by (unfold LINES; rewrite length_map, length_LINEXS; exact Hn).
  apply map_nth.
Qed.

(** ** Elements *)

Definition dec (x : value) : Z := match decode 8 x with Some y => y | None => 0 end.

(** An element's value in F_q. *)
Definition efe (x : value) : Z := match x with VPair a b => fe2 (dec a) (dec b) | _ => 0 end.

(** An element of two 256-bit words, as the leaves' types declare it. *)
Definition wel (x : value) : Prop := exists X0 X1, 0 <= X0 < 2 ^ 256 /\ 0 <= X1 < 2 ^ 256 /\ x = elem X0 X1.

Lemma efe_elem X0 X1 : 0 <= X0 < 2 ^ 256 -> 0 <= X1 < 2 ^ 256 -> efe (elem X0 X1) = fe2 X0 X1.
Proof.
  intros H0 H1. unfold efe, elem, dec.
  rewrite (decode_encode_small 8 X0 H0), (decode_encode_small 8 X1 H1). reflexivity.
Qed.

(** A leaf's element, read under a valuation with its value at i. *)
Lemma elem_at rho x b0 b1 i :
  wel x -> 2 ^ 256 - 1 <= b0 -> 2 ^ 256 - 1 <= b1 -> rho i = efe x -> matches rho x (AElem b0 b1 (PVar i)).
Proof.
  intros (X0 & X1 & H0 & H1 & ->) Hb0 Hb1 Hr. cbn [matches]. unfold melem.
  exists X0, X1. split; [reflexivity|]. repeat split; try lia.
  cbn [pden]. rewrite Hr, efe_elem by assumption. apply fe2_mod.
Qed.

(** A line constant's element. *)
Lemma lel_at rho x i j :
  (i < 4)%nat -> snd (lel x i) <= TOP -> rho j = fe2 (fst (lel x i)) (snd (lel x i)) ->
  matches rho (elem (fst (lel x i)) (snd (lel x i))) (AElem WORD_MAX TOP (PVar j)).
Proof.
  intros Hi Ht Hr. destruct (ent_range x 0 i ltac:(lia)) as [H0 H1]. fold (lel x i) in H0, H1.
  cbn [matches]. unfold melem. exists (fst (lel x i)), (snd (lel x i)). split; [reflexivity|].
  unfold WORD_MAX. repeat split; try lia. cbn [pden]. rewrite Hr. apply fe2_mod.
Qed.

Definition vfst (x : value) : value := match x with VPair a _ => a | _ => x end.

Lemma encode11 x : encode 11 x =
  VPair (VPair (elem (fst (lel x 0)) (snd (lel x 0))) (elem (fst (lel x 1)) (snd (lel x 1))))
        (VPair (elem (fst (lel x 2)) (snd (lel x 2))) (elem (fst (lel x 3)) (snd (lel x 3)))).
Proof. pose proof (f_equal vfst (encode_ent x 0)) as H. cbv [vfst ent_val] in H. exact H. Qed.

(** A step's constant, read under a valuation that has its line's values at o .. o + 3. *)
Lemma line_at rho o x L :
  (forall i, (i < 4)%nat -> snd (lel x i) <= TOP) ->
  (forall i, (i < 4)%nat -> rho (o + i)%nat = nth i (line_words L) 0) -> L = lentry x ->
  matches rho (encode 11 x) (els [UB; UB; UB; UB] o).
Proof.
  intros Ht Hr ->. rewrite encode11.
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 repeat]. cbn [fst snd].
  apply matches_pair_intro; apply matches_pair_intro;
    (apply lel_at; [lia | apply Ht; lia |
                    match goal with |- rho (o + ?k)%nat = _ => rewrite (Hr k ltac:(lia)); reflexivity end]).
Qed.

(** An uncommitted leaf: λ's two elements at 11, 12 ([stepd_val]). *)
Lemma dleaf_at rho e0 e1 :
  wel e0 -> wel e1 -> rho 11%nat = efe e0 -> rho 12%nat = efe e1 ->
  matches rho (VPair e0 e1) (els [(WORD_MAX, WORD_MAX); (WORD_MAX, WORD_MAX)] 11).
Proof.
  intros. els_cbv. apply matches_pair_intro;
    (apply elem_at; [assumption | unfold WORD_MAX; lia | unfold WORD_MAX; lia | assumption]).
Qed.

(** A committed leaf: λ's 2 elements and f's 12, at 23 .. 36. *)
Definition cleaf (es : list value) : value :=
  let g i := nth i es VUnit in
  VPair (VPair (g 0%nat) (g 1%nat))
        (VPair (VPair (VPair (VPair (g 2%nat) (g 3%nat)) (VPair (g 4%nat) (g 5%nat)))
                      (VPair (VPair (g 6%nat) (g 7%nat)) (VPair (g 8%nat) (g 9%nat))))
               (VPair (VPair (g 10%nat) (g 11%nat)) (VPair (g 12%nat) (g 13%nat)))).

Lemma cleaf_at rho es :
  length es = 14%nat -> Forall wel es -> (forall i, (i < 14)%nat -> rho (23 + i)%nat = efe (nth i es VUnit)) ->
  matches rho (cleaf es) (stepdc_leaf (WORD_MAX, WORD_MAX)).
Proof.
  intros Hl Hw Hr. unfold stepdc_leaf, cleaf. els_cbv. repeat apply matches_pair_intro.
  all: apply elem_at; [ apply (proj1 (Forall_nth _ _) Hw); lia | unfold WORD_MAX; lia | unfold WORD_MAX; lia |].
  all: match goal with |- _ = efe (nth ?k _ VUnit) => exact (Hr k ltac:(lia)) end.
Qed.

(** ** The values *)

Definition lam_of (c : bool) (o : option value) : fp2 :=
  if c then match o with Some (VPair (VPair e0 e1) _) => (efe e0, efe e1) | _ => (0, 0) end
  else match o with Some (VPair e0 e1) => (efe e0, efe e1) | _ => (0, 0) end.
Definition f_of (c : bool) (o : option value) : list Z :=
  if c then
    match o with
    | Some (VPair _ (VPair (VPair (VPair (VPair f0 f1) (VPair f2 f3)) (VPair (VPair f4 f5) (VPair f6 f7)))
                           (VPair (VPair f8 f9) (VPair f10 f11)))) =>
        map efe [f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; f10; f11]
    | _ => []
    end
  else [].

(** The own steps' windows: the tables' entries at X's digits ([WinLoop.wtqN]). *)
Definition wins_at (X : Z) (n : nat) : list (list Z) :=
  match n with
  | 1 => map ent_a (wents wtq1 X) | 8 => map ent_a (wents wtq8 X) | 18 => map ent_a (wents wtq18 X)
  | 63 => map ent_a (wents wtq63 X) | 65 => map ent_a (wents wtq65 X) | 67 => map ent_a (wents wtq67 X)
  | _ => []
  end%nat.
Definition win_of (X : Z) (n : nat) : list (list Z) :=
  match nth n main_loop (LOwn Unit Unit) with LOwn _ _ => wins_at X n | LShared _ _ _ => [] end.

Definition values_of (P : Z * Z) (B : g2pt) (C : Z * Z) (ac tau : list Z) (w : env) (X : Z) : values := {|
  vP := P; vB := B; vC := C; vac := ac;
  vlam := map (fun n => lam_of (nth n COMMIT false) (leafv w n)) (seq 0 68);
  vf := map (fun n => f_of (nth n COMMIT false) (leafv w n)) (seq 0 68);
  vwin := map (win_of X) (seq 0 68);
  vtau := tau |}.

Lemma nth_seq_map {A} (f : nat -> A) d n : (n < 68)%nat -> nth n (map f (seq 0 68)) d = f n.
Proof.
  intros Hn. rewrite nth_indep with (d' := f 0%nat) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

(** The witness's leaves have their declared types: (λ, f) or λ, as elements of two words. *)
Definition leaf_typed (c : bool) (l : value) : Prop :=
  if c then exists es, length es = 14%nat /\ Forall wel es /\ l = cleaf es
  else exists e0 e1, wel e0 /\ wel e1 /\ l = VPair e0 e1.
Definition leaves_typed (w : env) : Prop :=
  forall n, (n < 68)%nat -> exists l, leafv w n = Some l /\ leaf_typed (nth n COMMIT false) l.

(** ** The steps' leaves and constants *)

Section Leaves.
  Variables (w : env) (z r2 : Z) (P : Z * Z) (B : g2pt) (C : Z * Z) (ac tau : list Z) (X cp : Z).
  Let v := values_of P B C ac tau w X.

  Lemma cleaf_vals n es :
    (n < 68)%nat -> nth n COMMIT false = true -> leafv w n = Some (cleaf es) ->
    nth n (vlam v) (0, 0) = (efe (nth 0 es VUnit), efe (nth 1 es VUnit)) /\
    nth n (vf v) [] = map (fun i => efe (nth i es VUnit)) [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13]%nat.
  Proof.
    intros Hn Hc Hl. unfold v, values_of. cbn [vlam vf]. rewrite !nth_seq_map by exact Hn.
    rewrite Hl, Hc. split; reflexivity.
  Qed.

  Lemma cleaf_f12 n es :
    nth n (vf v) [] = map (fun i => efe (nth i es VUnit)) [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13]%nat -> f12 v n.
  Proof. intros Hf. do 12 eexists. rewrite Hf. reflexivity. Qed.

  Lemma dleaf_vals n e0 e1 :
    (n < 68)%nat -> nth n COMMIT false = false -> leafv w n = Some (VPair e0 e1) ->
    nth n (vlam v) (0, 0) = (efe e0, efe e1).
  Proof.
    intros Hn Hc Hl. unfold v, values_of. cbn [vlam]. rewrite nth_seq_map by exact Hn. rewrite Hl, Hc.
    reflexivity.
  Qed.

  Theorem leaf_ok_all : leaves_typed w -> forall n, (n < 68)%nat -> leaf_ok w z r2 v LINES cp n.
  Proof.
    intros Ht n Hn wn d b l c En El Ec.
    assert (Hl : leafv w n = Some l) by (unfold leafv; rewrite En; exact El).
    destruct (Ht n Hn) as [l' [Hl' Hty]]. rewrite Hl in Hl'. injection Hl' as <-.
    pose proof (step_const n Hn) as Ed. rewrite En in Ed. cbn [lconst] in Ed. subst d.
    rewrite eval_unit_const in Ec. injection Ec as <-.
    pose proof (line_low n Hn) as Hx. pose proof (nth_lines n ((0, 0), (0, 0)) Hn) as HL.
    split.
    { unfold v, values_of. cbn [vwin]. rewrite nth_seq_map by exact Hn. unfold win_of. rewrite En. reflexivity. }
    destruct (nth n COMMIT false) eqn:Hc; cbn [leaf_typed] in Hty.
    - destruct Hty as (es & Hlen & Hw & ->).
      destruct (cleaf_vals n es Hn Hc Hl) as [Hlam Hf].
      do 3 eexists. split; [reflexivity|]. split; [exact (cleaf_f12 n es Hf)|]. intros se so s.
      destruct (nth n STEPS KD); split.
      + apply (cleaf_at _ es Hlen Hw). intros i Hi. unfold stepdc_val. rewrite Hlam, Hf.
        do 14 (destruct i as [|i]; [reflexivity|]). lia.
      + apply (line_at _ 37 _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx | | exact HL]. intros i Hi.
        unfold stepdc_val. rewrite Hlam, Hf. generalize (nth n LINES ((0, 0), (0, 0))). intros L.
        do 4 (destruct i as [|i]; [reflexivity|]). lia.
      + apply (cleaf_at _ es Hlen Hw). intros i Hi. unfold stepa_val. rewrite Hlam, Hf.
        do 14 (destruct i as [|i]; [reflexivity|]). lia.
      + apply (line_at _ 40 _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx | | exact HL]. intros i Hi.
        unfold stepa_val. rewrite Hlam, Hf. generalize (nth n LINES ((0, 0), (0, 0))). intros L.
        do 4 (destruct i as [|i]; [reflexivity|]). lia.
    - destruct Hty as (e0 & e1 & H0 & H1 & ->). pose proof (dleaf_vals n e0 e1 Hn Hc Hl) as Hlam.
      intros se s. split.
      + apply dleaf_at; try assumption; unfold stepd_val; rewrite Hlam; reflexivity.
      + apply (line_at _ 13 _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx | | exact HL]. intros i Hi.
        unfold stepd_val. rewrite Hlam. generalize (nth n LINES ((0, 0), (0, 0))). intros L.
        do 4 (destruct i as [|i]; [reflexivity|]). lia.
  Qed.

  (** An own step's leaf and δ constant (inside its body), as [WinLoop.own_leaf_a] and [own_leaf_d] need them. *)
  Lemma own_a_ok n wn bt kt :
    (n < 68)%nat -> nth n main_loop (LOwn Unit Unit) = LOwn wn bt -> nth n COMMIT false = true ->
    kt = Comp Unit (Const 11 (nth n LINEXS 0)) -> leaves_typed w -> own_leaf_a w z r2 v LINES n wn kt.
  Proof.
    intros Hn En Hc -> Ht.
    destruct (Ht n Hn) as [l [Hl Hty]]. rewrite Hc in Hty. cbn [leaf_typed] in Hty.
    destruct Hty as (es & Hlen & Hw & ->).
    assert (El : eval w wn VUnit = Some (cleaf es)) by (unfold leafv in Hl; rewrite En in Hl; exact Hl).
    destruct (cleaf_vals n es Hn Hc Hl) as [Hlam Hf].
    pose proof (line_low n Hn) as Hx. pose proof (nth_lines n ((0, 0), (0, 0)) Hn) as HL.
    do 3 eexists. split; [exact El|]. split; [exact (cleaf_f12 n es Hf)|]. intros se so s gdv. split.
    - apply (cleaf_at _ es Hlen Hw). intros i Hi. unfold stepa_val. rewrite Hlam, Hf.
      do 14 (destruct i as [|i]; [reflexivity|]). lia.
    - intros a d Ed. rewrite eval_unit_const in Ed. injection Ed as <-.
      apply (line_at _ 40 _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx | | exact HL]. intros i Hi.
      unfold stepa_val. rewrite Hlam, Hf. generalize (nth n LINES ((0, 0), (0, 0))). intros L.
      do 4 (destruct i as [|i]; [reflexivity|]). lia.
  Qed.

  Lemma own_d_ok n wn bt kt :
    (n < 68)%nat -> nth n main_loop (LOwn Unit Unit) = LOwn wn bt -> nth n COMMIT false = true ->
    kt = Comp Unit (Const 11 (nth n LINEXS 0)) -> leaves_typed w -> own_leaf_d w z r2 v LINES n wn kt.
  Proof.
    intros Hn En Hc -> Ht.
    destruct (Ht n Hn) as [l [Hl Hty]]. rewrite Hc in Hty. cbn [leaf_typed] in Hty.
    destruct Hty as (es & Hlen & Hw & ->).
    assert (El : eval w wn VUnit = Some (cleaf es)) by (unfold leafv in Hl; rewrite En in Hl; exact Hl).
    destruct (cleaf_vals n es Hn Hc Hl) as [Hlam Hf].
    pose proof (line_low n Hn) as Hx. pose proof (nth_lines n ((0, 0), (0, 0)) Hn) as HL.
    do 3 eexists. split; [exact El|]. split; [exact (cleaf_f12 n es Hf)|]. intros se so s gdv. split.
    - apply (cleaf_at _ es Hlen Hw). intros i Hi. unfold stepdg_val. rewrite Hlam, Hf.
      do 14 (destruct i as [|i]; [reflexivity|]). lia.
    - intros a d Ed. rewrite eval_unit_const in Ed. injection Ed as <-.
      apply (line_at _ 38 _ (nth n LINES ((0, 0), (0, 0)))); [exact Hx | | exact HL]. intros i Hi.
      unfold stepdg_val. rewrite Hlam, Hf. generalize (nth n LINES ((0, 0), (0, 0))). intros L.
      do 4 (destruct i as [|i]; [reflexivity|]). lia.
  Qed.

  Lemma vwin_own n : (n < 68)%nat -> nth n (vwin v) [] = win_of X n.
  Proof. intros Hn. unfold v, values_of. cbn [vwin]. apply nth_seq_map, Hn. Qed.

  Ltac own_tac := first [eapply own_a_ok | eapply own_d_ok]; [lia | reflexivity | reflexivity | reflexivity | assumption].
  Ltac win_tac := rewrite vwin_own by lia; reflexivity.

  (** The 67 steps before the last keep [linv], with the witness's values and the program's lines. *)
  Theorem main_steps_ok :
    leaves_typed w -> forall n, (n < 67)%nat -> step_ok w z r2 v LINES cp (encode 8 X) n.
  Proof.
    intros Ht. apply (steps_ok w z r2 v LINES cp (encode 8 X) X eq_refl).
    - intros n wn d b Hn _. exact (leaf_ok_all Ht n ltac:(lia)).
    - win_tac.
    - own_tac.
    - win_tac.
    - own_tac.
    - win_tac.
    - own_tac.
    - win_tac.
    - own_tac.
    - win_tac.
    - own_tac.
  Qed.

  (** So a run of the loop that succeeds ends in [Relations]' state after the 68 steps ([linv_last]), with se
      and so its Horner sums, and h the transcript of the 68 leaves. *)
  Theorem main_loop_ok a S0 acc0 ht0 S :
    leaves_typed w ->
    eval w (Take (Take Iden)) a = Some S0 -> linv z r2 v cp (encode 8 X) acc0 ht0 S0 ->
    eval w main_loop_last a = Some S ->
    linv_last z r2 v cp (encode 8 X) (fold_left (pstep z r2 v LINES cp) ksteps acc0) (fold_left (tstep w) ksteps ht0) S /\
    (forall n, (n < 68)%nat -> leaf_low w n).
  Proof.
    intros Ht. apply (loop_last w z r2 v LINES cp (encode 8 X) X); [exact (main_steps_ok Ht) | reflexivity | | ].
    - win_tac.
    - own_tac.
  Qed.
End Leaves.

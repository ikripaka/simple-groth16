(** * The loop's start: the setup's (start, run) at z (A9, box 3)

    Copied from groth16-bn254/theories/Main/Start.v (commit a0290b7).  Changed: BLS12-381's setup ([Main/Setup.v],
    rho 0 = z, 1 = r, 2 = r2, 3-4 = −A, 5-8 = B, 9-10 = C, 11-16 = a_c); no c_m and no ψ(B) (the run's rest is
    c_p, X_B, Y_B and the public input's word); that word is found by [ptrack], a path tracker over the IR.

    [setup_spec] gives the setup's (start, run) as field expressions in rho ([sr_out]).  Here they are the values
    the loop's invariant [linv] wants at its start: D = c_p = a_c(z) + z, se = so = 0, (x, y) = B, the run values,
    and c_p, X_B, Y_B at z ([restv]); the run's last part is the public input's word, as [ptrack] shows: the IR
    passes it on by paths only.  [setup_linv] is [linv] at the loop's start, with h the transcript of [setup_h];
    [setup_loop_ok] then runs [Values.main_loop_ok] from it.  [pairing.py: PairingCheck.setup]. *)

From Stdlib Require Import List ZArith Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR.
From BLS12381 Require Import Pairing.Bounds Pairing.Relations Pairing.Bridge Functions.Tighten Functions.StepD.
From BLS12381 Require Import Generated.MainSetup Generated.IRSetup Generated.MainLoop Generated.MainSteps.
From BLS12381 Require Import Main.Bodies Main.StepOk Main.LoopInv Main.WinLoop Main.Values Main.Setup.
Import ListNotations. Open Scope Z_scope.

(** ** Which parts of a block's output are parts of its input

    [ptrack b T]: T says, for parts of b's input, which part of the first input x they are ([PLeaf (Some q)]: the
    part at path q; [PLeaf None]: unknown); the result says it for b's output.  Paths, pairs and compositions
    keep the parts; every other block gives an unknown. *)
Inductive ptree := PLeaf (q : option (list bool)) | PNode (a b : ptree).

Fixpoint pget (p : list bool) (T : ptree) : ptree :=
  match p, T with
  | [], _ => T
  | b :: p', PNode x y => pget p' (if b then y else x)
  | _, PLeaf (Some q) => PLeaf (Some (q ++ p))
  | _, PLeaf None => PLeaf None
  end.

Fixpoint ptrack (b : blk) (T : ptree) : ptree :=
  match b with
  | BPath p => pget p T
  | BPair a c => PNode (ptrack a T) (ptrack c T)
  | BComp a c => ptrack c (ptrack a T)
  | _ => PLeaf None
  end.

Fixpoint pt_ok (x : value) (T : ptree) (y : value) : Prop :=
  match T with
  | PLeaf None => True
  | PLeaf (Some q) => get_path q x = Some y
  | PNode a b => match y with VPair y1 y2 => pt_ok x a y1 /\ pt_ok x b y2 | _ => False end
  end.

Lemma pget_ok x p : forall T y u, pt_ok x T y -> get_path p y = Some u -> pt_ok x (pget p T) u.
Proof.
  induction p as [|c p IH]; intros T y u HT Hg.
  - cbn [get_path] in Hg. injection Hg as <-. destruct T; exact HT.
  - destruct T as [[q|] | a b]; cbn [pget pt_ok] in *.
    + rewrite get_path_app, HT. exact Hg.
    + exact I.
    + destruct y as [| | | y1 y2]; try contradiction. destruct HT as [H1 H2]. cbn [get_path] in Hg.
      destruct c; eapply IH; eassumption.
Qed.

Lemma ptrack_ok w x : forall b T y u, pt_ok x T y -> eval w (compile b) y = Some u -> pt_ok x (ptrack b T) u.
Proof.
  induction b as [p | a IHa c IHc | | a IHa c IHc | k0 k1 | d | pl mi k0 k1 | t | d IHd n | q c IHc]; intros T y u HT He;
    cbn [ptrack compile] in *; try exact I.
  - rewrite eval_at_path in He. destruct (get_path p y) as [y'|] eqn:Eg; [|discriminate He].
    cbn [eval] in He. injection He as <-. exact (pget_ok x p T y y' HT Eg).
  - cbn [eval] in He. destruct (eval w (compile a) y) as [ua|] eqn:Ea; [|discriminate He].
    destruct (eval w (compile c) y) as [uc|] eqn:Ec; [|discriminate He]. injection He as <-.
    cbn [pt_ok]. split; [exact (IHa T y ua HT Ea) | exact (IHc T y uc HT Ec)].
  - cbn [eval] in He. destruct (eval w (compile a) y) as [ua|] eqn:Ea; [|discriminate He].
    exact (IHc _ ua u (IHa T y ua HT Ea) He).
Qed.

(** ** [sr_out]'s parts: the start, the run values, and the rest (c_p, X_B, Y_B, then the public input's word) *)

Definition sr_st : aval := Eval vm_compute in match sr_out with APair a _ => a | _ => AUnit end.
Definition sr_run : aval := Eval vm_compute in match sr_out with APair _ (APair a _) => a | _ => AUnit end.
Definition sr_cp : aval := Eval vm_compute in
  match sr_out with APair _ (APair _ (APair (APair a _) _)) => a | _ => AUnit end.
Definition sr_xb : aval := Eval vm_compute in
  match sr_out with APair _ (APair _ (APair (APair _ a) _)) => a | _ => AUnit end.
Definition sr_yb : aval := Eval vm_compute in
  match sr_out with APair _ (APair _ (APair _ (APair a _))) => a | _ => AUnit end.

Lemma sr_out_eq : sr_out = APair sr_st (APair sr_run (APair (APair sr_cp sr_xb) (APair sr_yb AAny))).
Proof. vm_compute. reflexivity. Qed.

(** The run's last part is the input's part at [true; false]: the public input's word. *)
Definition rest_track : ptree := Eval vm_compute in ptrack ir_setup_rest (PLeaf (Some [])).
Lemma rest_track_mo :
  exists a b c d e, rest_track = PNode (PNode a (PNode b (PNode c (PNode d (PLeaf (Some [true; false])))))) e.
Proof. vm_compute. eexists _, _, _, _, _. reflexivity. Qed.

(** ** The loop's start at z: c_p = a_c(z) + z and Relations' start state *)

Definition start_cp (z : Z) (v : values) : Z := radd (num_ring z) (reven (num_ring z) (vac v)) (rX (num_ring z)).
Definition start_s0 (z : Z) (v : values) : lstate (num_ring z) :=
  {| lx := phi (num_ring z) (fst (vB v)); ly := phi (num_ring z) (snd (vB v)); lD := start_cp z v; lfl := [] |}.

Section Start.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
  Variables (rho : nat -> Z) (v : values).
  Hypothesis HP : vP v = (rho 3%nat, rho 4%nat).
  Hypothesis HB : vB v = ((rho 5%nat, rho 6%nat), (rho 7%nat, rho 8%nat)).
  Hypothesis HC : vC v = (rho 9%nat, rho 10%nat).
  Hypothesis Hac : vac v = [rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat; rho 15%nat; rho 16%nat].
  Let z := rho 0%nat. Let r2 := rho 2%nat.
  Let cp := start_cp z v. Let s0 := start_s0 z v.

  Lemma sr_st_ok : weaken_ok rho (sval z r2 0 0 s0 v) sr_st step_state.
  Proof.
    unfold sr_st, step_state.
    cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: change q with p; lazymatch goal with |- ?a mod p = ?b mod p => change (eqp a b) end; cbn [pden]; unfold sval; unfold s0, start_s0; cbn [nth app lD lx ly];
         unfold cp, start_cp, z; rewrite ?HB, ?Hac;
         cbn [num_ring radd rsub rmul rk rX reven peval fold_right phi U X3 X2 fst snd].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.

  Lemma sr_run_ok : weaken_ok rho (sval z r2 0 0 s0 v) sr_run step_run.
  Proof.
    unfold sr_run, step_run.
    cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: change q with p; lazymatch goal with |- ?a mod p = ?b mod p => change (eqp a b) end; cbn [pden]; unfold sval; rewrite ?HP, ?HC; unfold run_any, run_commit, z, r2;
         cbn [nth app fst snd map seq zpow].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.

  Lemma sr_rest_ok :
    weaken_ok rho (restv z cp v) sr_cp (els [GB] 0) /\ weaken_ok rho (restv z cp v) sr_xb (els [KB] 1) /\
    weaken_ok rho (restv z cp v) sr_yb (els [KB] 2).
  Proof.
    unfold sr_cp, sr_xb, sr_yb.
    cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
    repeat match goal with |- _ /\ _ => split end.
    all: try (apply Z.leb_le; vm_compute; reflexivity).
    all: change q with p; lazymatch goal with |- ?a mod p = ?b mod p => change (eqp a b) end; cbn [pden]; unfold restv; cbn [nth]; unfold cp, start_cp, z; rewrite ?HB, ?Hac;
         cbn [num_ring radd rsub rmul rk rX reven peval fold_right fst snd]; unfold at_z; cbn [fst snd].
    all: repeat setoid_rewrite mod_eqp; ring.
  Qed.
End Start.

(** ** The setup's output is the loop's start *)

Lemma rest_track_eq : ptrack ir_setup_rest (PLeaf (Some [])) = rest_track.
Proof. vm_compute. reflexivity. Qed.

(** The run's last part is the public input's word xs. *)
Lemma setup_mo w xs xpa RW ZW start h run en :
  eval w main_setup (VPair xs (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) =
    Some (VPair (VPair (VPair start h) run) en) ->
  exists ra cx ybw, run = VPair ra (VPair cx (VPair ybw xs)).
Proof.
  intros Hs. destruct (setup_split w _ _ Hs) as (t & y1 & out & h' & _ & H1e & Hr & _ & Hp).
  destruct (l1_eval w xs xpa RW ZW y1 H1e) as (zv & rv & _ & _ & Ey1).
  rewrite <- ir_rest_ok in Hr.
  assert (H0 : pt_ok y1 (PLeaf (Some [])) y1) by reflexivity.
  pose proof (ptrack_ok w y1 _ _ _ _ H0 Hr) as HT. rewrite rest_track_eq in HT.
  destruct rest_track_mo as (a & b & c & d & e & Ht). rewrite Ht in HT.
  destruct out as [| | | o1 e']; cbn [pt_ok] in HT; try contradiction. destruct HT as [HT _].
  destruct o1 as [| | | st o2]; cbn [pt_ok] in HT; try contradiction. destruct HT as [_ HT].
  destruct o2 as [| | | ra o3]; cbn [pt_ok] in HT; try contradiction. destruct HT as [_ HT].
  destruct o3 as [| | | cx o4]; cbn [pt_ok] in HT; try contradiction. destruct HT as [_ HT].
  destruct o4 as [| | | yb mo]; cbn [pt_ok] in HT; try contradiction. destruct HT as [_ HT].
  rewrite Ey1 in HT. cbn [get_path] in HT. injection HT as ->.
  unfold setup_rep in Hp. cbn [eval] in Hp. injection Hp. intros. subst.
  exists ra, cx, yb. reflexivity.
Qed.

(** A run of the setup that succeeds, on an input whose public input is the word X: the loop's state S0 (its
    output's first part) is [linv] at the loop's start, for any values v with the input's −A, B, C and a_c,
    with Relations' start state at z = rho 0, se = so = 0, r2 = rho 2, and h the transcript of [setup_h]. *)
Theorem setup_linv rho w X xpa RW ZW s0 :
  matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  eval w main_setup (VPair (encode 8 X) (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
  exists S0 h,
    (forall y, eval w (Take (Take Iden)) (VPair s0 y) = Some S0) /\
    eval w setup_h (VPair (encode 8 X) (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some h /\
    forall v, vP v = (rho 3%nat, rho 4%nat) -> vB v = ((rho 5%nat, rho 6%nat), (rho 7%nat, rho 8%nat)) ->
      vC v = (rho 9%nat, rho 10%nat) ->
      vac v = [rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat; rho 15%nat; rho 16%nat] ->
      let z := rho 0%nat in
      linv z (rho 2%nat) v (start_cp z v) (encode 8 X) ((start_s0 z v, []), (0, 0)) (Some h) S0.
Proof.
  intros Hm HR HZ H0 H1 H2 Hs.
  destruct (setup_spec rho w _ xpa RW ZW s0 Hm HR HZ H0 H1 H2 Hs) as (start & h & run & en & -> & Hh & HM).
  destruct (setup_mo w _ xpa RW ZW start h run en Hs) as (ra & cx & ybw & ->).
  exists (VPair (VPair start h) (VPair ra (VPair cx (VPair ybw (encode 8 X))))), h.
  split; [intros y; reflexivity|]. split; [exact Hh|].
  intros v HP HB HC Hac z.
  rewrite sr_out_eq in HM. apply matches_pair in HM as [Hst HM]. apply matches_pair in HM as [Hra HM].
  apply matches_pair in HM as [Hcx HM]. apply matches_pair in HM as [Hyb _].
  apply matches_pair_inv in Hcx as (cpw & xbw & -> & Hcp & Hxb).
  destruct ra as [| | | ra rc]; [contradiction Hra .. |].
  destruct (sr_rest_ok rho v HB Hac) as (Wcp & Wxb & Wyb).
  unfold linv; cbn [fst snd]. exists start, h, ra, rc, cpw, xbw, ybw.
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (matches_weaken _ _ _ _ _ Hst (sr_st_ok rho v HB Hac))|].
  split; [exact (matches_weaken _ _ _ _ _ Hra (sr_run_ok rho v HP HC))|].
  split; [exact (matches_weaken _ _ _ _ _ Hcp Wcp)|].
  split; [exact (matches_weaken _ _ _ _ _ Hxb Wxb) | exact (matches_weaken _ _ _ _ _ Hyb Wyb)].
Qed.

(** Where a run of the setup, then of the loop, ends: [linv_last] after the 68 steps at z = rho 0, for the witness's
    values ([values_of]) with the input's −A, B, C, a_c and X the public input's word; h the transcript after the
    setup ([setup_h]), and every step's committed leaf below 2^384. *)
Definition loop_end (rho : nat -> Z) (tau : list Z) (w : env) (X : Z) (x S : value) : Prop :=
  let P := (rho 3%nat, rho 4%nat) in let B := ((rho 5%nat, rho 6%nat), (rho 7%nat, rho 8%nat)) in
  let C := (rho 9%nat, rho 10%nat) in
  let ac := [rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat; rho 15%nat; rho 16%nat] in
  let v := values_of P B C ac tau w X in let z := rho 0%nat in
  exists h,
    eval w setup_h x = Some h /\
    linv_last z (rho 2%nat) v (start_cp z v) (encode 8 X)
      (fold_left (pstep z (rho 2%nat) v LINES (start_cp z v)) ksteps ((start_s0 z v, []), (0, 0)))
      (fold_left (tstep w) ksteps (Some h)) S /\
    (forall n, (n < 68)%nat -> leaf_low w n).

(** A run of the setup, then of the loop on (the setup's output, y), that succeeds ends there. *)
Corollary setup_loop_ok rho tau w X xpa RW ZW s0 y S :
  matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  leaves_typed w ->
  eval w main_setup (VPair (encode 8 X) (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
  eval w main_loop_last (VPair s0 y) = Some S ->
  loop_end rho tau w X (VPair (encode 8 X) (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) S.
Proof.
  intros Hm HR HZ H0 H1 H2 Ht Hs HS. unfold loop_end. cbv zeta.
  destruct (setup_linv rho w X xpa RW ZW s0 Hm HR HZ H0 H1 H2 Hs) as (S0 & h & HS0 & Hh & Hl).
  exists h. split; [exact Hh|].
  exact (main_loop_ok w _ _ _ _ _ _ tau X _ _ _ _ _ _ Ht (HS0 y)
    (Hl (values_of (rho 3%nat, rho 4%nat) ((rho 5%nat, rho 6%nat), (rho 7%nat, rho 8%nat)) (rho 9%nat, rho 10%nat)
           [rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat; rho 15%nat; rho 16%nat] tau w X) eq_refl eq_refl eq_refl eq_refl)
    HS).
Qed.

(** ** main's input from its words

    The setup's input: the public input's word X, then the 14 elements (−A, B, C at 3 .. 10, a_c at 11 .. 16), each
    two 256-bit words E i, packed as [setup_raw] reads them, then r's and z's words RW, ZW.  [rho_of]: z, r, r2
    from RW and ZW as the setup makes them, then each element's value. *)
Definition elv (E : nat -> Z * Z) (i : nat) : value := elem (fst (E i)) (snd (E i)).
Definition xpa_of (E : nat -> Z * Z) : value :=
  VPair (balanced VPair VUnit (map (elv E) (seq 3 8)))
        (VPair (balanced VPair VUnit (map (elv E) (seq 11 4))) (balanced VPair VUnit (map (elv E) (seq 15 2)))).
Definition input_of (E : nat -> Z * Z) (X RW ZW : Z) : value :=
  VPair (encode 8 X) (VPair (xpa_of E) (VPair (encode 8 RW) (encode 8 ZW))).
Definition rho_of (E : nat -> Z * Z) (RW ZW : Z) (i : nat) : Z :=
  match i with
  | O => wval ZW
  | 1%nat => wval RW
  | 2%nat => fe2 (RW mod 2 ^ 128) 0
  | _ => fe2 (fst (E i)) (snd (E i))
  end.
Definition elems_ok (E : nat -> Z * Z) : Prop :=
  forall i, (3 <= i < 17)%nat -> 0 <= fst (E i) < 2 ^ 256 /\ 0 <= snd (E i) < 2 ^ 256.

Lemma elem_matches E RW ZW i :
  elems_ok E -> (3 <= i < 17)%nat -> melem (rho_of E RW ZW) (elv E i) WORD_MAX WORD_MAX (PVar i).
Proof.
  intros HE Hi. destruct (HE i Hi) as [H0 H1]. unfold melem, elv, WORD_MAX.
  exists (fst (E i)), (snd (E i)). split; [reflexivity|]. repeat split; try lia.
  cbn [pden]. assert (Hr : rho_of E RW ZW i = fe2 (fst (E i)) (snd (E i))) by (destruct i as [|[|[|i]]]; [lia..|reflexivity]).
  rewrite Hr, fe2_mod. reflexivity.
Qed.

Lemma input_matches E RW ZW : elems_ok E -> matches (rho_of E RW ZW) (xpa_of E) setup_raw.
Proof.
  intros HE. unfold xpa_of, setup_raw, WW.
  cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches].
  repeat match goal with |- _ /\ _ => split end; apply elem_matches; (exact HE || lia).
Qed.

(** So a run of main's setup and loop on its words that succeeds ends in [loop_end]. *)
Theorem main_start_ok E X RW ZW tau w s0 y S :
  elems_ok E -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 -> leaves_typed w ->
  eval w main_setup (input_of E X RW ZW) = Some s0 -> eval w main_loop_last (VPair s0 y) = Some S ->
  loop_end (rho_of E RW ZW) tau w X (input_of E X RW ZW) S.
Proof.
  intros HE HR HZ Ht Hs HS.
  exact (setup_loop_ok _ tau w X _ RW ZW s0 y S (input_matches E RW ZW HE) HR HZ eq_refl eq_refl eq_refl Ht Hs HS).
Qed.

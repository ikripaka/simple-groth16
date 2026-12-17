(** * [main]'s setup: τ and the END values (A9, box 4)

    Copied in spirit from groth16-bn254/theories/Main/SetupEnd.v (commit a0290b7).  Changed: BLS12-381's END (pe,
    po, r4, r, z12, XE, YE: [pairing.py: PairingCheck.setup, final]); τ is read by [AZ] where the setup computes
    tt = a_τ(z) − z, in the chain's 6th let, so the chain is cut there ([ttail], [tsub]); τ's select is taken out
    on track A's IR ([bshp], a path-directed [sh2]); the table is a case tree of depth 7 with [Drop]s ([bleaf]).

    [setup_rest] is a chain of lets.  After its 5th let, the env y matches [pre_out] (the checker on [ir_pre]),
    and y's part at [XP] is the public input's word X ([ptrack]).  The rest, [ir_setup_post]
    ([Generated/IRSetupEnd.v], all blocks but τ's select, which is [BAny]), selects τ = the table's entry at
    digit (X / 2^248) mod 128 ([sel_eval]); on (τ, y) the block [bshp SELP ir_setup_post] runs as the rest on
    y ([eval_bshp]), and the checker reads it with τ's 6 elements as the variables 17 .. 22 ([tau_in]).  Its
    END values are [end_vals rho] in F_p ([en_out_ok]): pe = pn − pd, po = −pd − pn for pn = (a − t)(a_τ − z),
    pd = (a + t)(a_τ + z) with a = π(a_c) and t = π(w) at z (Relations' [frob_even], [frob_w]), r2^2, r, z^12,
    and −ψ(B) at z ([end_point], [phi]).  [main_end]: the same on main's input words. *)

From Stdlib Require Import List ZArith Lia Setoid Bool.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR.
From BLS12381 Require Import Pairing.Bounds Pairing.Relations Pairing.Bridge Functions.Tighten Main.Windows.
From BLS12381 Require Import Generated.MainSetup Generated.IRSetup Generated.IRSetupEnd Main.Setup Main.Start.
Import ListNotations. Open Scope Z_scope.

(** ** The chain cut after its n-th let *)

Fixpoint ttail (n : nat) (t : term) : term :=
  match n, t with
  | S n', Comp a b => Comp a (ttail n' b)
  | _, _ => Iden
  end.

Fixpoint tsub (n : nat) (t : term) : term :=
  match n, t with
  | S n', Comp _ b => tsub n' b
  | _, _ => t
  end.

Lemma eval_ttail w n : forall t x r, eval w t x = Some r ->
  exists y, eval w (ttail n t) x = Some y /\ eval w (tsub n t) y = Some r.
Proof.
  induction n as [|n IH]; intros t x r H; [exists x; split; [reflexivity | exact H]|].
  destruct t; try (exists x; split; [reflexivity | exact H]).
  cbn [eval] in H. destruct (eval w t1 x) as [m|] eqn:E; [|discriminate H].
  destruct (IH t2 m r H) as (y & Hy & Hr). exists y. cbn [ttail tsub eval]. rewrite E. split; assumption.
Qed.

Fixpoint btail (n : nat) (b : blk) : blk :=
  match n, b with
  | S n', BComp a c => BComp a (btail n' c)
  | _, _ => BPath []
  end.

Definition ir_pre : blk := Eval cbv [btail ir_setup_rest] in btail 5 ir_setup_rest.

Lemma ir_pre_ok : compile ir_pre = ttail 5 setup_rest.
Proof. reflexivity. Qed.
Lemma ir_post_ok : compile ir_setup_post = tsub 5 setup_rest.
Proof. reflexivity. Qed.

(** The env after 5 lets. *)
Definition pre_out := Eval vm_compute in match acheck ir_pre y1_in with Some R => R | None => AUnit end.
Lemma pre_check : acheck ir_pre y1_in = Some pre_out.
Proof. vm_compute. reflexivity. Qed.

(** ** Where the public input's word is in the env: [ptrack] *)

Lemma pget_path x p : forall T y q, pt_ok x T y -> pget p T = PLeaf (Some q) -> get_path p y = get_path q x.
Proof.
  induction p as [|c p IH]; intros T y q HT Hp.
  - cbn [pget] in Hp. subst T. cbn [pt_ok] in HT. rewrite HT. reflexivity.
  - destruct T as [[q0|] | a b]; cbn [pget pt_ok] in Hp, HT; try discriminate Hp.
    + injection Hp as <-. rewrite get_path_app, HT. reflexivity.
    + destruct y as [| | | y1 y2]; try contradiction. destruct HT as [H1 H2].
      destruct c; cbn [get_path]; eapply IH; eassumption.
Qed.

Definition XP : list bool := [true; true; true; true; true; true; false].

Lemma pre_track : pget XP (ptrack ir_pre (PLeaf (Some []))) = PLeaf (Some [true; false]).
Proof. vm_compute. reflexivity. Qed.

(** ** The rest on (τ, y): a path-directed [sh2] on the IR *)

Fixpoint bsub (p : list nat) (b : blk) : blk :=
  match p, b with
  | [], _ => b
  | 1%nat :: p', BComp a _ | 1%nat :: p', BPair a _ => bsub p' a
  | 2%nat :: p', BComp _ c | 2%nat :: p', BPair _ c => bsub p' c
  | _, _ => BUnit
  end.

(** b with its part at p read from the input's first part: (τ, y) in place of y. *)
Fixpoint bshp (p : list nat) (b : blk) : blk :=
  match p, b with
  | [], _ => BPath [false]
  | 1%nat :: p', BComp a c => BComp (bshp p' a) c
  | 1%nat :: p', BPair a c => BPair (bshp p' a) (BUnder [true] c)
  | 2%nat :: p', BPair a c => BPair (BUnder [true] a) (bshp p' c)
  | _, _ => BUnder [true] b
  end.

Lemma eval_bshp w p : forall b y tau, eval w (compile (bsub p b)) y = Some tau ->
  eval w (compile (bshp p b)) (VPair tau y) = eval w (compile b) y.
Proof.
  induction p as [|n p IH]; intros b y tau H.
  - cbn [bsub] in H. cbn [bshp compile at_path eval]. rewrite H. reflexivity.
  - destruct n as [|[|[|n]]]; destruct b; cbn [bsub bshp compile at_path] in *; cbn [eval]; try reflexivity.
    all: rewrite (IH _ _ _ H); reflexivity.
Qed.

(** τ's select: the 7th let's part at SELP (a [BAny]). *)
Definition SELP : list nat := [1; 1; 2; 2; 2; 1; 1]%nat.

Definition post_in : aval := APair (APair (els [UB; UB; UB; UB] 17) (els [UB; UB] 21)) pre_out.
Definition post_out := Eval vm_compute in
  match acheck (bshp SELP ir_setup_post) post_in with Some R => R | None => AUnit end.
Lemma post_check : acheck (bshp SELP ir_setup_post) post_in = Some post_out.
Proof. vm_compute. reflexivity. Qed.
Definition en_out := Eval vm_compute in match post_out with APair _ e => e | _ => AUnit end.
Lemma post_out_eq : exists a, post_out = APair a en_out.
Proof. eexists. vm_compute. reflexivity. Qed.

(** ** Shared parts of field expressions named: [abstr]

    The END values' expressions repeat a = π(a_c), t = π(w) and tt = a_τ(z) − z verbatim (the dots copy their
    operands' expressions); one [ring] on them took 143 s and 163 s, and 249 s at [Qed].  [abstr subs k0 e] names
    each part of e equal to subs' i-th as the variable k0 + i ([pden_abstr]), so each [ring] is small. *)
Fixpoint pexpr_beq (a b : pexpr) : bool :=
  match a, b with
  | PVar n, PVar m => Nat.eqb n m
  | PConst c, PConst d => Z.eqb c d
  | PAdd a1 a2, PAdd b1 b2 | PMul a1 a2, PMul b1 b2 => pexpr_beq a1 b1 && pexpr_beq a2 b2
  | PNeg a1, PNeg b1 => pexpr_beq a1 b1
  | _, _ => false
  end.

Lemma pexpr_beq_eq a : forall b, pexpr_beq a b = true -> a = b.
Proof.
  induction a as [n|c|a1 IH1 a2 IH2|a1 IH1 a2 IH2|a1 IH1]; intros [m|d|b1 b2|b1 b2|b1] H; cbn [pexpr_beq] in H;
    try discriminate H.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IH1 _ H1), (IH2 _ H2). reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IH1 _ H1), (IH2 _ H2). reflexivity.
  - rewrite (IH1 _ H). reflexivity.
Qed.

Fixpoint pfind (subs : list pexpr) (e : pexpr) : option nat :=
  match subs with
  | [] => None
  | s :: r => if pexpr_beq e s then Some 0%nat else option_map S (pfind r e)
  end.

Lemma pfind_ok subs : forall e i, pfind subs e = Some i -> nth i subs (PConst 0) = e.
Proof.
  induction subs as [|s r IH]; intros e i H; cbn [pfind] in H; [discriminate H|].
  destruct (pexpr_beq e s) eqn:E.
  - injection H as <-. symmetry. exact (pexpr_beq_eq _ _ E).
  - destruct (pfind r e) as [j|] eqn:F; cbn [option_map] in H; [|discriminate H].
    injection H as <-. exact (IH _ _ F).
Qed.

Fixpoint abstr (subs : list pexpr) (k0 : nat) (e : pexpr) : pexpr :=
  match pfind subs e with
  | Some i => PVar (k0 + i)
  | None =>
      match e with
      | PAdd a b => PAdd (abstr subs k0 a) (abstr subs k0 b)
      | PMul a b => PMul (abstr subs k0 a) (abstr subs k0 b)
      | PNeg a => PNeg (abstr subs k0 a)
      | _ => e
      end
  end.

Fixpoint vars_lt (k : nat) (e : pexpr) : bool :=
  match e with
  | PVar n => Nat.ltb n k
  | PConst _ => true
  | PAdd a b | PMul a b => vars_lt k a && vars_lt k b
  | PNeg a => vars_lt k a
  end.

Definition ext (rho : nat -> Z) (k0 : nat) (subs : list pexpr) (n : nat) : Z :=
  if Nat.ltb n k0 then rho n else pden rho (nth (n - k0) subs (PConst 0)).

Lemma ext_lt rho k0 subs n : (n < k0)%nat -> ext rho k0 subs n = rho n.
Proof. intros H. unfold ext. rewrite (proj2 (Nat.ltb_lt _ _) H). reflexivity. Qed.

Lemma pden_abstr rho subs k0 e : vars_lt k0 e = true -> pden (ext rho k0 subs) (abstr subs k0 e) = pden rho e.
Proof.
  induction e as [n|c|a IHa b IHb|a IHa b IHb|a IHa]; intros H; cbn [abstr];
    destruct (pfind subs _) as [i|] eqn:E;
    try (cbn [pden]; unfold ext; rewrite (proj2 (Nat.ltb_ge (k0 + i) k0)) by lia;
         replace (k0 + i - k0)%nat with i by lia; rewrite (pfind_ok _ _ _ E); reflexivity);
    cbn [vars_lt pden] in *.
  - unfold ext. rewrite H. reflexivity.
  - reflexivity.
  - apply andb_prop in H as [Ha Hb]. rewrite IHa, IHb by assumption. reflexivity.
  - apply andb_prop in H as [Ha Hb]. rewrite IHa, IHb by assumption. reflexivity.
  - rewrite IHa by assumption. reflexivity.
Qed.

(** The parts: a = π(a_c) (the 6th let's 5th value), tt (its 9th) and t = π(w) (the 5th let's 2nd). *)
Fixpoint leaves (A : aval) : list pexpr :=
  match A with AElem _ _ f => [f] | APair a b => leaves a ++ leaves b | _ => [] end.

Definition env6 := Eval vm_compute in
  match acheck (btail 1 (bshp SELP ir_setup_post)) post_in with Some (APair R _) => R | _ => AUnit end.
Definition A1f := Eval vm_compute in nth 4 (leaves env6) (PConst 0).
Definition TTf := Eval vm_compute in nth 8 (leaves env6) (PConst 0).
Definition T1f := Eval vm_compute in nth 1 (leaves (match pre_out with APair a _ => a | _ => AUnit end)) (PConst 0).
Definition SUBS : list pexpr := [A1f; TTf; T1f].

Definition endf (j : nat) : pexpr := nth j (leaves en_out) (PConst 0).
Definition ENDA := Eval vm_compute in map (abstr SUBS 30) (leaves en_out).

Lemma enda_eq j : abstr SUBS 30 (endf j) = nth j ENDA (PConst 0).
Proof.
  unfold endf. rewrite <- (map_nth (abstr SUBS 30) (leaves en_out) (PConst 0) j).
  change (abstr SUBS 30 (PConst 0)) with (PConst 0).
  replace (map (abstr SUBS 30) (leaves en_out)) with ENDA by (vm_compute; reflexivity). reflexivity.
Qed.

Lemma endf_vars j : vars_lt 30 (endf j) = true.
Proof.
  unfold endf. assert (H : forallb (vars_lt 30) (leaves en_out) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. destruct (Nat.lt_ge_cases j (length (leaves en_out))) as [Hj|Hj].
  - apply H, nth_In, Hj.
  - rewrite nth_overflow by exact Hj. reflexivity.
Qed.

(** ** The END values in F_p

    At z (variable 0), r (1), r2 (2), B (5 .. 8), a_c (11 .. 16) and τ (17 .. 22): pe = pn − pd and po = −pd − pn
    for pn = (a − t)(a_τ − z), pd = (a + t)(a_τ + z), a = π(a_c) at z ([frob_even]), t = π(w) at z ([frob_w]),
    a_τ = τ at z^2 ([pairing.py: last_relation]: N pn − D pd = fe pe + fo po for N = fe − fo, D = fe + fo); then
    r2^2, r, z^12, and −ψ(B) at z ([end_point], [phi]). *)
Definition ac_of (rho : nat -> Z) : list Z := [rho 11%nat; rho 12%nat; rho 13%nat; rho 14%nat; rho 15%nat; rho 16%nat].
Definition tau_of (rho : nat -> Z) : list Z := [rho 17%nat; rho 18%nat; rho 19%nat; rho 20%nat; rho 21%nat; rho 22%nat].

Definition end_pn (z : Z) (ac tau : list Z) : Z :=
  let R := num_ring z in rmul R (rsub R (frob_even R ac) (frob_w R)) (rsub R (reven R tau) (rX R)).
Definition end_pd (z : Z) (ac tau : list Z) : Z :=
  let R := num_ring z in rmul R (radd R (frob_even R ac) (frob_w R)) (radd R (reven R tau) (rX R)).

Definition end_vals (rho : nat -> Z) : list Z :=
  let z := rho 0%nat in let R := num_ring z in
  let pn := end_pn z (ac_of rho) (tau_of rho) in let pd := end_pd z (ac_of rho) (tau_of rho) in
  let e := end_point ((rho 5%nat, rho 6%nat), (rho 7%nat, rho 8%nat)) in
  [rsub R pn pd; rsub R (rsub R (rk R 0) pd) pn; rmul R (rk R (rho 2%nat)) (rk R (rho 2%nat)); rk R (rho 1%nat);
   z ^ 12 mod p; phi R (fst e); phi R (snd e)].

Definition end_val (rho : nat -> Z) (j : nat) : Z := nth j (end_vals rho) 0.

Fixpoint abounds (A : aval) : list (Z * Z) :=
  match A with AElem b0 b1 _ => [(b0, b1)] | APair a b => abounds a ++ abounds b | _ => [] end.
Definition END_B : list (Z * Z) := Eval vm_compute in abounds en_out.

(** [en_out] is the 7 END values, as [els] packs them, with their bounds [END_B] and expressions [endf j]. *)
Lemma en_out_eq :
  en_out = balanced APair AUnit (map (fun j => AElem (fst (nth j END_B (0, 0))) (snd (nth j END_B (0, 0))) (endf j))
                                     (seq 0 7)).
Proof. vm_compute. reflexivity. Qed.

Lemma END_B_KB : Forall (fun b => fst b <= fst KB /\ snd b <= snd KB) END_B.
Proof. repeat constructor; vm_compute; congruence. Qed.

Lemma ext_A rho : ext rho 30 SUBS 30 = pden rho A1f.
Proof. reflexivity. Qed.
Lemma ext_TT rho : ext rho 30 SUBS 31 = pden rho TTf.
Proof. reflexivity. Qed.
Lemma ext_T1 rho : ext rho 30 SUBS 32 = pden rho T1f.
Proof. reflexivity. Qed.

Definition A1a := Eval vm_compute in abstr [T1f] 30 A1f.
Lemma A1a_eq : abstr [T1f] 30 A1f = A1a.
Proof. vm_compute. reflexivity. Qed.

Section EndSpec.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).
  Variable rho : nat -> Z.
  Let z := rho 0%nat.

  Lemma t1_ok : eqp (pden rho T1f) (frob_w (num_ring z)).
  Proof.
    unfold T1f. cbn [pden]. unfold z.
    cbv [frob_w FROB_W fold_left xpow num_ring radd rmul rk rX fst snd].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  Lemma tt_ok : eqp (pden rho TTf) (rsub (num_ring z) (reven (num_ring z) (tau_of rho)) (rX (num_ring z))).
  Proof.
    unfold TTf. cbn [pden]. unfold z, tau_of.
    cbv [num_ring rsub reven rX peval fold_right].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  Lemma a1_ok : eqp (pden rho A1f) (frob_even (num_ring z) (ac_of rho)).
  Proof.
    rewrite <- (pden_abstr rho [T1f] 30 A1f) by (vm_compute; reflexivity). rewrite A1a_eq. unfold A1a. cbn [pden].
    change (ext rho 30 [T1f] 30) with (pden rho T1f). rewrite !ext_lt by lia. rewrite t1_ok.
    unfold frob_even. generalize (frob_w (num_ring z)). intros T.
    unfold ac_of, z. cbv [fold_left tl rev app last num_ring radd rmul rk].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  (** pe and po, each [ring] on the named parts. *)
  Lemma endf_pq j : (j < 2)%nat -> eqp (pden rho (endf j)) (end_val rho j).
  Proof.
    intros Hj. rewrite <- (pden_abstr rho SUBS 30 (endf j)) by apply endf_vars. rewrite enda_eq.
    unfold end_val, end_vals, end_pn, end_pd. cbv zeta.
    destruct j as [|[|j]]; [| | lia]; unfold ENDA; cbn [nth pden].
    all: rewrite ?ext_A, ?ext_TT, ?ext_T1, ?ext_lt by lia; rewrite a1_ok, tt_ok, t1_ok; unfold z.
    all: generalize (frob_even (num_ring (rho 0%nat)) (ac_of rho)) (frob_w (num_ring (rho 0%nat)))
           (reven (num_ring (rho 0%nat)) (tau_of rho)); intros A T RT.
    all: cbn [num_ring radd rsub rmul rk rX]; repeat setoid_rewrite mod_eqp; ring.
  Qed.

  Lemma endf_rest j : (2 <= j < 7)%nat -> eqp (pden rho (endf j)) (end_val rho j).
  Proof.
    intros Hj. rewrite <- (pden_abstr rho SUBS 30 (endf j)) by apply endf_vars. rewrite enda_eq.
    unfold end_val, end_vals. cbv zeta.
    destruct j as [|[|[|[|[|[|[|j]]]]]]]; try lia; unfold ENDA; cbn [nth pden]; rewrite ?ext_lt by lia; unfold z.
    - cbn [num_ring rmul rk]. repeat setoid_rewrite mod_eqp. ring.
    - cbn [num_ring rk]. repeat setoid_rewrite mod_eqp. reflexivity.
    - cbn [Z.pow Z.pow_pos Pos.iter]. repeat setoid_rewrite mod_eqp. ring.
    - cbv [end_point g2_neg g2_frobenius f2mul f2conj f2neg phi U X3 X2 num_ring radd rsub rmul rk rX fst snd PSI_X PSI_Y].
      repeat setoid_rewrite mod_eqp. ring.
    - cbv [end_point g2_neg g2_frobenius f2mul f2conj f2neg phi U X3 X2 num_ring radd rsub rmul rk rX fst snd PSI_X PSI_Y].
      repeat setoid_rewrite mod_eqp. ring.
  Qed.
End EndSpec.

Lemma en_out_ok rho : weaken_ok rho (end_val rho) en_out (els END_B 0).
Proof.
  rewrite en_out_eq. unfold END_B, els.
  cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok nth].
  repeat match goal with |- _ /\ _ => split end; try apply Z.le_refl.
  all: cbn [pden]; change q with p; lazymatch goal with |- ?a mod p = ?b mod p => change (eqp a b) end.
  all: first [apply endf_pq; lia | apply endf_rest; lia].
Qed.

(** ** τ's select: bits 254 .. 248 of the public input's word, then a case tree of depth 7

    [select_const] for a digit that is not byte-aligned reads its bits one by one ([curve.py: select_const]):
    (b, rest), each branch sees (1, rest) and the next level reads rest through a [Drop] ([undrop]); the leaves
    are a table entry, a constant of 8 words and one of 4, as the windows' ([Windows.ent]). *)
Definition sel_t : term := Eval cbv [bsub ir_setup_post] in
  match bsub SELP ir_setup_post with BAny t => t | _ => Unit end.
Lemma sel_sub : bsub SELP ir_setup_post = BAny sel_t.
Proof. reflexivity. Qed.

Definition undrop (k : nat) (t : term) : term :=
  match k, t with O, _ => t | S _, Drop u => u | S _, _ => Unit end.

Fixpoint bleaf (k : nat) (t : term) (x : Z) : Z * Z :=
  match k, t with
  | O, Comp Unit (Pair (Comp Unit (Const _ c1)) (Comp Unit (Const _ c2))) => (c1, c2)
  | S k', Case a b => bleaf k' (undrop k' (if Z.odd (x / 2 ^ Z.of_nat k') then b else a)) x
  | _, _ => (0, 0)
  end.

Fixpoint bok (k : nat) (t : term) : bool :=
  match k, t with
  | O, Comp Unit (Pair (Comp Unit (Const 11 c1)) (Comp Unit (Const 10 c2))) =>
      forallb (fun e => snd e <=? TOP) (ent c1 c2)
  | S k', Case a b => bok k' (undrop k' a) && bok k' (undrop k' b)
  | _, _ => false
  end.

Lemma bleaf_leaf w t v x : bok 0 t = true -> eval w t v = Some (ent_val (fst (bleaf 0 t x)) (snd (bleaf 0 t x))).
Proof.
  intros Ht. destruct t; try discriminate Ht; cbn [bok] in Ht.
  all: repeat match type of Ht with
       | match ?u with _ => _ end = true => destruct u; try discriminate Ht
       end.
  all: cbn [eval bleaf fst snd]; rewrite <- encode_ent; reflexivity.
Qed.

Lemma bleaf_eval w k : forall t x, bok (S k) t = true ->
  eval w t (bitlist (S k) x) = Some (ent_val (fst (bleaf (S k) t x)) (snd (bleaf (S k) t x))).
Proof.
  induction k as [|k IH]; intros t x Ht; destruct t; try discriminate Ht; cbn [bok] in Ht;
    apply andb_prop in Ht as [Ha Hb]; cbn [bitlist bleaf]; destruct (Z.odd (x / 2 ^ Z.of_nat _)); cbn [bit eval undrop].
  - apply (bleaf_leaf w _ _ x), Hb.
  - apply (bleaf_leaf w _ _ x), Ha.
  - destruct t2; try discriminate Hb. cbn [eval undrop]. apply IH, Hb.
  - destruct t1; try discriminate Ha. cbn [eval undrop]. apply IH, Ha.
Qed.

Lemma bleaf_top k : forall t x, bok k t = true ->
  forall i, (i < 6)%nat -> snd (nth i (ent (fst (bleaf k t x)) (snd (bleaf k t x))) (0, 0)) <= TOP.
Proof.
  induction k as [|k IH]; intros t x Ht.
  - destruct t; try discriminate Ht. cbn [bok] in Ht.
    repeat match type of Ht with
           | match ?u with _ => _ end = true => destruct u; try discriminate Ht
           end.
    cbn [bleaf fst snd]. rewrite forallb_forall in Ht. intros i Hi.
    apply Z.leb_le, Ht, nth_In. cbn [ent length]. exact Hi.
  - destruct t; try discriminate Ht. cbn [bok] in Ht. apply andb_prop in Ht as [Ha Hb].
    cbn [bleaf]. destruct (Z.odd (x / 2 ^ Z.of_nat k)); [apply IH, Hb | apply IH, Ha].
Qed.

(** The 8-bit path to bit b of a word ([low (bpath b) = b]). *)
Definition bpath (b : Z) : list bool := map (fun k => negb (Z.testbit b (7 - k))) [0; 1; 2; 3; 4; 5; 6; 7].

Definition CT : term := Eval cbv [sel_t] in match sel_t with Comp _ c => c | _ => Unit end.
Lemma sel_eq :
  sel_t = Comp (pairs (map (fun b => at_path (XP ++ bpath b) Iden) [254; 253; 252; 251; 250; 249; 248] ++ [Unit])) CT.
Proof. reflexivity. Qed.
Lemma CT_ok : bok 7 CT = true.
Proof. vm_compute. reflexivity. Qed.

(** τ for the public input's word X: the entry at digit X / 2^248 (X < 2^255: its bits 254 .. 248). *)
Definition tau_ent (X : Z) : Z * Z := bleaf 7 CT (X / 2 ^ 248).
Definition tau_els (X : Z) : list (Z * Z) := ent (fst (tau_ent X)) (snd (tau_ent X)).
Definition tau_val (X : Z) (i : nat) : Z := fe2 (fst (nth i (tau_els X) (0, 0))) (snd (nth i (tau_els X) (0, 0))).
Definition tau_vals (X : Z) : list Z := map (tau_val X) (seq 0 6).

Lemma bits7 X :
  bitlist 7 (X / 2 ^ 248) =
  VPair (bit (Z.odd (X / 2 ^ low (bpath 254)))) (VPair (bit (Z.odd (X / 2 ^ low (bpath 253))))
  (VPair (bit (Z.odd (X / 2 ^ low (bpath 252)))) (VPair (bit (Z.odd (X / 2 ^ low (bpath 251))))
  (VPair (bit (Z.odd (X / 2 ^ low (bpath 250)))) (VPair (bit (Z.odd (X / 2 ^ low (bpath 249))))
  (VPair (bit (Z.odd (X / 2 ^ low (bpath 248)))) VUnit)))))).
Proof. cbn [bitlist]. rewrite !Z.div_div by (first [apply Z.pow_nonzero | apply Z.pow_pos_nonneg]; lia). reflexivity. Qed.

Lemma sel_eval w y X : get_path XP y = Some (encode 8 X) ->
  eval w sel_t y = Some (ent_val (fst (tau_ent X)) (snd (tau_ent X))).
Proof.
  intros Hy. rewrite sel_eq. cbn [map app pairs eval]. rewrite !eval_at_path, !get_path_app, Hy.
  rewrite !(get_path_bit _ 8) by reflexivity. cbn [eval]. rewrite <- bits7. apply bleaf_eval, CT_ok.
Qed.

Lemma tau_matches rho X : (forall i, (i < 6)%nat -> rho (17 + i)%nat = tau_val X i) ->
  matches rho (ent_val (fst (tau_ent X)) (snd (tau_ent X))) (APair (els [UB; UB; UB; UB] 17) (els [UB; UB] 21)).
Proof.
  intros Hr. pose proof (bleaf_top 7 CT (X / 2 ^ 248) CT_ok) as Ht. fold (tau_ent X) in Ht.
  unfold tau_val, tau_els in Hr. set (c1 := fst (tau_ent X)) in *. set (c2 := snd (tau_ent X)) in *.
  unfold ent_val. cbv zeta. els_cbv.
  repeat apply matches_pair_intro.
  all: match goal with |- matches _ (elem (fst (nth ?i _ _)) _) _ =>
         pose proof (Ht i ltac:(lia)) as Hti; pose proof (ent_range c1 c2 i ltac:(lia)) as Hrg;
         pose proof (Hr i ltac:(lia)) as Hri; cbn [Nat.add] in Hri
       end.
  all: apply Windows.elem_matches; unfold UB, TOP, WORD_MAX in *; cbn [fst snd]; try lia.
  all: cbn [pden]; rewrite Hri; apply Windows.fe2_mod.
Qed.

(** ** A run of the setup that succeeds: its END values in F_p *)

Lemma post_out_eq2 : exists a b, post_out = APair (APair a b) en_out.
Proof. eexists _, _. vm_compute. reflexivity. Qed.

Theorem setup_end_spec rho w X xpa RW ZW s0 :
  matches rho xpa setup_raw -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  rho 0%nat = wval ZW -> rho 1%nat = wval RW -> rho 2%nat = fe2 (RW mod 2 ^ 128) 0 ->
  (forall i, (i < 6)%nat -> rho (17 + i)%nat = tau_val X i) ->
  eval w main_setup (VPair (encode 8 X) (VPair xpa (VPair (encode 8 RW) (encode 8 ZW)))) = Some s0 ->
  exists start h run en, s0 = VPair (VPair (VPair start h) run) en /\ matches (end_val rho) en (els END_B 0).
Proof.
  intros Hm HR HZ H0 H1 H2 Htau Hs.
  destruct (setup_split w _ s0 Hs) as (t & y1 & out & h & Ht0 & H1e & Hr & _ & Hp).
  pose proof (setup_tighten rho w _ xpa _ t Hm Ht0) as Htight.
  destruct (l1_eval w _ xpa RW ZW y1 H1e) as (zv & rv & Ez & Er & Ey1).
  assert (Hin : matches rho y1 y1_in).
  { rewrite Ey1. unfold y1_in. apply matches_pair_intro; [apply matches_pair_intro; [apply matches_pair_intro |] |].
    - exact (word_at w rho ZW 0 HZ H0 zv Ez).
    - exact (word_at w rho RW 1 HR H1 rv Er).
    - exact (r2_matches rho RW HR H2).
    - apply matches_pair_intro; [exact I | apply matches_pair_intro; [exact Htight | exact I]]. }
  destruct (eval_ttail w 5 setup_rest y1 out Hr) as (y & Hy & Hpost).
  rewrite <- ir_pre_ok in Hy. rewrite <- ir_post_ok in Hpost.
  pose proof (acheck_sound rho w _ _ _ _ _ pre_check Hin Hy) as HY.
  assert (HT0 : pt_ok y1 (PLeaf (Some [])) y1) by reflexivity.
  pose proof (ptrack_ok w y1 _ _ _ _ HT0 Hy) as HT.
  assert (HX : get_path XP y = Some (encode 8 X)) by (rewrite (pget_path _ _ _ _ _ HT pre_track), Ey1; reflexivity).
  assert (Hsub : eval w (compile (bsub SELP ir_setup_post)) y = Some (ent_val (fst (tau_ent X)) (snd (tau_ent X))))
    by (rewrite sel_sub; exact (sel_eval w y X HX)).
  pose proof (eval_bshp w SELP ir_setup_post y _ Hsub) as Hb. rewrite Hpost in Hb.
  assert (Hpin : matches rho (VPair (ent_val (fst (tau_ent X)) (snd (tau_ent X))) y) post_in)
    by (apply matches_pair_intro; [exact (tau_matches rho X Htau) | exact HY]).
  pose proof (acheck_sound rho w _ _ _ _ _ post_check Hpin Hb) as HO.
  destruct post_out_eq2 as (a & b & Ha). rewrite Ha in HO.
  apply matches_pair_inv in HO as (sr & en & -> & Hsr & Hen).
  apply matches_pair_inv in Hsr as (start & run & -> & _ & _).
  unfold setup_rep in Hp. cbn [eval] in Hp. injection Hp as <-.
  exists start, h, run, en. split; [reflexivity|].
  exact (matches_weaken _ _ _ _ _ Hen (en_out_ok rho)).
Qed.

(** ** On main's input words ([Start.input_of]): the variables 17 .. 22 are τ's values for the public input X *)
Definition rho_tau (E : nat -> Z * Z) (X RW ZW : Z) (i : nat) : Z :=
  if Nat.ltb i 17 then rho_of E RW ZW i else tau_val X (i - 17).

Lemma tau_of_rho_tau E X RW ZW : tau_of (rho_tau E X RW ZW) = tau_vals X.
Proof. reflexivity. Qed.

Corollary main_end E X RW ZW w s0 :
  elems_ok E -> 0 <= RW < 2 ^ 256 -> 0 <= ZW < 2 ^ 256 ->
  eval w main_setup (input_of E X RW ZW) = Some s0 ->
  exists start h run en, s0 = VPair (VPair (VPair start h) run) en /\
    matches (end_val (rho_tau E X RW ZW)) en (els END_B 0).
Proof.
  intros HE HR HZ Hs.
  apply (setup_end_spec (rho_tau E X RW ZW) w X (xpa_of E) RW ZW s0); try reflexivity; try assumption.
  - unfold xpa_of, setup_raw, WW.
    cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat matches].
    repeat match goal with |- _ /\ _ => split end; apply (Start.elem_matches E RW ZW); (exact HE || lia).
  - intros i Hi. unfold rho_tau. rewrite (proj2 (Nat.ltb_ge (17 + i) 17)) by lia.
    replace (17 + i - 17)%nat with i by lia. reflexivity.
Qed.

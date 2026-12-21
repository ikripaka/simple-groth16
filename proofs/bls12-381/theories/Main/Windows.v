(** * The window factors of [main]'s steps with windows (A8, box 5)

    Copied from groth16-bn254/theories/Main/Windows.v (commit a0290b7).  Changed: a window's factor is a − w, one
    value at z, a(z) − z ([pairing.py: win_factors], [AZ]), not T6 on a pair; no κ; a table entry is a in F_p6,
    6 elements, as a constant of 8 words and one of 4 ([PairingCheck.table_entry]).

    A step with windows computes g_D before it calls [STEP_A] or [STEP_DG] ([pairing.py: win_factors]): in an
    environment of its own, ((X, (z, z^2, z^4, .., z^10)), base) with X the input's word and base c_p (at an
    addition), it selects for each window the table entry a that a byte of X picks ([select_const]), computes
    a(z) − z ([AZ]), and multiplies the results and the base ([PairingCheck.prod]).  Here: one window,
    [wcall_ok]. *)

From Stdlib Require Import ZArith List Lia Bool.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Blocks Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.Functions Functions.Words Functions.Tighten Functions.Eval.
Import ListNotations.
Open Scope Z_scope.

(** ** An entry's elements

    A wide constant of 2^(k+9) bits is a tree of elements (two words each), most significant first. *)

(** The two words of an element given as a 512-bit number.  Shifts and masks, not divisions: the VM divides
    numbers of 2048 bits slowly ([tab_ok6] on one table took 40 s with divisions). *)
Definition eword (y : Z) : Z * Z := (Z.land (Z.shiftr y 256) (Z.ones 256), Z.land y (Z.ones 256)).

Lemma encode9_elem y : encode 9 y = elem (fst (eword y)) (snd (eword y)).
Proof.
  rewrite (encode_S 8). unfold elem, eword. cbn [fst snd].
  rewrite !Z.land_ones, Z.shiftr_div_pow2 by lia. change (2 ^ 256) with (modulus 8). rewrite !encode_mod.
  reflexivity.
Qed.

(** An entry (c1, c2): 4 elements in c1 (2048 bits), 2 in c2 (1024 bits), most significant first. *)
Definition ent (c1 c2 : Z) : list (Z * Z) :=
  [eword (Z.shiftr c1 1536); eword (Z.shiftr c1 1024); eword (Z.shiftr c1 512); eword c1;
   eword (Z.shiftr c2 512); eword c2].

Definition ent_val (c1 c2 : Z) : value :=
  let e := ent c1 c2 in
  let el i := elem (fst (nth i e (0, 0))) (snd (nth i e (0, 0))) in
  VPair (VPair (VPair (el 0%nat) (el 1%nat)) (VPair (el 2%nat) (el 3%nat))) (VPair (el 4%nat) (el 5%nat)).

Lemma encode_ent c1 c2 : VPair (encode 11 c1) (encode 10 c2) = ent_val c1 c2.
Proof.
  rewrite (encode_S 10 c1), !(encode_S 9), !encode9_elem. unfold ent_val, ent. cbn [nth].
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by (vm_compute; congruence).
  change (modulus 10 * modulus 9) with (2 ^ 1536). change (modulus 10) with (2 ^ 1024).
  change (modulus 9) with (2 ^ 512). reflexivity.
Qed.

(** ** A table: a case tree of depth 8 over 256 entries *)

Fixpoint tleaf6 (k : nat) (t : term) (x : Z) : Z * Z :=
  match k, t with
  | O, Comp Unit (Pair (Comp Unit (Const _ c1)) (Comp Unit (Const _ c2))) => (c1, c2)
  | S k', Case a b => if Z.odd (x / 2 ^ Z.of_nat k') then tleaf6 k' b x else tleaf6 k' a x
  | _, _ => (0, 0)
  end.

(** Every entry is a constant of 8 words and one of 4, each element's second word below 2^128. *)
Fixpoint tab_ok6 (k : nat) (t : term) : bool :=
  match k, t with
  | O, Comp Unit (Pair (Comp Unit (Const 11 c1)) (Comp Unit (Const 10 c2))) =>
      forallb (fun e => snd e <=? TOP) (ent c1 c2)
  | S k', Case a b => tab_ok6 k' a && tab_ok6 k' b
  | _, _ => false
  end.

Lemma tab_eval6 w k t x c :
  tab_ok6 k t = true ->
  eval w t (VPair (nsum k x) c) = Some (ent_val (fst (tleaf6 k t x)) (snd (tleaf6 k t x))).
Proof.
  revert t; induction k as [|k IH]; intros t Ht.
  - destruct t; try discriminate; cbn [tab_ok6] in Ht.
    all: repeat match type of Ht with
         | match ?u with _ => _ end = true => destruct u; try discriminate
         end.
    all: cbn [eval tleaf6 fst snd]; rewrite <- encode_ent; reflexivity.
  - destruct t; try discriminate. cbn [tab_ok6] in Ht. apply andb_prop in Ht. destruct Ht as [Ha Hb].
    cbn [nsum tleaf6]. destruct (Z.odd (x / 2 ^ Z.of_nat k)); cbn [eval]; [apply IH, Hb | apply IH, Ha].
Qed.

Lemma tab_top6 k t x : tab_ok6 k t = true ->
  forall i, (i < 6)%nat -> snd (nth i (ent (fst (tleaf6 k t x)) (snd (tleaf6 k t x))) (0, 0)) <= TOP.
Proof.
  revert t; induction k as [|k IH]; intros t Ht.
  - destruct t; try discriminate. cbn [tab_ok6] in Ht.
    repeat match type of Ht with
           | match ?u with _ => _ end = true => destruct u; try discriminate
           end.
    cbn [tleaf6 fst snd]. rewrite forallb_forall in Ht. intros i Hi.
    apply Z.leb_le, Ht, nth_In. cbn [ent length]. exact Hi.
  - destruct t; try discriminate. cbn [tab_ok6] in Ht. apply andb_prop in Ht. destruct Ht as [Ha Hb].
    cbn [tleaf6]. destruct (Z.odd (x / 2 ^ Z.of_nat k)); [apply IH, Hb | apply IH, Ha].
Qed.

Lemma eword_range y : 0 <= fst (eword y) < 2 ^ 256 /\ 0 <= snd (eword y) < 2 ^ 256.
Proof. unfold eword. cbn [fst snd]. rewrite !Z.land_ones by lia. split; apply Z.mod_pos_bound; lia. Qed.

(** ** One window: [AZ] on the selected entry and (z, z^2, z^4, .., z^10)

    The window runs on its environment env: X (the input's word) at the path px, zs = (z, z^2, z^4, .., z^10) at
    pz.  At an addition env = ((X, zs), c_p): px = [false; false], pz = [false; true]; at a doubling with
    windows env = (X, zs): px = [false], pz = [true].  [q] is the byte's path in X (5 steps). *)

(** The digit: X from the byte at the path q down; its low 8 bits select the entry. *)
Definition wdig (X : Z) (q : list bool) : Z := X / modulus 3 ^ low q.

Definition wsel_t (px q : list bool) (tbl : term) : term := Comp (Comp (at_path (px ++ q) Iden) DIGIT8) tbl.

Definition wcall (px pz q : list bool) (tbl : term) : term := Comp (Pair (wsel_t px q tbl) (at_path pz Iden)) AZ.

Lemma wsel w px q tbl env X :
  get_path px env = Some (encode 8 X) -> length q = 5%nat -> tab_ok6 8 tbl = true ->
  eval w (wsel_t px q tbl) env =
    Some (ent_val (fst (tleaf6 8 tbl (wdig X q))) (snd (tleaf6 8 tbl (wdig X q)))).
Proof.
  intros Hx Hq Ht.
  assert (Hg : get_path (px ++ q) env = Some (encode 3 (wdig X q))).
  { rewrite get_path_app, Hx.
    replace (encode 8 X) with (encode (length q + 3) X) by (rewrite Hq; reflexivity). apply get_path_word. }
  unfold wsel_t. cbn [eval]. rewrite eval_at_path, Hg. cbn [eval]. rewrite DIGIT8_eval. apply tab_eval6, Ht.
Qed.

(** [AZ]'s valuation: the entry's 6 values in F_q, then the 6 powers of z. *)
Definition azv (e : list (Z * Z)) (zv : list Z) : nat -> Z :=
  fun i => nth i (map (fun p => fe2 (fst p) (snd p)) e ++ zv) 0.

(** The window's value in F_q: a(z) − z for the entry's a and z, z^2, z^4, .., z^10 ([az_spec]). *)
Definition wval (e : list (Z * Z)) (zv : list Z) : Z := nth 0 (az_spec (azv e zv)) 0.

Lemma ent_range c1 c2 i :
  (i < 6)%nat -> 0 <= fst (nth i (ent c1 c2) (0, 0)) < 2 ^ 256 /\ 0 <= snd (nth i (ent c1 c2) (0, 0)) < 2 ^ 256.
Proof. intros Hi. do 6 (destruct i as [|i]; [apply eword_range|]). lia. Qed.

Lemma elem_matches rho X0 X1 b0 b1 f :
  0 <= X0 <= b0 -> 0 <= X1 <= b1 -> X0 < 2 ^ 256 -> X1 < 2 ^ 256 -> fe2 X0 X1 = pden rho f mod q ->
  matches rho (elem X0 X1) (AElem b0 b1 f).
Proof. intros H0 H1 W0 W1 Hf. cbn [matches]. unfold melem. exists X0, X1. auto 7. Qed.

Lemma fe2_mod X0 X1 : fe2 X0 X1 = fe2 X0 X1 mod q.
Proof. unfold fe2. rewrite Z.mod_mod by (vm_compute; congruence). reflexivity. Qed.

Lemma ent_matches c1 c2 zv :
  (forall i, (i < 6)%nat -> snd (nth i (ent c1 c2) (0, 0)) <= TOP) ->
  matches (azv (ent c1 c2) zv) (ent_val c1 c2) (APair (els [UB; UB; UB; UB] 0) (els [UB; UB] 4)).
Proof.
  intros Ht. unfold ent_val. cbv zeta. els_cbv.
  repeat apply matches_pair_intro.
  all: match goal with |- matches _ (elem (fst (nth ?i _ _)) _) _ =>
         pose proof (Ht i ltac:(lia)) as Hti; pose proof (ent_range c1 c2 i ltac:(lia)) as Hr;
         set (e := nth i (ent c1 c2) (0, 0)) in *
       end.
  all: apply elem_matches; unfold UB, TOP, WORD_MAX in *; cbn [fst snd]; try lia.
  all: unfold azv; cbn [pden]; subst e; cbn [nth map app]; apply fe2_mod.
Qed.

(** One window: if [wcall] succeeds, its result is an element within [azb] whose value in F_q is [wval]. *)
Theorem wcall_ok w px pz q tbl env X zs zv r :
  get_path px env = Some (encode 8 X) -> get_path pz env = Some zs ->
  length q = 5%nat -> tab_ok6 8 tbl = true ->
  matches (fun i => nth (i - 6) zv 0) zs (els [KB; KB; KB; KB; KB; KB] 6) ->
  eval w (wcall px pz q tbl) env = Some r ->
  matches (fun _ => wval (ent (fst (tleaf6 8 tbl (wdig X q))) (snd (tleaf6 8 tbl (wdig X q)))) zv) r (els [azb] 0).
Proof.
  intros Hx Hz Hq Ht Hzs H.
  set (c1 := fst (tleaf6 8 tbl (wdig X q))). set (c2 := snd (tleaf6 8 tbl (wdig X q))).
  unfold wcall in H. cbn [eval] in H. rewrite (wsel w px q tbl env X Hx Hq Ht), eval_at_path, Hz in H.
  fold c1 c2 in H. cbn [eval] in H.
  assert (Hin : matches (azv (ent c1 c2) zv) (VPair (ent_val c1 c2) zs) az_in).
  { unfold az_in. apply matches_pair_intro.
    - apply ent_matches. apply tab_top6, Ht.
    - eapply matches_weaken; [exact Hzs|].
      cbv [els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat].
      repeat match goal with |- _ /\ _ => split end; try lia.
      all: cbn [pden]; unfold azv; cbn [map ent app nth Nat.sub]; reflexivity. }
  pose proof (AZ_spec w _ _ _ Hin H) as HR.
  eapply matches_weaken; [exact HR|].
  cbv [az_state els balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok].
  repeat match goal with |- _ /\ _ => split end; try lia.
  cbn [pden]. unfold wval. reflexivity.
Qed.

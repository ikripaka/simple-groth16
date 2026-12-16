(** * The product of a step's window factors, through the checker (A8, box 5)

    A step with windows computes g_D as [Comp env (Comp (Pair windows Iden) PROD)] ([pairing.py: win_factors]):
    the windows give a(z) − z each ([Main/Windows.v]: [wcall_ok]), and PROD multiplies them, and c_p at an
    addition, by [Fp.dot]s ([PairingCheck.prod]).  PROD is cut out of the step's body ([Generated/MainLoop.v]) and
    out of its IR ([Generated/IRLoop.v], [tools/ir2rocq.py --loop]) by the same [match]; [compile] of the one is
    the other by [vm_compute], and [acheck] gives g_D's bound and its value: the product.

    PROD's input is (the window values, env): at an addition env = ((X, zs), c_p), at a doubling (X, zs).  The
    variables: the window values 0 to n − 1, z, .., z^10 8 to 13, c_p 14. *)

From Stdlib Require Import ZArith List Lia Ring ZArithRing.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Base.Params Base.Zp Arith.Constants Arith.Dot Cert.IR Pairing.Bounds.
From BLS12381 Require Import Generated.Functions Generated.MainLoop Generated.IRLoop Main.Steps Functions.Eval.
Import ListNotations.
Open Scope Z_scope.

(** ** PROD, in a body and in its IR *)

(** At an addition: [Pair (Pair (Comp (Pair (Pair st leaf) (Pair (Pair xbyb WIN) d)) STEP_A) sha) run]. *)
Definition prod_a (b : blk) : blk :=
  match b with BPair (BPair (BComp (BPair _ (BPair (BPair _ (BComp _ (BComp _ P))) _)) _) _) _ => P | _ => BUnit end.
Definition tprod_a (t : term) : term :=
  match t with Pair (Pair (Comp (Pair _ (Pair (Pair _ (Comp _ (Comp _ P))) _)) _) _) _ => P | _ => Unit end.

(** At a doubling: [Pair (Pair (Comp (Pair (Pair st leaf) (Pair WIN d)) STEP_DG) sha) run]. *)
Definition prod_d (b : blk) : blk :=
  match b with BPair (BPair (BComp (BPair _ (BPair (BComp _ (BComp _ P)) _)) _) _) _ => P | _ => BUnit end.
Definition tprod_d (t : term) : term :=
  match t with Pair (Pair (Comp (Pair _ (Pair (Comp _ (Comp _ P)) _)) _) _) _ => P | _ => Unit end.

(** PROD's input: n window values within [azb], then env. *)
Definition prod_in_a (n : nat) : aval :=
  APair (els (repeat azb n) 0) (APair (APair AAny (els (repeat KB 6) 8)) (els [GB] 14)).
Definition prod_in_d (n : nat) : aval :=
  APair (els (repeat azb n) 0) (APair AAny (els (repeat KB 6) 8)).

(** g_D's value: the product of the window values, times c_p at an addition. *)
Definition wprod (n : nat) (rho : nat -> Z) : Z := fold_left (fun acc i => acc * rho i) (seq 0 n) 1.

Definition gd_a (n : nat) (rho : nat -> Z) : list Z := [wprod n rho * rho 14%nat].
Definition gd_d (n : nat) (rho : nat -> Z) : list Z := [wprod n rho].

Ltac prod_check := vm_compute; reflexivity.

Ltac prod_next out spec :=
  unfold out, els;
  cbv [balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add weaken_ok repeat];
  repeat match goal with |- _ /\ _ => split end;
  match goal with
  | |- _ <= _ => vm_compute; congruence
  | |- ?a mod q = ?b mod q => change (eqp a b); cbn [pden nth spec]; unfold wprod; cbn [seq fold_left]; ring
  end.

Section Prods.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  (** *** Step 1: an addition with 8 windows ([n11814]) *)
  Definition prod1_ir : blk := Eval cbv delta [ir_n11814 prod_a] beta iota in prod_a ir_n11814.
  Definition prod1_t : term := Eval cbv delta [n11814 body_of tprod_a] beta iota in tprod_a (body_of n11814).
  Lemma prod1_comp : compile prod1_ir = prod1_t.
  Proof. prod_check. Qed.
  Definition prod1_out : aval :=
    Eval vm_compute in match acheck prod1_ir (prod_in_a 8) with Some R => R | None => AUnit end.
  Lemma prod1_check : acheck prod1_ir (prod_in_a 8) = Some prod1_out.
  Proof. prod_check. Qed.
  Lemma prod1_next rho : weaken_ok rho (fun i => nth i (gd_a 8 rho) 0) prod1_out (els [GB] 0).
  Proof. prod_next prod1_out gd_a. Qed.

  (** *** Step 8: an addition with 7 windows ([n15906]) *)
  Definition prod8_ir : blk := Eval cbv delta [ir_n15906 prod_a] beta iota in prod_a ir_n15906.
  Definition prod8_t : term := Eval cbv delta [n15906 body_of tprod_a] beta iota in tprod_a (body_of n15906).
  Lemma prod8_comp : compile prod8_ir = prod8_t.
  Proof. prod_check. Qed.
  Definition prod8_out : aval :=
    Eval vm_compute in match acheck prod8_ir (prod_in_a 7) with Some R => R | None => AUnit end.
  Lemma prod8_check : acheck prod8_ir (prod_in_a 7) = Some prod8_out.
  Proof. prod_check. Qed.
  Lemma prod8_next rho : weaken_ok rho (fun i => nth i (gd_a 7 rho) 0) prod8_out (els [GB] 0).
  Proof. prod_next prod8_out gd_a. Qed.

  (** *** Step 18: an addition with 7 windows ([n19996]) *)
  Definition prod18_ir : blk := Eval cbv delta [ir_n19996 prod_a] beta iota in prod_a ir_n19996.
  Definition prod18_t : term := Eval cbv delta [n19996 body_of tprod_a] beta iota in tprod_a (body_of n19996).
  Lemma prod18_comp : compile prod18_ir = prod18_t.
  Proof. prod_check. Qed.
  Definition prod18_out : aval :=
    Eval vm_compute in match acheck prod18_ir (prod_in_a 7) with Some R => R | None => AUnit end.
  Lemma prod18_check : acheck prod18_ir (prod_in_a 7) = Some prod18_out.
  Proof. prod_check. Qed.
  Lemma prod18_next rho : weaken_ok rho (fun i => nth i (gd_a 7 rho) 0) prod18_out (els [GB] 0).
  Proof. prod_next prod18_out gd_a. Qed.

  (** *** Steps 63, 65, 67: committing doublings with 3 windows ([n21780], [n23478], [n25176]) *)
  Definition prod63_ir : blk := Eval cbv delta [ir_n21780 prod_d] beta iota in prod_d ir_n21780.
  Definition prod63_t : term := Eval cbv delta [n21780 body_of tprod_d] beta iota in tprod_d (body_of n21780).
  Lemma prod63_comp : compile prod63_ir = prod63_t.
  Proof. prod_check. Qed.
  Definition prod63_out : aval :=
    Eval vm_compute in match acheck prod63_ir (prod_in_d 3) with Some R => R | None => AUnit end.
  Lemma prod63_check : acheck prod63_ir (prod_in_d 3) = Some prod63_out.
  Proof. prod_check. Qed.
  Lemma prod63_next rho : weaken_ok rho (fun i => nth i (gd_d 3 rho) 0) prod63_out (els [GB] 0).
  Proof. prod_next prod63_out gd_d. Qed.

  Definition prod65_ir : blk := Eval cbv delta [ir_n23478 prod_d] beta iota in prod_d ir_n23478.
  Definition prod65_t : term := Eval cbv delta [n23478 body_of tprod_d] beta iota in tprod_d (body_of n23478).
  Lemma prod65_comp : compile prod65_ir = prod65_t.
  Proof. prod_check. Qed.
  Definition prod65_out : aval :=
    Eval vm_compute in match acheck prod65_ir (prod_in_d 3) with Some R => R | None => AUnit end.
  Lemma prod65_check : acheck prod65_ir (prod_in_d 3) = Some prod65_out.
  Proof. prod_check. Qed.
  Lemma prod65_next rho : weaken_ok rho (fun i => nth i (gd_d 3 rho) 0) prod65_out (els [GB] 0).
  Proof. prod_next prod65_out gd_d. Qed.

  Definition prod67_ir : blk := Eval cbv delta [ir_n25176 prod_d] beta iota in prod_d ir_n25176.
  Definition prod67_t : term := Eval cbv delta [n25176 body_of tprod_d] beta iota in tprod_d (body_of n25176).
  Lemma prod67_comp : compile prod67_ir = prod67_t.
  Proof. prod_check. Qed.
  Definition prod67_out : aval :=
    Eval vm_compute in match acheck prod67_ir (prod_in_d 3) with Some R => R | None => AUnit end.
  Lemma prod67_check : acheck prod67_ir (prod_in_d 3) = Some prod67_out.
  Proof. prod_check. Qed.
  Lemma prod67_next rho : weaken_ok rho (fun i => nth i (gd_d 3 rho) 0) prod67_out (els [GB] 0).
  Proof. prod_next prod67_out gd_d. Qed.
End Prods.

(** ** The specs: if PROD succeeds, g_D is within [GB] and is the product *)

Theorem prod1_spec w rho v r :
  matches rho v (prod_in_a 8) -> eval w prod1_t v = Some r -> matches (fun i => nth i (gd_a 8 rho) 0) r (els [GB] 0).
Proof.
  intros Hm He. eapply (matches_weaken rho _ prod1_out); [| apply prod1_next].
  exact (cert_sound rho w _ _ _ _ v r prod1_comp prod1_check Hm He).
Qed.

Theorem prod8_spec w rho v r :
  matches rho v (prod_in_a 7) -> eval w prod8_t v = Some r -> matches (fun i => nth i (gd_a 7 rho) 0) r (els [GB] 0).
Proof.
  intros Hm He. eapply (matches_weaken rho _ prod8_out); [| apply prod8_next].
  exact (cert_sound rho w _ _ _ _ v r prod8_comp prod8_check Hm He).
Qed.

Theorem prod18_spec w rho v r :
  matches rho v (prod_in_a 7) -> eval w prod18_t v = Some r -> matches (fun i => nth i (gd_a 7 rho) 0) r (els [GB] 0).
Proof.
  intros Hm He. eapply (matches_weaken rho _ prod18_out); [| apply prod18_next].
  exact (cert_sound rho w _ _ _ _ v r prod18_comp prod18_check Hm He).
Qed.

Theorem prod63_spec w rho v r :
  matches rho v (prod_in_d 3) -> eval w prod63_t v = Some r -> matches (fun i => nth i (gd_d 3 rho) 0) r (els [GB] 0).
Proof.
  intros Hm He. eapply (matches_weaken rho _ prod63_out); [| apply prod63_next].
  exact (cert_sound rho w _ _ _ _ v r prod63_comp prod63_check Hm He).
Qed.

Theorem prod65_spec w rho v r :
  matches rho v (prod_in_d 3) -> eval w prod65_t v = Some r -> matches (fun i => nth i (gd_d 3 rho) 0) r (els [GB] 0).
Proof.
  intros Hm He. eapply (matches_weaken rho _ prod65_out); [| apply prod65_next].
  exact (cert_sound rho w _ _ _ _ v r prod65_comp prod65_check Hm He).
Qed.

Theorem prod67_spec w rho v r :
  matches rho v (prod_in_d 3) -> eval w prod67_t v = Some r -> matches (fun i => nth i (gd_d 3 rho) 0) r (els [GB] 0).
Proof.
  intros Hm He. eapply (matches_weaken rho _ prod67_out); [| apply prod67_next].
  exact (cert_sound rho w _ _ _ _ v r prod67_comp prod67_check Hm He).
Qed.

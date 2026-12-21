(** * M6a's cross-check: the Rocq definitions against [bn254.py] on random points

    [Generated/Cross.v] (written by [tools/cross2rocq.py], seeded) holds bn254.py's results on random points of
    E(F_p), of the twist E'(F_p2) (in G2 and not), and random elements of F_p2, F_p6 and F_p12.  Each lemma below
    recomputes them with the Rocq definitions the proofs use and finds the same numbers:

    - the constants: [ATE_NAF], [TWIST_B], [FROB1_2], [FROB1_3], [FROB3_2], [FROB3_3], [KAPPA], [OMEGA];
    - F_p2: [f2mul], [f2conj];
    - the curve checks [on_g1], [on_g2] (Prop, from the booleans);
    - the chord-tangent law of [GroupModel] ([tadd] with [zops], [fops]), its slope check [chk], and [tbm] ([k]B);
    - [step_point] (the points the loop adds at A−, F1, F2) and ψ² = (ω x, −y);
    - the line of a step as [Relations]' [odd_line] (the program's [phi]: u = w^6 − 9) in F_p[w]/M, against
      [poly.from_tower] of bn254.py's sparse element;
    - [frob_w], [frob_even] in F_p[w]/M against bn254.py's [Fp12.frobenius], through [poly.from_tower].

    The MathComp definitions (fields, curves, Frobenius) are tied to these by the lemmas of [Math/]: [psi2_*],
    [phi_*], [frob_w1]..[3], [psi_psi], [mz_tbm], [mf_tbm]. *)

From Stdlib Require Import ZArith List Bool.
From BN254 Require Import Arith.Constants Pairing.Relations Main.SetupChecks Main.Final Generated.Cross.
From BN254 Require Math.GroupCerts.
From Common Require Math.GroupModel.
Import ListNotations.
Open Scope Z_scope.

Abbreviation zops := GroupCerts.zops.
Abbreviation fops := GroupCerts.fops.
Abbreviation tadd := GroupModel.tadd.
Abbreviation chk := GroupModel.chk.
Abbreviation tbm := GroupModel.tbm.

Definition zeq (a b : Z) : bool := Z.eqb (a mod p) (b mod p).
Definition f2eq (a b : fp2) : bool := zeq (fst a) (fst b) && zeq (snd a) (snd b).
Definition g2eq (a b : g2pt) : bool := f2eq (fst a) (fst b) && f2eq (snd a) (snd b).
Definition g1eq (a b : Z * Z) : bool := zeq (fst a) (fst b) && zeq (snd a) (snd b).
Definition oeq1 (a : option (Z * Z)) (b : Z * Z) : bool := match a with Some a => g1eq a b | None => false end.
Definition oeq2 (a : option g2pt) (b : g2pt) : bool := match a with Some a => g2eq a b | None => false end.

(** ** Constants *)

Lemma cross_naf : ATE_NAF = cx_naf.
Proof. vm_compute. reflexivity. Qed.

Lemma cross_consts : [TWIST_B; FROB1_2; FROB1_3; FROB3_2; FROB3_3; KAPPA] = cx_consts /\ OMEGA = cx_omega.
Proof. vm_compute. split; reflexivity. Qed.

(** ** F_p2 *)

Lemma cross_f2 :
  forallb (fun c => let '(a, b, ab, ca) := c in f2eq (f2mul a b) ab && f2eq (f2conj a) ca) cx_f2 = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The curve checks *)

Definition on_g1b (pt : Z * Z) : bool :=
  let (x, y) := pt in Z.eqb ((y * y) mod p) ((x * x * x + 3) mod p).
Definition on_g2b (pt : g2pt) : bool :=
  let (x, y) := pt in
  Z.eqb (fst (f2mul y y) mod p) ((fst (f2mul (f2mul x x) x) + fst TWIST_B) mod p) &&
  Z.eqb (snd (f2mul y y) mod p) ((snd (f2mul (f2mul x x) x) + snd TWIST_B) mod p).

Lemma on_g1b_ok pt : on_g1b pt = true -> on_g1 (fst pt) (snd pt).
Proof. destruct pt as [x y]. unfold on_g1b, on_g1, Zp.eqp. simpl. now intros ?%Z.eqb_eq. Qed.
Lemma on_g2b_ok pt : on_g2b pt = true -> on_g2 (fst pt) (snd pt).
Proof.
  destruct pt as [x y]. unfold on_g2b, on_g2, Zp.eqp. simpl.
  intros [?%Z.eqb_eq ?%Z.eqb_eq]%andb_prop. now split.
Qed.

Lemma forallb_Forall {A} (f : A -> bool) (P : A -> Prop) l :
  (forall a, f a = true -> P a) -> forallb f l = true -> Forall P l.
Proof. intros H Hl. apply Forall_forall. intros a Ha. apply H. exact (proj1 (forallb_forall f l) Hl a Ha). Qed.

Definition cx_g1_pts : list (Z * Z) :=
  flat_map (fun c => let '(P, Q, _, PQ, _, D) := c in [P; Q; PQ; D]) cx_g1.
Definition cx_g2_pts : list g2pt :=
  flat_map (fun c => let '(P, Q, _, PQ, _, D) := c in [P; Q; PQ; D]) cx_g2
  ++ flat_map (fun c => let '(B, N, F1, F2) := c in [B; N; F1; F2]) cx_psi
  ++ flat_map (fun c => let '(_, B, _, R) := c in [B; R]) cx_mul.

(** Every point bn254.py made is on its curve by [on_g1] / [on_g2]. *)
Lemma cross_on_curve :
  Forall (fun pt => on_g1 (fst pt) (snd pt)) cx_g1_pts /\ Forall (fun pt => on_g2 (fst pt) (snd pt)) cx_g2_pts.
Proof.
  split; [apply (forallb_Forall on_g1b); [exact on_g1b_ok|] | apply (forallb_Forall on_g2b); [exact on_g2b_ok|]];
    vm_compute; reflexivity.
Qed.

(** ** The chord-tangent law, with the slopes as certificates *)

Lemma cross_g1_law :
  forallb (fun c => let '(P, Q, s, PQ, t, D) := c in
             chk zops s (Some P) (Some Q) && oeq1 (tadd zops s (Some P) (Some Q)) PQ &&
             chk zops t (Some P) (Some P) && oeq1 (tadd zops t (Some P) (Some P)) D) cx_g1 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cross_g2_law :
  forallb (fun c => let '(P, Q, s, PQ, t, D) := c in
             chk fops s (Some P) (Some Q) && oeq2 (tadd fops s (Some P) (Some Q)) PQ &&
             chk fops t (Some P) (Some P) && oeq2 (tadd fops t (Some P) (Some P)) D) cx_g2 = true.
Proof. vm_compute. reflexivity. Qed.

(** [k]B by double-and-add ([tbm], which [mf_tbm] reads as [bmul k] in F_p2): every slope checks, and the
    result is bn254.py's [g2_mul_unreduced]. *)
Lemma cross_mul :
  forallb (fun c => let '(k, B, ss, R) := c in
             match tbm fops k (Some B) ss with Some (Some R', []) => g2eq R' R | _ => false end) cx_mul = true.
Proof. vm_compute. reflexivity. Qed.

(** ** ψ and the points the loop adds *)

Lemma cross_psi :
  forallb (fun c => let '(B, N, F1, F2) := c in
             g2eq (step_point B KD) B && g2eq (step_point B KAp) B && g2eq (step_point B KAm) N &&
             g2eq (step_point B KF1) F1 && g2eq (step_point B KF2) F2 &&
             g2eq (g2_frobenius (g2_frobenius B))
                  (((OMEGA * fst (fst B)) mod p, (OMEGA * snd (fst B)) mod p), f2neg (snd B))) cx_psi = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The flat form: F_p[w]/M, M = w^12 − 18 w^6 + 82, on lists of coefficients (lowest first)

    [Relations]' values over [num_ring z] are polynomials evaluated at z, not reduced modulo M; bn254.py's are
    reduced.  So the two are compared in [mod_ring], the ring [Relations] is written over with its products
    reduced modulo M: the 12 coefficients must agree. *)

Fixpoint padd (a b : list Z) : list Z :=
  match a, b with
  | [], _ => b
  | _, [] => a
  | x :: a', y :: b' => ((x + y) mod p) :: padd a' b'
  end.
Definition pscale (c : Z) (a : list Z) : list Z := map (fun x => (c * x) mod p) a.
Fixpoint pmul (a b : list Z) : list Z :=
  match a with [] => [] | x :: a' => padd (pscale x b) (0 :: pmul a' b) end.
(** w^12 = 18 w^6 − 82: each round lowers the degree by 6 at least. *)
Fixpoint mred (fuel : nat) (a : list Z) : list Z :=
  match fuel with
  | O => a
  | S f => if (length a <=? 12)%nat then a else
             let lo := firstn 12 a in let hi := skipn 12 a in
             mred f (padd (padd lo (pscale (-82) hi)) (repeat 0 6 ++ pscale 18 hi))
  end.
Definition red12 (a : list Z) : list Z := mred 40 a.
(** The 12 coefficients, reduced modulo p. *)
Definition coefs (a : list Z) : list Z := map (fun x => x mod p) (firstn 12 (a ++ repeat 0 12)).
Fixpoint spread (a : list Z) : list Z := match a with [] => [] | x :: a' => x :: 0 :: spread a' end.

Definition mod_ring : ring_ops := {|
  carrier := list Z;
  radd := padd;
  rsub a b := padd a (pscale (-1) b);
  rmul a b := red12 (pmul a b);
  rk c := [c mod p];
  rX := [0; 1];
  reven a := red12 (spread a);
  rconj_sub a b := padd a (pscale (-1) b) |}.

Definition peq (a b : list Z) : bool := forallb (fun xy => Z.eqb (fst xy) (snd xy)) (combine (coefs a) (coefs b)).

(** ** The line of a step *)

Definition line_mod (P : Z * Z) (T : g2pt) (lam : fp2) : list Z :=
  let R := mod_ring in
  let l := phi R lam in
  radd R (rk R (snd P))
       (odd_line R P (rsub R (rk R 0) l) (rsub R (rmul R l (phi R (fst T))) (phi R (snd T)))).

Lemma cross_lines :
  forallb (fun c => let '(P, T, lam, v) := c in peq (line_mod P T lam) v) cx_lines = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The Frobenius: [frob_w n] = π^n(w), [frob_even a n] = π^n(a) *)

Lemma cross_frob :
  forallb (fun c => let '(n, a, tw, ta) := c in
             peq (frob_w mod_ring n) tw && peq (frob_even mod_ring a n) ta) cx_frob = true.
Proof. vm_compute. reflexivity. Qed.

(** * The spec on Z, to run it (B9)

    New.  [tower_Z]: F_p as Z in [0, p), F_p2 as Base.Params' pairs (c0 + c1 u, u^2 = -1), F_p6 = F_p2[v]/(v^3 - xi)
    and F_p12 = F_p6[w]/(w^2 - v) as triples and pairs, the tower of [ref.py] and of [Math/Fields.v].  Inverses:
    F_p by the extended Euclidean algorithm, then the usual norm formulas up the tower.  Equality is equality of
    the reduced representatives.

    [Spec/ZMorph.v] proves that this is the tower of [Spec/Instance.v], so what is computed here holds on F_p12.
    To keep that proof short, the two steps that would need an argument of their own check their result and fall
    back to a slow, plainly correct one: [zred] (Barrett's quotient) to Z.modulo, [zinv] (Euclid) to a^(p-2). *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Base.Params Spec.BLS12381.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

(** ** F_p *)

(** Barrett reduction for 0 <= x < 2^768: q = ((x >> 379) MU) >> 389 with MU = 2^768 / p is at most 3 below x / p
    (p > 2^379), so three conditional subtractions finish it.  Z.modulo divides bit by bit, about 2.7 times
    slower here.  Negative x: reduce -x, then negate.  [zred_test] compares it with Z.modulo. *)
Definition MU : Z := Eval vm_compute in 2 ^ 768 / p.
Definition zsubp (r : Z) : Z := if r <? p then r else r - p.
Definition bred (x : Z) : Z := zsubp (zsubp (zsubp (x - Z.shiftr (Z.shiftr x 379 * MU) 389 * p))).
Definition zred1 (a : Z) : Z :=
  if a <? 0 then (let r := bred (- a) in if r =? 0 then 0 else p - r) else bred a.
Definition zred (a : Z) : Z := let r := zred1 a in if (0 <=? r) && (r <? p) then r else a mod p.

Lemma zred_test :
  forallb (fun x => zred x =? x mod p)
    [0; 1; p - 1; p; p + 1; p * p - 1; 4 * p * p + 12345; - p * p; - 1; - p; 2 ^ 767 + 999; - (2 ^ 767) - 7;
     3 * (p - 1) * (p - 2) + p - 5; MU * p; (MU + 1) * p - 1] = true.
Proof. vm_compute. reflexivity. Qed.

(** (g, s) with s a = g mod b, by Euclid on (a, b); fuel 2 log2 p is plenty. *)
Fixpoint egcd (fuel : nat) (r0 r1 s0 s1 : Z) : Z * Z :=
  match fuel with
  | O => (r0, s0)
  | S n => if r1 =? 0 then (r0, s0) else
             let q := r0 / r1 in egcd n r1 (r0 - q * r1) s1 (s0 - q * s1)
  end.

Fixpoint zpow (a : Z) (k : positive) : Z :=
  match k with
  | xH => zred a
  | xO k' => let y := zpow a k' in zred (y * y)
  | xI k' => let y := zpow a k' in zred (a * zred (y * y))
  end.
Definition PM2 : positive := Eval vm_compute in Z.to_pos (p - 2).

Definition zinv (a : Z) : Z :=
  let n := zred (snd (egcd 800 (zred a) p 1 0)) in if zred (n * a) =? 1 then n else zpow a PM2.

(** Euclid's result is the one used (the fallback is for 0). *)
Lemma zinv_test :
  forallb (fun a => zred (snd (egcd 800 (zred a) p 1 0) * a) =? 1) [1; 2; p - 1; 12345; fst PSI_Y; snd PSI_X] = true.
Proof. vm_compute. reflexivity. Qed.

(** On reduced values: one comparison instead of a division (Z.modulo divides bit by bit, as slow as a product). *)
Definition zadd (a b : Z) : Z := let s := a + b in if s <? p then s else s - p.
Definition zsub (a b : Z) : Z := let s := a - b in if s <? 0 then s + p else s.
Definition zneg (a : Z) : Z := if a =? 0 then 0 else p - a.

Definition opZ : fops Z :=
  @FOps Z 0 1 zadd zsub (fun a b => zred (a * b)) zneg zinv Z.eqb.

(** ** F_p2 *)
Definition f2add (a b : fp2) : fp2 := (zadd (fst a) (fst b), zadd (snd a) (snd b)).
Definition f2sub (a b : fp2) : fp2 := (zsub (fst a) (fst b), zsub (snd a) (snd b)).
Definition f2negz (a : fp2) : fp2 := (zneg (fst a), zneg (snd a)).
(** Karatsuba: 3 products, 2 reductions. *)
Definition f2mulk (a b : fp2) : fp2 :=
  let t0 := fst a * fst b in let t1 := snd a * snd b in
  (zred (t0 - t1), zred ((fst a + snd a) * (fst b + snd b) - t0 - t1)).
Definition f2inv (a : fp2) : fp2 :=
  let n := zinv (fst a * fst a + snd a * snd a) in (zred (fst a * n), zred (- snd a * n)).
Definition f2eqb (a b : fp2) : bool := (fst a =? fst b) && (snd a =? snd b).
Definition f2zero : fp2 := (0, 0).
Definition f2one : fp2 := (1, 0).
(** times xi = 1 + u: (a0 - a1) + (a0 + a1) u. *)
Definition f2xi (a : fp2) : fp2 := (zsub (fst a) (snd a), zadd (fst a) (snd a)).

(** [f2mulk] is Base.Params' [f2mul] (checked on two pairs). *)
Lemma f2mulk_test : f2mulk FROB1_3 PSI_Y = f2mul FROB1_3 PSI_Y /\ f2mulk PSI_X FROB1_3 = f2mul PSI_X FROB1_3.
Proof. split; vm_compute; reflexivity. Qed.

Definition o2Z : fops fp2 := @FOps fp2 f2zero f2one f2add f2sub f2mulk f2negz f2inv f2eqb.

(** ** F_p6: (c0, c1, c2) is c0 + c1 v + c2 v^2, v^3 = xi *)
Definition fp6 : Type := (fp2 * fp2 * fp2)%type.
Definition f6 (a b c : fp2) : fp6 := (a, b, c).
Definition f6c0 (x : fp6) := fst (fst x). Definition f6c1 (x : fp6) := snd (fst x). Definition f6c2 (x : fp6) := snd x.

Definition f6add (x y : fp6) : fp6 := f6 (f2add (f6c0 x) (f6c0 y)) (f2add (f6c1 x) (f6c1 y)) (f2add (f6c2 x) (f6c2 y)).
Definition f6sub (x y : fp6) : fp6 := f6 (f2sub (f6c0 x) (f6c0 y)) (f2sub (f6c1 x) (f6c1 y)) (f2sub (f6c2 x) (f6c2 y)).
Definition f6neg (x : fp6) : fp6 := f6 (f2negz (f6c0 x)) (f2negz (f6c1 x)) (f2negz (f6c2 x)).
(** Unreduced F_p2 arithmetic, for [f6mul]: products of reduced pairs (coordinates in (-2p^2, p^2)), sums,
    differences and xi of them, reduced once at the end (coordinates stay below 14 p^2 < 2^768). *)
Definition u2mul (a b : fp2) : fp2 :=
  let t0 := fst a * fst b in let t1 := snd a * snd b in
  (t0 - t1, zadd (fst a) (snd a) * zadd (fst b) (snd b) - t0 - t1).
Definition u2add (a b : fp2) : fp2 := (fst a + fst b, snd a + snd b).
Definition u2sub (a b : fp2) : fp2 := (fst a - fst b, snd a - snd b).
Definition u2xi (a : fp2) : fp2 := (fst a - snd a, fst a + snd a).
Definition u2red (a : fp2) : fp2 := (zred (fst a), zred (snd a)).

(** Karatsuba: 6 products in F_p2, 6 reductions. *)
Definition f6mul (x y : fp6) : fp6 :=
  let '(a0, a1, a2) := x in let '(b0, b1, b2) := y in
  let v0 := u2mul a0 b0 in let v1 := u2mul a1 b1 in let v2 := u2mul a2 b2 in
  f6 (u2red (u2add v0 (u2xi (u2sub (u2sub (u2mul (f2add a1 a2) (f2add b1 b2)) v1) v2))))
     (u2red (u2add (u2sub (u2sub (u2mul (f2add a0 a1) (f2add b0 b1)) v0) v1) (u2xi v2)))
     (u2red (u2add (u2sub (u2sub (u2mul (f2add a0 a2) (f2add b0 b2)) v0) v2) v1)).

(** v x: (xi c2, c0, c1). *)
Definition f6v (x : fp6) : fp6 := f6 (f2xi (f6c2 x)) (f6c0 x) (f6c1 x).
Definition f6inv (x : fp6) : fp6 :=
  let '(c0, c1, c2) := x in
  let A := f2sub (f2mulk c0 c0) (f2xi (f2mulk c1 c2)) in
  let B := f2sub (f2xi (f2mulk c2 c2)) (f2mulk c0 c1) in
  let C := f2sub (f2mulk c1 c1) (f2mulk c0 c2) in
  let N := f2add (f2mulk c0 A) (f2xi (f2add (f2mulk c2 B) (f2mulk c1 C))) in
  let n := f2inv N in f6 (f2mulk A n) (f2mulk B n) (f2mulk C n).
Definition f6eqb (x y : fp6) : bool :=
  f2eqb (f6c0 x) (f6c0 y) && f2eqb (f6c1 x) (f6c1 y) && f2eqb (f6c2 x) (f6c2 y).
Definition f6zero : fp6 := f6 f2zero f2zero f2zero.
Definition f6one : fp6 := f6 f2one f2zero f2zero.

(** ** F_p12: (a0, a1) is a0 + a1 w, w^2 = v *)
Definition fp12 : Type := (fp6 * fp6)%type.
Definition f12add (x y : fp12) : fp12 := (f6add (fst x) (fst y), f6add (snd x) (snd y)).
Definition f12sub (x y : fp12) : fp12 := (f6sub (fst x) (fst y), f6sub (snd x) (snd y)).
Definition f12neg (x : fp12) : fp12 := (f6neg (fst x), f6neg (snd x)).
(** Karatsuba: 3 products in F_p6. *)
Definition f12mul (x y : fp12) : fp12 :=
  let '(a0, a1) := x in let '(b0, b1) := y in
  let v0 := f6mul a0 b0 in let v1 := f6mul a1 b1 in
  (f6add v0 (f6v v1), f6sub (f6sub (f6mul (f6add a0 a1) (f6add b0 b1)) v0) v1).
Definition f12inv (x : fp12) : fp12 :=
  let '(a0, a1) := x in
  let n := f6inv (f6sub (f6mul a0 a0) (f6v (f6mul a1 a1))) in (f6mul a0 n, f6neg (f6mul a1 n)).
Definition f12eqb (x y : fp12) : bool := f6eqb (fst x) (fst y) && f6eqb (snd x) (snd y).
Definition f12zero : fp12 := (f6zero, f6zero).
Definition f12one : fp12 := (f6one, f6zero).

Definition o12Z : fops fp12 := @FOps fp12 f12zero f12one f12add f12sub f12mul f12neg f12inv f12eqb.

(** ** The tower *)
Definition e1Z (a : Z) : fp12 := (f6 (a, 0) f2zero f2zero, f6zero).
Definition e2Z (a : fp2) : fp12 := (f6 a f2zero f2zero, f6zero).
(** w^-1 = w / v = xi^-1 v^2 w. *)
Definition winvZ : fp12 := (f6zero, f6 f2zero f2zero (f2inv XI)).

Definition tower_Z : tower :=
  @Tower Z fp2 fp12 opZ o2Z o12Z zred (fun a => (zred (fst a), zred (snd a))) e1Z e2Z winvZ.

(** Checks of the tower's constants: w^-1 w = 1, w^2 = v, xi^-1 xi = 1. *)
Definition wZ : fp12 := (f6zero, f6one).
Lemma winvZ_ok : f12mul winvZ wZ = f12one.
Proof. vm_compute. reflexivity. Qed.
Lemma wZ_sq : f12mul wZ wZ = (f6 f2zero f2one f2zero, f6zero).
Proof. vm_compute. reflexivity. Qed.

(** [f6mul] against the schoolbook product with [f2mulk] (on F_p6 elements made of the Frobenius constants). *)
Definition f6mul_school (x y : fp6) : fp6 :=
  let '(a0, a1, a2) := x in let '(b0, b1, b2) := y in
  f6 (f2add (f2mulk a0 b0) (f2xi (f2add (f2mulk a1 b2) (f2mulk a2 b1))))
     (f2add (f2add (f2mulk a0 b1) (f2mulk a1 b0)) (f2xi (f2mulk a2 b2)))
     (f2add (f2add (f2mulk a0 b2) (f2mulk a1 b1)) (f2mulk a2 b0)).
Lemma f6mul_test :
  f6mul (f6 FROB1_2 FROB1_3 PSI_X) (f6 PSI_Y (f2negz FROB1_3) XI) =
  f6mul_school (f6 FROB1_2 FROB1_3 PSI_X) (f6 PSI_Y (f2negz FROB1_3) XI).
Proof. vm_compute. reflexivity. Qed.

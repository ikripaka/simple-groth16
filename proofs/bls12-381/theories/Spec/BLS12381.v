(** * The BLS12-381 pairing, as a specification (B9)

    New (BN254's M7a is open).  The optimal ate pairing as the textbook states it, with nothing from the
    program: no slopes as hints, no flat form, no residue witness, no scaled lines.

    - E: y^2 = x^3 + 4 over F_p; E': y^2 = x^3 + 4 xi over F_p2, an M-type twist; the untwist
      (x, y) |-> (x / w^2, y / w^3) maps E' into E(F_p12) (B4).
    - The Miller function f_{|x|,Q}(P), by double-and-add over the bits of |x| (Base.Params' [STEPS]: a doubling
      per bit after the top one, an addition of Q per set bit), with the chord-tangent line l_{T,R}(P) through T
      and R (the tangent if T = R, the vertical line if T = -R).
    - x < 0, so f_{x,Q} = 1 / (f_{|x|,Q} v_{[|x|]Q}), with v the vertical line at [|x|]Q.  Its value at P,
      xP - x_T / w^2, is in F_p6, and h = (p^12 - 1) / r is a multiple of p^6 - 1, so it is dropped:
      e(P, Q) = f_{|x|,Q'}(P)^(-h), with Q' the untwisted Q.

    Everything is written once, over a record of field operations ([fops]: 0, 1, +, -, *, opposite, inverse,
    equality test), so that the same text is the MathComp formulas on F_p12 ([Spec/Instance.v], for the
    theorems) and a program on Z ([Spec/ZInst.v], to run on the fixture).  The group law [gadd] has the shape
    of [Common.Math.GroupLaw.add], the line [gline_at] that of [Common.Math.Affine.line_at], and [gbmul] that of
    [Common.Math.PointGroup.bmul]. *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Base.Params.
From BLS12381 Require Math.BLS12381.
Import ListNotations.

(** ** Field operations *)
Record fops (K : Type) := FOps {
  f0 : K; f1 : K;
  fadd : K -> K -> K; fsub : K -> K -> K; fmul : K -> K -> K;
  fopp : K -> K; finv : K -> K;
  feqb : K -> K -> bool }.
Arguments f0 {K}. Arguments f1 {K}. Arguments fadd {K}. Arguments fsub {K}. Arguments fmul {K}.
Arguments fopp {K}. Arguments finv {K}. Arguments feqb {K}.

(** ** Points, the group law and the lines, over any field *)

(** None is the point at infinity O. *)
Definition gpt (K : Type) : Type := option (K * K).

Section Curve.
Context {K : Type} (o : fops K).

Local Notation "a + b" := (fadd o a b).
Local Notation "a - b" := (fsub o a b).
Local Notation "a * b" := (fmul o a b).
Local Notation "a / b" := (fmul o a (finv o b)).

Definition two : K := f1 o + f1 o.
Definition three : K := two + f1 o.
Definition sq (a : K) : K := a * a.
Definition cube (a : K) : K := sq a * a.

(** The chord's and the tangent's slopes, and the third point ([Affine.aff_add], [Affine.aff_dbl]). *)
Definition gadd_l (P Q : K * K) : K := (snd Q - snd P) / (fst Q - fst P).
Definition gadd_x (P Q : K * K) : K := sq (gadd_l P Q) - fst P - fst Q.
Definition gaff_add (P Q : K * K) : K * K := (gadd_x P Q, gadd_l P Q * (fst P - gadd_x P Q) - snd P).

Definition gdbl_l (P : K * K) : K := three * sq (fst P) / (two * snd P).
Definition gdbl_x (P : K * K) : K := sq (gdbl_l P) - two * fst P.
Definition gaff_dbl (P : K * K) : K * K := (gdbl_x P, gdbl_l P * (fst P - gdbl_x P) - snd P).

Definition gneg (P : gpt K) : gpt K := match P with Some q => Some (fst q, fopp o (snd q)) | None => None end.

Definition gadd (P Q : gpt K) : gpt K :=
  match P, Q with
  | None, _ => Q
  | Some _, None => P
  | Some p, Some q =>
      if feqb o (fst p) (fst q) then (if feqb o (snd p) (fopp o (snd q)) then None else Some (gaff_dbl p))
      else Some (gaff_add p q)
  end.

Fixpoint gbmul (k : positive) (P : gpt K) : gpt K :=
  match k with
  | xH => P
  | xO k' => let Q := gbmul k' P in gadd Q Q
  | xI k' => let Q := gbmul k' P in gadd (gadd Q Q) P
  end.

(** [k] P for k >= 0. *)
Definition gzmul (k : Z) (P : gpt K) : gpt K := match k with Zpos k' => gbmul k' P | _ => None end.

(** y^2 = x^3 + b. *)
Definition gon (b : K) (P : gpt K) : bool :=
  match P with Some q => feqb o (sq (snd q)) (cube (fst q) + b) | None => true end.

(** The line through T with slope l, at P. *)
Definition gline_at (T : K * K) (l : K) (P : K * K) : K := snd P - snd T - l * (fst P - fst T).

(** l_{T,R}(P): the line through T and R, as [gadd] picks its case: vertical if T = -R, the tangent if T = R,
    the chord otherwise.  With O as T or R it is 1 (the loop never meets that case on E'). *)
Definition gline (T R : gpt K) (P : K * K) : K :=
  match T, R with
  | Some t, Some s =>
      if feqb o (fst t) (fst s) then
        (if feqb o (snd t) (fopp o (snd s)) then fst P - fst t else gline_at t (gdbl_l t) P)
      else gline_at t (gadd_l t s) P
  | _, _ => f1 o
  end.

(** a^k by squaring, from the top bit. *)
Fixpoint gpow (a : K) (k : positive) : K :=
  match k with
  | xH => a
  | xO k' => sq (gpow a k')
  | xI k' => sq (gpow a k') * a
  end.
End Curve.

(** ** The Miller loop and the pairing *)
Section Pairing.
Context {K : Type} (o : fops K).

(** One step of the loop on (f, T): a doubling f^2 l_{T,T}(P), T + T; an addition f l_{T,Q}(P), T + Q. *)
Definition mstep (P Q : K * K) (st : K * gpt K) (k : kind) : K * gpt K :=
  let (f, T) := st in
  match k with
  | KD => (fmul o (sq o f) (gline o T T P), gadd o T T)
  | KA => (fmul o f (gline o T (Some Q) P), gadd o T (Some Q))
  end.

Definition mloop (P Q : K * K) : K * gpt K := fold_left (mstep P Q) STEPS (f1 o, Some Q).

(** f_{|x|,Q}(P), and 1 if P or Q is O. *)
Definition miller (P Q : gpt K) : K :=
  match P, Q with Some p, Some q => fst (mloop p q) | _, _ => f1 o end.

Definition H_POS : positive := Z.to_pos Math.BLS12381.H.

(** The final exponentiation of x < 0: f |-> (1 / f)^h. *)
Definition final (f : K) : K := gpow o (finv o f) H_POS.

Definition pairing (P Q : gpt K) : K := final (miller P Q).

(** prod_i e(P_i, Q_i) = 1, with one final exponentiation. *)
Definition miller_prod (ps : list (gpt K * gpt K)) : K :=
  fold_left (fun f pq => fmul o f (miller (fst pq) (snd pq))) ps (f1 o).

Definition prod_one (ps : list (gpt K * gpt K)) : bool := feqb o (final (miller_prod ps)) (f1 o).
End Pairing.

(** ** BLS12-381: F_p, F_p2, F_p12 and the maps between them *)

(** Three fields, the maps Z -> F_p and Z^2 -> F_p2 (the integers' and the pairs' values), the embeddings of
    F_p and F_p2 into F_p12, and w^-1 in F_p12. *)
Record tower := Tower {
  Kp : Type; K2 : Type; K12 : Type;
  op : fops Kp; o2 : fops K2; o12 : fops K12;
  ofZ : Z -> Kp; of2 : fp2 -> K2;
  e1 : Kp -> K12; e2 : K2 -> K12;
  winv : K12 }.

Section BLS.
Variable t : tower.
Local Notation op := (op t). Local Notation o2 := (o2 t). Local Notation o12 := (o12 t).

(** Integer points, as the key and the proof give them. *)
Definition g1Z : Type := (Z * Z)%type.
Definition g2Z : Type := (fp2 * fp2)%type.

Definition g1_of (P : g1Z) : gpt (Kp t) := Some (ofZ t (fst P), ofZ t (snd P)).
Definition g2_of (Q : g2Z) : gpt (K2 t) := Some (of2 t (fst Q), of2 t (snd Q)).

(** E: y^2 = x^3 + 4; E': y^2 = x^3 + 4 xi; G2: [r] Q = O. *)
Definition on_E (P : gpt (Kp t)) : bool := gon op (ofZ t 4) P.
Definition on_E' (Q : gpt (K2 t)) : bool := gon o2 (of2 t TWIST_B) Q.
Definition in_G2 (Q : gpt (K2 t)) : bool := match gzmul o2 r Q with None => true | Some _ => false end.

(** P in E(F_p) as a point of E(F_p12); Q in E'(F_p2) untwisted: (x / w^2, y / w^3). *)
Definition lift1 (P : gpt (Kp t)) : gpt (K12 t) :=
  match P with Some p => Some (e1 t (fst p), e1 t (snd p)) | None => None end.
Definition untwist (Q : gpt (K2 t)) : gpt (K12 t) :=
  match Q with
  | Some q => Some (fmul o12 (e2 t (fst q)) (sq o12 (winv t)), fmul o12 (e2 t (snd q)) (cube o12 (winv t)))
  | None => None
  end.

(** e(P, Q) for P in E(F_p), Q in E'(F_p2). *)
Definition e (P : gpt (Kp t)) (Q : gpt (K2 t)) : K12 t := pairing o12 (lift1 P) (untwist Q).

Definition e_prod_one (ps : list (gpt (Kp t) * gpt (K2 t))) : bool :=
  prod_one o12 (map (fun pq => (lift1 (fst pq), untwist (snd pq))) ps).
End BLS.

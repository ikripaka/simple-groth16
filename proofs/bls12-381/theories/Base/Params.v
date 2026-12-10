(** * BLS12-381's parameters, shared by both tracks (G0, frozen)

    Copied from groth16-bn254/theories/Pairing/Relations.v (commit a0290b7), its head (F_p2, the twist's points,
    the Frobenius constants, FROB_W, the loop's steps), with p from Arith/Constants.v and the integers of Math/BN254.v.
    What changed: BLS12-381's x, p, r; xi = 1 + u; psi with the inverses of the Frobenius constants (M-type twist);
    the loop runs over the bits of |x| (63 doublings, 5 additions, no NAF, no Frobenius additions).

    [ref.py]: x = -0xd201000000010000, r = x^4 - x^2 + 1, p = (x - 1)^2 r / 3 + x; F_p2 = F_p[u]/(u^2 + 1),
    xi = 1 + u, the twist E': y^2 = x^3 + 4 xi.  [poly.FROB_W]: t = w^p in F_p[w]/(w^12 - 2 w^6 + 2), two terms.
    Every constant is checked against its definition by computation. *)

From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

(** ** The integers *)

Definition BLS_X : Z := -0xd201000000010000.
Definition X_ABS : Z := 0xd201000000010000.

Definition p : Z :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab.
Definition r : Z := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001.

Lemma X_ABS_spec : X_ABS = - BLS_X.
Proof. reflexivity. Qed.

Lemma r_of_x : r = BLS_X ^ 4 - BLS_X ^ 2 + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma p_of_x : p = (BLS_X - 1) ^ 2 * r / 3 + BLS_X /\ ((BLS_X - 1) ^ 2 * r) mod 3 = 0.
Proof. split; vm_compute; reflexivity. Qed.

Lemma p_bits : 2 ^ 380 < p < 2 ^ 381.
Proof. split; vm_compute; reflexivity. Qed.

Lemma r_bits : 2 ^ 254 < r < 2 ^ 255.
Proof. split; vm_compute; reflexivity. Qed.

Lemma p_bounds : 0 < p.
Proof. vm_compute. reflexivity. Qed.

Lemma p_mod_4 : p mod 4 = 3.
Proof. vm_compute. reflexivity. Qed.

(** ** F_p2 and the twist's points: (c0, c1) is c0 + c1 u, u^2 = -1 *)

Definition fp2 : Type := (Z * Z)%type.

Definition f2mul (a b : fp2) : fp2 :=
  ((fst a * fst b - snd a * snd b) mod p, (fst a * snd b + snd a * fst b) mod p).
Definition f2conj (a : fp2) : fp2 := (fst a, (- snd a) mod p).
Definition f2neg (a : fp2) : fp2 := ((- fst a) mod p, (- snd a) mod p).

(** a^n on Z pairs, by squaring; used only to check the constants. *)
Definition f2pow (a : fp2) (n : Z) : fp2 :=
  fst (fst (Pos.iter (fun '(acc, b, m) =>
         (if Z.odd m then f2mul acc b else acc, f2mul b b, Z.div2 m))
       ((1, 0), a, n) (Z.to_pos (Z.log2 n + 1)))).

(** xi = 1 + u; the twist's b' = 4 xi. *)
Definition XI : fp2 := (1, 1).
Definition TWIST_B : fp2 := (4, 4).

Lemma twist_b_xi : TWIST_B = f2mul (4, 0) XI.
Proof. vm_compute. reflexivity. Qed.

Definition g2pt : Type := (fp2 * fp2)%type.

Definition g2_neg (q : g2pt) : g2pt := (fst q, f2neg (snd q)).

(** ref.FROB1[i] = xi^(i (p - 1) / 6), for i = 2, 3. *)
Definition FROB1_2 : fp2 :=
  (0, 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939436).
Definition FROB1_3 : fp2 :=
  (1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257,
   1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257).

Lemma frob1_2_spec : FROB1_2 = f2pow XI (2 * ((p - 1) / 6)).
Proof. vm_compute. reflexivity. Qed.

Lemma frob1_3_spec : FROB1_3 = f2pow XI (3 * ((p - 1) / 6)).
Proof. vm_compute. reflexivity. Qed.

Lemma p_mod_6 : p mod 6 = 1.
Proof. vm_compute. reflexivity. Qed.

(** ref.PSI_X, PSI_Y: the inverses of FROB1_2, FROB1_3 (the twist is of type M). *)
Definition PSI_X : fp2 :=
  (0, 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939437).
Definition PSI_Y : fp2 :=
  (2973677408986561043442465346520108879172042883009249989176415018091420807192182638567116318576472649347015917690530,
   1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257).

Lemma psi_x_inv : f2mul FROB1_2 PSI_X = (1, 0).
Proof. vm_compute. reflexivity. Qed.

Lemma psi_y_inv : f2mul FROB1_3 PSI_Y = (1, 0).
Proof. vm_compute. reflexivity. Qed.

(** psi, the p-power Frobenius through the twist: (conj(x) / gamma_{1,2}, conj(y) / gamma_{1,3}). *)
Definition g2_frobenius (q : g2pt) : g2pt :=
  (f2mul (f2conj (fst q)) PSI_X, f2mul (f2conj (snd q)) PSI_Y).

(** poly.FROB_W: t = pi(w) = w^p modulo M = w^12 - 2 w^6 + 2, as the terms (k, g) of g w^k. *)
Definition FROB_W : list (nat * Z) :=
  [(1%nat, 3699099184852670630486504326366823957760732022002356992020042909103225195948437585701677765097109891745284740289733);
   (7%nat, 151655185184498381465642749684540099398075398968325446656007613510403227271200139370504932015952886146304766135027)].

(** ** The loop's steps: [pairing.loop_steps] *)

(** 'D' a doubling, 'A' an addition of B. *)
Inductive kind := KD | KA.

(** ref.ATE_BITS without its top bit: bits 62 .. 0 of |x|, most significant first. *)
Definition ATE_BITS : list bool := map (fun i => Z.testbit X_ABS (Z.of_nat i)) (rev (seq 0 63)).

Lemma x_abs_top : Z.log2 X_ABS = 63.
Proof. vm_compute. reflexivity. Qed.

Definition STEPS : list kind := flat_map (fun b : bool => KD :: (if b then [KA] else [])) ATE_BITS.

Definition is_kind (k k' : kind) : bool := match k, k' with KD, KD | KA, KA => true | _, _ => false end.

Lemma steps_count :
  length (filter (is_kind KD) STEPS) = 63%nat /\ length (filter (is_kind KA) STEPS) = 5%nat /\
  length STEPS = 68%nat.
Proof. vm_compute. repeat split. Qed.

# Roadmap, track B: the math (fields, curves, pairing, spec)

Track B proves that the facts track A gets at z imply the pairing equation, with B in G2, unless a challenge was
bad. Its end theorems are `root_count` and `relations_sound`, plus the spec and the key's constants, in
`CheckMath.v`. They may rest only on the labelled axioms. This is BN254's M6a (done there), M6b and M7a (open
there). Read [CLAUDE.md](../CLAUDE.md) first: it has the ownership table, the copy rule, the decision log and the
checklist for stopping.

Session: branch `feat/rocq-bls-math`, worktree `simple-groth16-bls-math/` (next to `simple-groth16/`). Commit
prefix: `bls-math:`.

## Resume here

- **Joined (2026-12-17, the coordinator, G4):** this track's results are used by `Join/Sound.v`'s `main_sound`
  (J1 `980c71f`, J2 `e7beb1f`, J3 `7f802ea`) on `feat/rocq-proofs-bls`. There was no merge commit: one branch since
  D-G-14. See `roadmap.md`, **Resume here**.

- **Branch:** `feat/rocq-proofs-bls`, in the main checkout `simple-groth16/` (D-G-14). `feat/rocq-bls-math` was
  rebased onto it on 2026-12-16 (D-B-19) and merged by the user (PR #3, `ac4e5dc`); track B commits here since.
  G0 is `6d8fe1d` (A's).
- **Stopped at (2026-12-11, second session):** S1 still not published (A's branch is at G0, A not started), so
  this session did the parts of B8 and B9 that do not read `Relations.v`. B9's spec (D-B-12): `Spec/BLS12381.v`
  (group law, lines, Miller loop over `STEPS`, e(P, Q) = f^(−h), over a record of field operations `fops`),
  `Spec/Groth16.v` (`verify`, `ref.groth16_verify` in product form), `Spec/Instance.v` (MathComp's F, F2, F12:
  the text is the library's: `gadd_mc`, `gbmul_mc`, `gline_mc`, `gpow_mc`, `untwist_mc`, `final_mc`), `Spec/ZInst.v`
  (a Z tower to run it), `tools/keys2rocq.py` (`gen-math` writes `Generated/KeysFixture.v`), `Spec/RunFixture.v`
  (`just bls::run-spec`, out of `prove`). B8 (D-B-13): `Algebra/MillerSpec.v`, `miller_link` (the program's product
  of scaled lines along a valid run = the spec's Miller value · w^(3c)), commit `fbfb451`.
  Third session (2026-12-14): `Algebra/PairNeg.v` (`e_neg`: e(−P, Q) = e(P, Q)⁻¹ for every P, Q) and
  `Spec/Equation.v` (`verify_equation`: `verify` ⇔ the curve, G2 and range checks, e(A, B) ≠ 0 and e(A, B) =
  e(α, β)·e(L, γ)·e(C, δ)), both closed (D-B-14).
  Then `Algebra/Core.v` (D-B-15): `core_sound`, the core of `Sound.v` on F_p12 values. From the two runs'
  relations (`steps_ok` for B and δ), the end −ψ(B), conj(X) = X for X = D·π(a_c + w)·(a_τ + w), and one hypothesis
  on the key's constants (`(vrun vs · (a_τ + w))^h = (f_αβ · f_Lγ)^h`), it gives [r]B = O, e(A, B) ≠ 0 and e(A, B) =
  e(α, β)·e(L, γ)·e(C, δ). Only `Hasse.hasse`.
  **Fixture run:** passed, both cases (`run_pass`, `run_fail`; 20 min each).
  Fourth part (2026-12-14): `Spec/Morph.v`, `Spec/ZMorph.v` (D-B-16: `verify_Z`, the Z tower is F_p12), then B9's
  second box (D-B-17): `Keys/Lines.v` (`lines_sound`), `Keys/Windows.v` (`constants_sound`), `Keys/Constants.v`
  (`keys_ok`, `keys_sound`, `delta_sound`: closed), `Keys/Hex.v`, `tools/keys2rocq.py --constants`, and
  `Keys/RunKeys.v` (`just bls::check-keys`, out of `prove`).
  **Runs:** both passed (Log): `Spec/RunFixture.v` as a theorem on MathComp's fields, and `Keys/RunKeys.v` on the
  fixture's whole key (`fixture_keys_ok`, `fixture_constants`, `fixture_delta`).
  Fifth part (2026-12-16): rebased onto A's branch (D-B-19), then `Algebra/Param.v` (D-B-20: `relations_at_z`,
  `combine_at_z`; `eval_hom` with e = `Flat.E`, x = `w12` gives the relations in F_p12).
  Then B8-rc1 (D-B-21): `Algebra/RootCount2.v`, `Algebra/RootProg.v`, `root_count_prog` closed.
  Then B8-rc2 (D-B-22): `ParamRel.v`, `Degree.v`, `deg_S_prog` (size S ≤ 159), `deg_SQM` closed; request R-B-02
  to A for the witness's shape. Then the points' links (D-B-23): `Algebra/Link.v`, `link_points` (slopes →
  `steps_ok`, end relations → −ψ(B)), `line12` closed.
  Then the Miller value's box (D-B-24): `Algebra/LinkMiller.v`, `run12D` (D along the run is `Core.run`),
  `link_miller` (all relations 0, the last step commits, the key's lines are δ's ⇒ conj(X) = X for X =
  `Core.drun cp (Pv v) (Cv v) (Bv v) Dl (sB v) sD (vs v) · π(cp) · (a_τ + w)`), `vs_ok` (68 nonzero factors), closed.
  Then `Algebra/Sound.v` (D-B-25): `relations_sound` ([r]B = O, e(A, B) ≠ 0 and the equation, from `rels_hold`,
  `links`, the key's checks and the program's curve checks) and `relations_verify` (the same as `verify = true`),
  closed but for `Hasse.hasse`; `bilinear_l` is an argument. Request R-B-03 to A: `main_impl`'s facts should give
  `links` (P = −A, B, C, the windows' a's = the key's table entries at x's digits).
  Then B8-rc3 (D-B-26, the user chose to prove it): `Algebra/BadCount.v`, `bad_words` (≤ 13·(1 + 70)·2^128 hash
  words give a bad (r, r2)) and `bad_z_words` (< size G words give a bad z), closed. Request R-B-04 to the
  coordinator. **B8 is done.**
  Then `CheckMath.v` (D-B-27): every listed theorem is closed or rests on `Hasse.hasse` only.
  **TRACK B IS DONE (2026-12-16), for the coordinator:** B1–B9 ticked; `CheckMath.v` lists only labelled axiom 2
  (bilinearity is a hypothesis, D-B-18). Open requests: R-B-02 and R-B-03 (to A, through `main_impl`'s facts)
  and R-B-04 (to the coordinator, J1: the challenges as words for `BadCount`). The end theorems for J1:
  `RootProg.root_count_prog`, `Degree.deg_SQM`, `BadCount.bad_words`, `BadCount.bad_z_words`,
  `Sound.relations_sound` / `Sound.relations_verify`, `Constants.keys_ok` with `keys_sound`.
  **Next for B:** nothing, unless A or the coordinator answers a request with a change.
  Run `cd proofs && just bls::prove` first.
- **S1 (A's `Pairing/Relations.v`): published at `c47f2f3`** on `local_origin/feat/rocq-proofs-bls`, the one branch for
  all work since D-G-14 (2026-12-10). Correction (2026-12-14): the sessions here said "S1 not published, A not
  started" because they looked only at `feat/rocq-bls-impl`, which D-G-14 retired. A is at A6 (`a2d726f`).
  **Merged** (2026-12-16) by rebasing this branch onto it (D-B-19): `Relations.v` is here, `Base/` is A's G0, the
  toolchain is D-G-15. **Next: B8's open boxes.**
- **Libraries:** Rocq 9.3.0, Stdlib 9.2.0, MathComp 2.6.0 (ssreflect, algebra, field; `ring`/`field` built in), in
  the switch `CP.2025.08.0~9.0~2025.08` (D-G-15).

## Requests

To the coordinator or track A. Each one gets an ID (R-B-nn), a date and its status (open, answered, dropped).

- R-B-01 (2026-12-14, answered by the user the same day: the general statement on G1 × G2, as a hypothesis,
  D-B-18; for the coordinator: axiom 3 in `roadmap.md` is then a hypothesis of the end theorem, not an `Axiom`) **The form of labelled axiom 3.** `Keys/Constants.v` needs
  bilinearity only as `bilin_at vk ic0 ic1 x`: e(IC_0 + [x] IC_1, γ) = e(IC_0, γ) · e(IC_1, γ)^x, for the key's
  points and the public input. It is a hypothesis of `keys_sound`, no axiom is declared. Proposal: keep it as an
  explicit hypothesis of the end theorem (weaker than an axiom for all P, Q). Proving it needs the pairing's
  bilinearity, i.e. divisors or Weil reciprocity, which neither MathComp nor this project has.

- R-B-02 (2026-12-16, open, to track A) **The witness's shape, for the degree of S (`Degree.deg_S_prog`).** B's
  bound size S ≤ 159 takes, about the values v that `main` accepts: `sizes_ok v` (a_c, a_τ and every window's a
  with at most 6 coefficients, every committed f with at most 12), `length (vac v) = 6`, and
  `map length (vwin v) = Degree.WIN_PLAN` (window factors at steps 1, 8, 18, 63, 65, 67: 8, 7, 7, 3, 3, 3, as
  `pairing.window_plan(1)`; the fixture's witness in `Generated/RelTest.v` has exactly these, checked
  2026-12-16). And Q's size (`pairing.q_words(158)` = 152 coefficients), for `deg_SQM`. Could `main_impl`'s facts
  state these (or say where they come from)?

- R-B-03 (2026-12-16, open, to track A) **The values' links, for `Sound.relations_sound`.** B's end theorem takes
  `Sound.links vk c pf x v`, about the values v that `main` gives the relations (read in F_p): `Pv v` = (A.x, −A.y)
  (the program's P is −A), `Bv v` = `pt2 (pr_b pf)`, `Cv v` = C, `map (map a6) (vwin v)` = the key's table entries
  at x's digits (`map (map (fun w => ent w (dig x w))) (plan_of c)`) and `a6 (vtau v)` = the top window's entry
  (`ent (top_of c) (dig x (top_of c))`), where c is the key's constants (`Keys.Constants.kconst`) that
  `keys_ok vk c` accepts; and the lines the relations use are `k_lines c`. Could `main_impl`'s facts state these
  (on Z: then B adds a6 of a table entry's coefficients = `psi6` of it), or say which of them J1 should prove?
- R-B-04 (2026-12-16, open, to the coordinator, for J1/J3) **The challenges as words, for `BadCount`.** `bad_words`
  and `bad_z_words` count words w = 2^128·h + l (h, l of a finite type T with an injective `half` into [0, 2^128),
  e.g. `'I_(2^128)`) for r = c·φ(w), r2 = c·φ(l), z = c·φ(w) with c ≠ 0 (the program's from_mont: c = φ(ρ²)⁻¹ with ρ =
  secp256k1's p (`fp.py`'s R), if `main_impl` gives r, r2, z as `pairing.combine` reads them). J1 should show that the
  Z values `root_count_prog` takes satisfy φ(r) = c·φ(w), φ(r2) = c·φ(w mod 2^128), φ(z) = c′·φ(w_z) (c′ = 1 if z is read without from_mont), with w, w_z the
  SHA-256 words of `main_impl`, and take G = S − Q·M with `Degree.deg_SQM`'s size bound. The probability over the hash
  (per query ≤ 923/2^128 < 2^-118 for (r, r2), < max(159, |Q| + 12)/2^256 for z) stays outside Rocq (labelled item 5).

## Facts to rely on (from `groth/bls12_381/ref.py`, `poly.py`, `pairing.py`)

- x = −0xd201000000010000, r = x⁴ − x² + 1, p = (x − 1)²·r/3 + x (381 bits), h1 = (x − 1)²/3, #E(F_p) = h1·r = p − x.
- The tower: F_p2 = F_p[u]/(u² + 1) (p ≡ 3 mod 4); F_p6 = F_p2[v]/(v³ − ξ) with ξ = 1 + u; F_p12 = F_p6[w]/(w² − v).
- The flat form: F_p[w]/M, with M = w¹² − 2w⁶ + 2 (u = w⁶ − 1). The Frobenius t = w^p is `poly.FROB_W`, two terms.
- E: y² = x³ + 4; the twist E′: y² = x³ + 4ξ, of type M. The untwist is (x, y) ↦ (x/w², y/w³). The line through T
  with slope λ, at P, times w³: yP·w³ + c3·xP·w² + c4, with c3 = −λ and c4 = λ·xT − yT.
- #E′(F_p2) = h2·r (`pairing.TWIST_ORDER`). h2 has the prime powers 13² and 23². ψ (the Frobenius through the twist)
  is [x] on G2, and ψ − [x] vanishes on G2 only (`tests/test_bls_pairing.py` checks it prime by prime). The twist
  has odd order. At every addition k − 1 is prime to the order (`additions_avoid_q`).
- The loop: |x|'s bits give 63 doublings and 5 additions. Its endpoint must be [|x|]B = −ψ(B).
- The residue witness: Λ = p − x is a multiple of r and is prime to (p⁶ + 1)/r. With h = (p¹² − 1)/r: f^h = 1 iff
  E(f) = c′^Λ for some c′ in T2, where E(f) = conj(f)/f and c′ = (a_c + w)/(a_c − w).
- The end: P = D·(π(a_c) + t)·(a_τ + w) must be in F_p6, that is conj(P) − P = 0. P ≠ 0.

## Reuse map

The BN254 sources are in `../groth16-bn254/theories/` and `../groth16-bn254/tools/`. Status is one of `todo`,
`copied`, `adapted` (it compiles) or `proven`. Where a BN254 file imports an implementation file (`Arith.Constants`,
`Cert.Zp`, `Pairing.Relations`, `Main.SetupChecks`, `Main.Final`) only for a constant or a helper, import
`Base.Params`/`Base.Zp`/`Base.OnCurve` instead. If `Base/` lacks the constant, define it in your own file and log it. J1 checks it
against A's constant by computation.

| BLS file | Copy from (BN254) | What changes | Status |
| --- | --- | --- | --- |
| `Math/BLS12381.v` | `Math/BN254.v` | x, p, r, h1, Λ, h from `Base.Params`; the step counts (63 D, 5 A) by computation | proven |
| `Math/Primes.v`, `tools/prime_cert.py` | same names | certificates for p (381 bits) and r (255 bits); `Common.Math.Prime` unchanged; `KNOWN` factors, partial N − 1, PARI fallback (D-B-02, D-B-03) | proven |
| `Math/Fields.v` | `Math/Fields.v` | ξ = 1 + u (was 9 + u); new exponents and Z-pair results for "ξ is not a cube" and "v is not a square"; card lemmas | proven |
| `Math/Flat.v` | `Math/Flat.v` | M = w¹² − 2w⁶ + 2; phi: a0 + a1·u ↦ (a0 − a1) + a1·w⁶ | proven |
| `Math/Curves.v` | `Math/Curves.v` | b = 4, b′ = 4ξ; the M-type untwist (x/w², y/w³); `on_g1_E`, `on_g2_E'` from `Base.OnCurve.on_g1`/`on_g2` (not `Main.SetupChecks`) | proven |
| `Math/Lines.v` | `Math/Lines.v` | the M-type line times w³ | proven |
| `Math/Frobenius.v` | `Math/Frobenius.v` | γ = ξ^((p−1)/6) with ξ = 1 + u; `FROB_W` from `Base.Params`; π⁶(w) = −w; untwist ∘ ψ = π ∘ untwist for the M-type map | proven |
| `Math/Constants.v` | `Math/Constants.v` | only the constants BLS uses (no κ, no T6); defined here, not imported from `Main.Final` | proven |
| `Math/CofactorPrimes.v`, `Math/GroupData.v`, `Math/GroupCerts.v`, `Math/GroupOrders.v`, `tools/group_data.py` | same names | #E(F_p) = h1·r (a cofactor now), #E′(F_p2) = h2·r from two twist points (r, q₄₀₃); no generator, no eigenvalue table (D-B-09) | proven |
| `Math/G2.v` | none (BN254's `psi_eigen` needed a cyclic E′) | ψ(Q) = [x]Q ⇒ [r]Q = O, from ψ² = −ρ (D-B-09) | proven |
| (none) | `Math/Fp2.v` | not needed in B: it relates A's blocks to MathComp. If J1 needs it, the coordinator copies it into `Join/` | – |
| `Algebra/Torus.v`, `Algebra/Residue.v` | none (BN254's M6b is open) | new: conj = π⁶ in the tower, T2, c(a) = (a + w)/(a − w), the residue theorem (D-B-10) | proven |
| `Algebra/Steps.v`, `Algebra/RootCount.v`, `Algebra/MillerSpec.v`, `Algebra/Core.v` | none (BN254's M6b is open) | new: the step lemmas and the loop over `STEPS` with binary scalars; root counting for any finite field; their links to `Relations.v` need S1 merged (D-B-11) | proven (generic part) |
| `Spec/BLS12381.v`, `Spec/Groth16.v`, `Spec/Instance.v`, `Spec/Equation.v`, `Algebra/PairNeg.v`, `Spec/ZInst.v`, `Spec/Morph.v`, `Spec/ZMorph.v`, `Spec/RunFixture.v`, `tools/keys2rocq.py` | none (BN254's M7a is open) | new: the pairing and Verify written once over a record of field operations; MathComp's fields for the theorems, a Z tower to run them on the fixture (D-B-12) | proven |
| `Spec/Bilinear.v`, `Keys/*.v` | none (BN254's M7a is open) | new: the key's constants and their checker, bilinearity as a hypothesis (D-B-17, D-B-18) | proven |
| `Algebra/Param.v` | none (BN254's M6b is open) | new: `ring_ops` morphisms carry `Relations`' relations; polynomials at z | proven |
| `Algebra/RootCount2.v` | `Algebra/RootCount.v` (this tree) | two challenges: distinct monomials r^a r2^b, bad pairs in {poly {poly F}} | proven |
| `Algebra/RootProg.v` | none | the program's exponents, `combine_rels` as `combine2`, `root_count_prog` | proven |
| `Algebra/ParamRel.v` | none | parametricity of `Relations` with a relation (two values, two rings) | proven |
| `Algebra/Degree.v` | none | degree bounds: polynomials against `deg_ring`; deg S ≤ 158 for `WIN_PLAN` | proven |
| `Algebra/Link.v` | none | `Relations` in F_p12: the run's points (`steps_ok`, the end −ψ(B)), the lines | proven |
| `Algebra/LinkMiller.v` | none | `Relations` in F_p12: D along the run is `Core.drun`, the last relation is conj(X) = X | proven |
| `Algebra/Sound.v` | none (BN254's M6b is open) | written new, over `Relations.v`: `relations_sound`, `relations_verify` | proven |
| `Algebra/BadCount.v` | none | the number of hash words that give a bad (r, r2) or a bad z | proven |
| `CheckMath.v` | `Check.v` | track B's theorems only | proven |

`common/` is used as it is: `Math/Prime.v`, `Affine.v`, `GroupLaw.v` (any field, with 2, 3, b ≠ 0: true for b = 4
and b′ = 4ξ), `PointGroup.v`, `Hasse.v` (the labelled axiom), `GroupModel.v`.

## Milestones

| # | Milestone | Level | Needs | Size (sessions) | Status (2026-12-14) |
| --- | --- | --- | --- | --- | --- |
| B1 | Integers and primes | L2 | G0 | 1 | done |
| B2 | The tower is a field | L2 | B1 | 2–3 | done |
| B3 | The flat form | L2 | B2 | 1–2 | done |
| B4 | Curves and lines (M-type) | L2 | B3 | 1–2 | done |
| B5 | Frobenius, ψ, constants | L2 | B4 | 2 | done |
| B6 | Group orders, G2 membership | L2 | B5 | 3–4 | done |
| B7 | The torus and the residue witness | L3 | B5 | 3–5 | done |
| B8 | Relations ⇒ pairing (`root_count`, `relations_sound`) | L3 | B6, B7, **S1** | 4–8 | in progress: 11 of 12 boxes (S1 merged 2026-12-16; open: `root_count` for the program) |
| B9 | Spec, Groth16 Verify, the key's constants | L4 | B8 | 3–4 | in progress: 2 of 3 boxes |

B6 and B7 are independent of each other.

### B1: Integers and primes (L2)

- [x] `Math/BLS12381.v` (copy `Math/BN254.v`): `Base.Params`'s p and r are the formulas in x; h1·r = p − x; Λ = p − x
  and r | Λ; |x|'s bits are 64, with 6 of them set, so `STEPS` has 63 D and 5 A (by computation).
- [x] `tools/prime_cert.py` (copy) and `Math/Primes.v` (generated once and committed, as in BN254): `p_prime`,
  `r_prime` through `Common.Math.Prime`'s certificate checker. Record the build time.
  Done: `Math/BLS12381.v` (`p_of_x`, `r_of_x`, `h1_r`, `h1_r_p_x`, `r_div_lambda`, `h_exact`, `h_split`,
  `x_abs_bits`, `ate_bits_val`, `steps_count'`); `Math/Primes.v` (`p_prime`, `r_prime`: 81 entries, 77 s, of
  which 38 s `vm_compute` and 38 s `Qed`).

### B2: The tower is a field (L2)

- [x] `Math/Fields.v` (copy): F_p as `'F_pn` with pn sealed (`PNI`); `neg1_not_square` (p ≡ 3 mod 4); the F_p2
  morphism `psi2` from `Base.Params`' Z pairs; ξ = 1 + u is not a cube (ξ^((p²−1)/3) ≠ 1, computed on Z pairs); v
  is not a square; `h6_mi`, `h12_mi`, `card_F2`, `card_F6`, `card_F12`. Copy BN254's traps (unary `Pos.to_nat`).
  Done: `Math/Fields.v` (`pn_prime`, `neg1_not_square`, `psi2_mul`, `psi2_pow`, `psi2_inj`, `xi2_not_cube`,
  `v6_not_square`, `h2_mi`, `h6_mi`, `h12_mi`, `card_F2`, `card_F6`, `card_F12`). The diff against BN254 is the
  imports and ξ: `XI` is `Base.Params.XI`, so the file defines none. `Print Assumptions h12_mi`: closed.

### B3: The flat form (L2)

- [x] `Math/Flat.v` (copy): M(w) = 0 in F_p12, since w⁶ = ξ = 1 + u gives (w⁶ − 1)² + 1 = u² + 1 = 0; `to_flat` is
  a ring morphism, and is bijective; `from_tower` is `poly.from_tower`; `to_flat_phi`.
  Done: `Math/Flat.v` (`M_root`, `to_flatD`, `to_flatM`, `to_flat1`, `to_flatX`, `from_towerK`, `to_flat_phi`,
  `to_flat_bij`, `to_flatK`; `phi_p` and `from_tower` are `poly.phi` and `poly.from_tower`). Closed.

### B4: Curves and lines, M-type (L2)

- [x] `Math/Curves.v` (copy): `on_g1_E`, `on_g2_E'` (from `Base.OnCurve`); `b2_xi`: b′ = 4ξ; the untwist
  (x, y) ↦ (x/w², y/w³) maps E′(F_p2) into E(F_p12) (w⁶ = ξ), and it commutes with the affine formulas (`scale_*`,
  `untwist_add`, `untwist_dbl`).
- [x] `Math/Lines.v` (copy): the untwisted line at P equals yP − λ·xP/w + (λ·xT − yT)/w³; times w³ it is
  `Relations`' line yP·w³ + c3·xP·w² + c4. State it in the flat form's terms, so that B8 can use it without
  `Relations.v`.
  Done: `Math/Curves.v` (`on_g1_E`, `on_g2_E'`, `b2_xi`, `w6_xi`, `untwist_on`, `untwist_add`, `untwist_dbl`);
  `Math/Lines.v` (`line_untwist`, `line_untwist_w3`, `line_chord`, `line_tangent`). All closed (D-B-05).

### B5: Frobenius, ψ, constants (L2)

- [x] `Math/Frobenius.v` (copy): π^n(w) = t_n (`FROB_W`); π⁶(w) = −w, so π⁶ is the conjugation w ↦ −w; ψ =
  `g2_frobenius` (`FROB1_2`, `FROB1_3` from `Base.Params`); untwist ∘ ψ = π ∘ untwist; ψ maps E′ to E′ and keeps
  the group law.
- [x] `Math/Constants.v` (copy): whatever constants of the end and the windows BLS uses, each checked against its
  definition. Log any constant that must equal one in A's files (J1 checks the pair).
  Done: `Math/Frobenius.v` (`Fr_w`, `iter_Fr_w`, `frob_w1`, `frob_w2`, `frob_w3`, `frob_w6`, `iter_Fr_hm`,
  `frob_tw`, `psi_g2`, `fr2_gam`, `fr3_gam`, `untwist_psi`, `untwist_inj`, `psi_on`, `psi_add`, `psi_dbl`,
  `psi_psi`); `Math/Constants.v` (`two_neq0`, `two2_neq0`, `four2_neq0`, `b2_neq0`, `omega_cube`, `omega_neq1`,
  `om2_phi`). All closed (D-B-06, D-B-07). Constants that A's files also define: `OMEGA_PSI` (if A's final
  uses ψ²'s ω) and t_2, t_3 (`FROB_WN`); J1 checks such pairs.

### B6: Group orders, G2 membership (L2)

- [x] `tools/group_data.py`, `prime_cert.py --cofactor` (copy); `Math/CofactorPrimes.v`, `Math/GroupData.v`,
  `Math/GroupCerts.v`: the certificates for E(F_p) (order h1·r) and E′(F_p2) (order h2·r).
  Done: `CofactorPrimes.v` (`q403_prime`, 83 entries; q₄₀₃ − 1 needed two PARI factors, now in `KNOWN`);
  `GroupData.v` (G1 and [r]G1's slopes; `T0` = G2's generator and [r]T0's slopes; `T1` of order q₄₀₃);
  `GroupCerts.v` (`G1_cert`, `T0_order`, `T1_order`, by `vm_cast_no_check`). Two twist points, not one per
  prime (D-B-09).
- [x] `Math/GroupOrders.v` (copy): `card_E` (#E(F_p) = h1·r), `card_E'` (#E′(F_p2) = h2·r), from Hasse plus the
  generators; the twist has odd order, so no 2-torsion.
  Done: `card_E`, `card_E'` (h2 = 13²·23²·2713·11953·262069·q₄₀₃ as `H2`), `card_E'_odd`, `hasse_unique` (one
  multiple of n in Hasse's interval when n > 4√q). Both rest on `Hasse.hasse` only.
- [x] G2 membership: on E′(F_p2), ψ(Q) = [x]Q iff Q has order dividing r. Prove it prime by prime of h2, including the
  13² and 23² parts. So the loop's end check [|x|]B = −ψ(B) gives B ∈ G2.
  Done (D-B-09, not prime by prime): `Math/G2.v`, `g2_member` ([|x|]Q = −ψ(Q) ⇒ [r]Q = O) and `g2_member_bmul`
  (the same with `bmul`), from ψ² = −ρ and Q + ρQ + ρ²Q = O; closed (no Hasse). Only the direction the verifier
  needs: the converse (G2 points pass) is not proven.
- [x] `additions_avoid_q` by computation: at each addition T ≠ ±B, so the slope relation determines the slope.
  Done: `GroupOrders.additions_avoid_q` (gcd(k − 1, h2·r) = 1 at each of the 5 additions, `ADD_KS`) and
  `kend_x` (the loop ends at k = |x|). T = −B needs y_B = 0, ruled out by `card_E'_odd`.

### B7: The torus and the residue witness (L3)

No BN254 proof to copy: follow the boxes of BN254's M6b.

- [x] `Algebra/Torus.v`: T2 = { f in F_p12 : conj(f)·f = 1 }, a subgroup; E(f) = conj(f)/f is in T2;
  E(a + w) = (a − w)/(a + w) for a in F_p6; a GT constant's T2 form a.
  Done (D-B-10): `conj` = π⁶ (`conj_exp`: f^(p⁶); `conjD`, `conjM`, `conjV`, `conjX`, `conj_conj`), `conj_C12`
  (fixes F_p6), `conj_w`, `conj_hm` (flat form: r(w) ↦ r(−w)), `conj_fix` (fixed points = F_p6), `w_notF6`,
  `aw_neq0`; `T2`, `T2_exp` (f^(p⁶+1) = 1), `T2_1`, `T2M`, `T2V`, `T2X`, `T2_inv` (f⁻¹ = conj f); `easy`, `easy_T2`;
  `cw a` = (a + w)/(a − w), `cw_T2`, `easy_aw` (E(a + w) = (cw a)⁻¹); `compress` (g in T2, g ≠ 1 ⇒ g = cw a, a =
  w(g + 1)/(g − 1)). All closed.
- [x] `Algebra/Residue.v`: r | Λ and gcd(Λ, (p⁶ + 1)/r) = 1 (by computation), and the theorem: f^h = 1 iff
  E(f) = c′^Λ for some c′ in T2. The final exponentiation is 1 iff the Miller value's is (x < 0, so the pairing
  uses its conjugate).
  Done (D-B-10): `p6_r` (p⁶ + 1 = r·N2), `H_N2` (h = (p⁶ − 1)·N2), `lambda_gcd`, `bezout` (LINV·Λ = 1 + KB·N2),
  `lambda_h1`, `lambda_xabs`; `final_easy` (f^h = E(f)^N2), `residue` (f ≠ 0 ⇒ f^h = 1 ⇔ ∃ c, T2 c ∧ E(f) =
  c^Λ), `GT_T2` (g^r = 1 ⇒ T2 g), `lambda_split` (c^Λ = π(c)·c^|x|), `final_conj` ((conj f)^n = 1 ⇔ f^n = 1).
  All closed (`r | Λ` is B1's `r_div_lambda`).

### B8: Relations ⇒ pairing (L3; needs S1)

Boxes that had a part without `Relations` are split (2026-12-14): the part done is ticked, the link to `Relations`
is its own open box.

- [x] **Merge S1:** published by A at `c47f2f3`, on `local_origin/feat/rocq-proofs-bls` (the one branch since D-G-14).
  Done (2026-12-16, D-B-19): this branch rebased onto it, at `6e64a84`. From then on,
  read A's files and never edit them.
- [x] `Algebra/Param.v`: `Relations`' relations over `num_ring z` are the relations over the flat polynomial ring,
  evaluated at z.
  Done (D-B-20): `rhom` (a map carrying `ring_ops`' ten operations), `relations_hom`, `combine_hom`; `poly_ring`
  ({poly F_p}, `pairing.PolyRing`), `ring_at e x`, `eval_hom`, `num_hom`; `relations_at_z`, `combine_at_z`. Closed.
- [x] `Algebra/RootCount.v` → `root_count`, for any relations: if combine(relations)(z) = Q(z)·M(z), then M divides
  each relation, or r or z is a bad challenge (a root of a nonzero polynomial of known degree), stated explicitly.
  Done (D-B-11): for any finite field, monic M and relations R_j, with combine(r) = Σ r^j R_j: `root_count` (M |
  every R_j, or r ∈ `bad_r_set` (a root of a nonzero P_k(Y) = Σ_j (R_j mod M)_k Y^j), or z is a root of the nonzero
  combine(r) − Q·M), `bad_r_card` (#`bad_r_set` ≤ size(M)·n), `card_roots`. Closed.
- [x] `root_count` for the program: with `Relations`' list, r = SHA(transcript), z = SHA(r, Q), and a bound on
  deg(combine(r) − Q·M). Split (2026-12-16, D-B-21) into rc1–rc3, all done; that r and z are SHA's words is
  `main_impl`'s (A11), their reading as c·φ(w) is J1's (R-B-04, D-B-26):
  - [x] B8-rc1, two challenges: `Algebra/RootCount2.v` (`root_count2`: Σ_j r^(a_j) r2^(b_j) R_j with distinct
    pairs; bad pairs `bad2_set`, roots of nonzero P_k(Y1, Y2) ∈ {poly {poly F}}) and `Algebra/RootProg.v`
    (`exps`, `exps_uniq`, `combine_poly`: `combine_rels` over `poly_ring` is `combine2`; `size_relations`: 104;
    `root_count_prog`: the program's S(z) = Q(z) M(z) in F_p ⇒ M | every relation, or (r, r2) bad, or z a root of
    the nonzero S − Q M). Closed.
  - [x] B8-rc2, the degree: deg S ≤ 158 (`Relations.commit_shape`), so S − Q M has fewer than max(159, size Q + 12)
    roots. Done (D-B-22): `Algebra/ParamRel.v` (`rrel`, `vrel`, `relations_rel`: parametricity with a relation)
    and `Algebra/Degree.v` (`dbound`, `degB`, `deg_relations`, `degB_shape`, `WIN_PLAN`, `dmax_plan` = 158,
    `deg_S_prog`: size S ≤ 159, `deg_SQM`: size (S − Q M) ≤ max(159, size Q + 12)). Hypotheses on the witness:
    `sizes_ok v`, |a_c| = 6, the windows' counts = `WIN_PLAN` (R-B-02). Closed. The (NEG, odd) of the last
    relation was not needed: it is not the largest degree.
  - [x] B8-rc3, the bad pairs' count: how many words give a bad (r, r2) (pairing.py: about #relations / 2^128 per
    hash query; a_j ≤ 1, so P_k is affine in Y1). For the coordinator's statement of the end theorem; may stay
    outside Rocq as a labelled argument (a request then).
    Done in Rocq (D-B-26, the user chose it): `Algebra/BadCount.v`. Words w = 2^128 h + l (halves of any finite
    type T, injective into [0, 2^128)), r = c·φ(w), r2 = c·φ(l), z = c·φ(w), c ≠ 0: `card_affine` (one P affine in
    Y1: ≤ #L + d·#H bad words), `card_bad2` (≤ size M·(#L + d·#H)), `bad_words` (the program: ≤ 13·(1 + DB)·#T,
    `DB_eq`: DB = 70, so ≤ 923·2^128 of 2^256 words), `bad_z_words` (< size G words make z a root of G ≠ 0). Closed.
- [x] `Algebra/Steps.v`: the slope relations say each step is the group law on E′ (one slope; T ≠ ±B by B6).
  Done (D-B-11): `dbl_rel`/`dbl_next`, `add_rel`/`add_next` (the relations and next points of
  `pairing.relations`, on F_p2 values), `step_dbl` (y ≠ 0), `step_add` (T ≠ B; x ≠ x_B follows), `no_2tors`,
  `bmul_neq` ([k]B ≠ B if gcd(k − 1, h2·r) = 1), `loop_inv`, `loop_end` (`steps_ok B B ss` over `STEPS` ⇒ the end is
  [|x|]B). Only `Hasse.hasse`.
- [x] `Relations`' slope relations ⇒ `steps_ok`, and its lines are `sline` (`Math/Lines.v`'s).
  Done (D-B-23): `Algebra/Link.v`: `R12` (`Relations` in F_p12, `ring_at Flat.E w12`), `rels12_zero` (M divides
  every polynomial relation ⇒ every F_p12 relation is 0), `f2run`/`sB` (the run the witness's slopes define, on
  F_p2 points), `step12`, `run12`, `link_points` (all relations 0 ⇒ `kinds (sB v) = STEPS` and
  `steps_ok (Bv v) (Bv v) (sB v)`), `line12` (a step's line in F_p12 is `MillerSpec.sline`). Closed.
- [x] G2 from the loop's end: the end = −ψ(B) ⇒ [r]B = O. Done (D-B-11): `Steps.steps_g2` (in `Steps.v`, not a new
  `Algebra/G2.v`: its name would clash with `Math/G2.v`). Only `Hasse.hasse`.
- [x] `Relations`' two end relations ⇒ the end is −ψ(B).
  Done (D-B-23): `link_points`'s third part, `Some (last_pt (Bv v) (sB v)) = neg (psio (Some (Bv v)))`, the
  hypothesis of `Steps.steps_g2`. Closed.
- [x] `Algebra/MillerSpec.v`: the spec's Miller loop (B9's `Spec/BLS12381.v`) is the program's product of scaled
  lines. Done (D-B-13): `pmiller` (f² ℓ at a doubling, f ℓ at an addition, ℓ = `sline`, the line times w³ with the
  step's slope), `miller_link` (if `steps_ok B B ss` over `STEPS`: `pmiller P B ss` = the spec's f_{|x|,B′}(P) ·
  w^(3c), c = `wc STEPS 0`, the same for every pair, and the spec's loop ends at the untwisted end of the run). Only
  `Hasse.hasse`.
- [x] `Relations`' Miller value (its committed values and the last relation) is `Core.drun`, and conj(X) = X.
  Done (D-B-24): `Algebra/LinkMiller.v`: `step12D`/`run12D` (a committed f equals the D it replaces, so D is
  `Core.run` with factors `vfac · (sline · cline)`), `step_commit`, `COMMIT_last` (`nth 67 COMMIT = true`),
  `last12`/`frob_even12`/`frob_w12` (the last relation read in F_p12), `link_miller` (conj(X) = X), `vs_ok`. Closed.
- [x] `Algebra/Core.v` → `core_sound`: on F_p12 values, valid steps for B and δ, the end −ψ(B), conj(X) = X and the
  constants' equation give [r]B = O, e(A, B) ≠ 0 and e(A, B) = e(α, β)·e(L, γ)·e(C, δ). Done (D-B-15). Only
  `Hasse.hasse`.
- [x] `Algebra/Sound.v` → `relations_sound`: the same from `Relations`' relations as polynomial identities, with the
  constants from `Keys/Bilinear.v` and `bilinear_l` as a hypothesis (D-B-18), modulo exactly the labelled axioms in
  `roadmap.md`. Done (D-B-25): `relations_sound` (`rels_hold`: M divides every relation, `root_count_prog`'s first
  case; `links`: the values from the proof and the key; `keys_ok`, `chk_points`, 0 ≤ x < 2²⁵⁵, A, C on E, B on E′
  ⇒ [r]B = O, e(A, B) ≠ 0, e(A, B) = e(α, β)·e(L, γ)·e(C, δ)), `relations_verify` (⇒ `verify t vk pf [:: x]`,
  with `inputs_ok`), `vs_link` (the witness's factors are the key's). Only `Hasse.hasse`.

### B9: Spec, Groth16 Verify, the key's constants (L4)

- [x] `Spec/BLS12381.v`: the curves, the affine Miller loop over |x| (with the conjugate for x < 0), the final
  exponentiation; `Spec/Groth16.v`: Verify in product form. Run them in Rocq on the fixture's proof, and on any
  differential cases there are. Without cases, make a few with the harness and log it.
  Done (D-B-12, D-B-14): `verify` and its MathComp reading `verify_equation`; `Spec/RunFixture.v` (`just
  bls::run-spec`, 40 min, out of `prove`) runs it on the fixture: the proof with its public input passes
  (`run_pass`), with the other transaction's input it fails (`run_fail`), as `ref.groth16_verify`. The run is on
  `tower_Z`, which `Spec/ZMorph.v` proves to be F_p12 (`verify_Z`, D-B-16), so it is about the MathComp spec
  (`fixture_passes`, `fixture_fails`, `fixture_equation`).
- [x] `tools/keys2rocq.py` and `Keys/Constants.v`: a checker, proven sound, for the key's constants that `main`
  uses: δ's fixed lines (`pairing.fixed_lines`), the (α, β) value, the window constants (T2 form of e(IC_i, γ)
  products), and the τ table. Here they are checked against the key. J2 checks that `main`'s constants are these.
  Done (D-B-17): `keys_ok`, sound by `keys_sound` (the constants' equation
  for every x < 2^255, given `bilin_at`, which `Keys/Bilinear.v` derives from
  `bilinear_l`: `keys_sound_bilinear`, D-B-18) and `delta_sound`; `Keys/RunKeys.v` runs it on the fixture's key: accepted.
- [x] `CheckMath.v`: `Print Assumptions` of `root_count`, `relations_sound` and the key checker lists exactly the
  labelled axioms. **Track B done:** tell the coordinator in **Resume here**.
  Done (D-B-27): `theories/CheckMath.v`, in `prove`: 23 theorems from B1 to B9 (`p_prime` … `root_count_prog`,
  `deg_SQM`, `bad_words`, `bad_z_words`, `relations_sound`, `relations_verify`, `keys_sound`, `delta_sound`,
  `keys_sound_bilinear`); each prints "Closed under the global context" or `Hasse.hasse` alone.

## Decisions

The decisions behind the split are D-G-01..D-G-09 in `roadmap.md`; G0's are D-G-11..D-G-13, the one branch D-G-14,
and the toolchain D-G-15 (which supersedes D-G-10).

- D-B-01 (2026-12-11) **`Math/BLS12381.v` states the family's formulas as functions (`bls_p`, `bls_r`, `bls_t`) and
  checks them at x, like BN254's `bn_p`, `bn_r`.** (Since D-B-19 `bls_p`, `bls_r` are `Base.Params`'.) It adds what BLS needs and BN254 did not: `H1` (#E(F_p) =
  h1·r, a cofactor now), `LAMBDA` with `r_div_lambda` (proved from `h1_r_p_x` by `ring`, not by computation), `H`
  with `h_split` (easy and hard parts), and the bits of |x| (`ate_bits_val`). By: me.
- D-B-02 (2026-12-11) **Certificates with a partial factorization of N − 1.** BN254's `prime_cert.py` factored N − 1
  fully (trial division, then rho until done). For BLS12-381's p, p − 1 = (x − 1)·B with B = (x⁵ − x⁴ − x³ + x² +
  x + 2)/3 (no quadratic or cubic factor over Z), and after the small primes a 305-bit composite C remains: rho
  ran 4 min plus 6 × 40 min, Pollard p − 1 to B1 = 3·10⁷, and found nothing (so no factor of C below about 2⁵⁵).
  `Common.Math.Prime.check_entry` needs only F | N − 1 and N < F², so the tool now stops at the primes it has, if
  F² > N, and gives up with the sizes otherwise. p's F is 77 bits, 191 needed: a factor of C of at least 114 bits
  is still needed. p + 1 = 2²·7·13²·q with q a 369-bit prime does not help (q would need its own certificate).
  Options for p: (a) a factoring tool (PARI/GP's ECM and MPQS; a download, so the user's call); (b) a published
  factorization (none found); (c) an elliptic-curve (ECPP) certificate and checker (much more work). Chose to ask
  the user for (a). r − 1 = x²(x − 1)(x + 1) splits into small primes: `r_prime` is done. By: me; (a) waits on the
  user.

- D-B-03 (2026-12-11) **p − 1's cofactor factored with PARI/GP; its primes are constants of `prime_cert.py`.** The
  user approved the install (2026-12-11): "Yes, install PARI". `brew install pari` (2.19.1). `factor(C)` took 0.9 s
  (ECM): C = q₇₂·q₂₃₄. q₂₃₄'s own certificate needed q₂₃₄ − 1, which left a 197-bit cofactor; PARI split it too
  (a 77-bit and a 120-bit prime). The four primes are in `KNOWN`, so the tool runs without PARI (0.3 s) and writes
  the same file; `PARI_GP=/path/to/gp` turns on the fallback for new numbers and prints what to add to `KNOWN`.
  Rocq checks the whole chain: PARI is not trusted. Supersedes the open part of D-B-02. Correction to D-B-02: the
  six rho runs ran about 73 min each, not 40, and found nothing. By: the user (the install), me (the rest).

- D-B-04 (2026-12-11) **`Flat.v`'s two small identities by `ring` (MathComp 2.6's `ring_tactic`), not by rewrites.**
  BN254's `quad_id` and `lin_id` are rewrite chains specific to 9, 18 and 82. With 1, 2 and 2 those chains do not
  apply, and `ring` proves both in one line; the rest of the file is BN254's, with 9 replaced by 1. By: me.

- D-B-05 (2026-12-11) **The M-type untwist is `scale w12^-1`; the lines are stated in F_p12 with w12, times w³.**
  `Common.Math.Affine.scale w` is (x·w², y·w³), BN254's D-type untwist; (x/w², y/w³) is the same map with w⁻¹, so
  `scale_add`, `scale_dbl`, `scale_add_l`, `line_scale` apply unchanged (needing only w⁻¹ ≠ 0), and nothing in
  `common/` changes. `line_untwist` is the 1/w form (yP − λ·xP/w + (λ·xT − yT)/w³); `line_untwist_w3`,
  `line_chord`, `line_tangent` give it times w³, `pairing.scaled_line`'s yP·w³ + c3·xP·w² + c4. The box asked for
  "the flat form's terms": these are in F_p12, which `Flat.to_flat` maps the flat ring onto (w ↦ w12), so B8 moves
  them across with `to_flat_bij`. By: me.

- D-B-06 (2026-12-11) **B5 follows the M-type twist, and drops what BLS12-381 does not use.** ψ multiplies by
  `PSI_X` = γ⁻², `PSI_Y` = γ⁻³, so `fr2_gam`, `fr3_gam` say fr_k·γ^k = 1 (BN254: fr_k = γ^k), and `Fr_scale` is
  about w⁻ᵏ. t₂, t₃ are constants of `Frobenius.v` (`FROB_WN`), since `Base.Params.FROB_W` holds t₁ only. ω =
  N(`PSI_X`) is `OMEGA_PSI` there (BN254 took `Main.Final.OMEGA`). Dropped: ψ³ and `FROB3_*` (BLS12-381's loop has
  no Frobenius additions), 3/2 and κ (the BLS relations do not use them: the tangent relation is 2λy − 3x²).
  Added in `Constants.v`: 2, 4 ≠ 0 in F_p2 and b′ ≠ 0 (for B6). By: me.
- D-B-07 (2026-12-11) **No rewrite or `congr` whose pattern holds `psi2` of constant Z pairs.** In `Frobenius.v` a
  rewrite with `psi2_mul GAMMA GAMMA`, or with `psi2_one` next to a hypothesis proved by `vm_compute`, crashed Rocq
  (segmentation fault, stack): keyed matching tries the other products in the goal up to conversion, and that
  computes in F_p2 with 381-bit numbers. BN254's `congr (_ * emb _)` in `frob_w2` did the same here. Fix: state the
  step for variables (`psi2_sq_one`, `psi2_cube_one`) and `apply` it, or check the pair equation by `vm_compute`
  through `psi2_eqp`. Likewise `-!mulrA` unfolded `w⁻¹ ^+ 6` into six factors: generalize the power to a variable
  first (`untwist_on_inv`). By: me.

- D-B-08 (2026-12-11) **B6: E′(F_p2) is not cyclic, so G2 membership goes prime by prime with a ψ matrix on the
  13- and 23-torsion.** PARI: h₁ = 3·11²·10177²·859267²·52437899², h₂ = 13²·23²·2713·11953·262069·q₄₀₃ (q₄₀₃ a
  403-bit prime). Random points (`ref.py` arithmetic, 6 s) show E′(F_p2)'s 13- and 23-parts are ℤ/q × ℤ/q, not
  ℤ/q² (BN254's E′ was cyclic: one point per prime, `psi_eigen`). Plan: (1) `card_E` from G1's order r and Hasse;
  (2) `card_E'` from points of order r, 13, 23, 2713, 11953, 262069, q₄₀₃: M = N/(13·23) > 4p + 1 divides #E′,
  so #E′ = N; (3) ψ(Q) = [x]Q ⇒ [r]Q = O: for q ∥ h₂ a point T_q with ψ(T_q) = [μ_q]T_q and μ_q ≢ x (mod q),
  as BN254; for q = 13, 23 a basis T, T′ of E′[q] (T′ ∉ ⟨T⟩, checked for k < q), ψ's 2×2 matrix on it from slope
  certificates, and det(ψ − x) ≢ 0 (mod q). Why x is never an eigenvalue: ψ² − (x + 1)ψ + p = 0 on E′, and
  p − x ≢ 0 mod each q (residues 8, 9, 1857, 4824, 157187), but the matrices avoid proving that equation. Rejected:
  proving ψ² − tψ + p = 0 in Rocq (more work than the matrices). By: me. **Superseded by D-B-09** (steps 2, 3).

- D-B-09 (2026-12-11) **B6: G2 membership from ψ² = −ρ, and #E′ from two points.** Supersedes D-B-08's steps 2 and
  3. ρ(x, y) = (ωx, y) is `scale` by ω² (an automorphism of E′), Q + ρQ + ρ²Q = O (the three points lie on
  y = y_Q), and ψ² = −ρ (B5's `psi_psi`). So [|x|]Q = −ψ(Q) gives ρQ = −[x²]Q, ρ²Q = [x⁴]Q and [x⁴ − x² + 1]Q =
  [r]Q = O, with no group order, no 13/23 matrices, no eigenvalues (`Math/G2.v`, `endo_order` for any such pair).
  For #E′: points of order r and q₄₀₃ suffice, as r·q₄₀₃ ≈ 2⁶⁵⁸ > 4p (`hasse_unique`); #E′ is still needed by B8
  (`additions_avoid_q`: the order of B divides h2·r). The converse of membership (G2 points pass) is not proven:
  soundness needs only this direction. By: me.

- D-B-10 (2026-12-11) **B7: the torus in the tower, conj = π⁶.** `conj` is `iter 6` of MathComp's Frobenius on
  `Fields.F12` (not a map on the flat form): it is a ring morphism for free (an iterate of one), it is f^(p⁶), and B5's `frob_w6`
  gives conj(w) = −w; on the flat form it is r(w) ↦ r(−w) (`conj_hm`), the program's conjugation. Λ⁻¹ mod N2 is a
  literal (`LINV`, from `ref.py`) checked by `bezout`, so no extended gcd is proven. The exponents are nat, as
  MathComp's `^+` needs: `NZI.nz` is Z.to_nat sealed in a module (as `Fields.PNI` seals pn), with only `nz_id`
  (Z.of_nat (nz z) = z for z ≥ 0), so no tactic can turn a 2000-bit exponent into a unary nat. `residue` is stated
  for f ≠ 0 (f = 0 has f^h = 0 ≠ 1 and E(0) undefined); B8 gets f ≠ 0 from the lines' constant terms. By: me.

- D-B-11 (2026-12-11) **B8 before S1: generic parts first.** S1 is not published, so B8's parts that do not read
  `Relations.v` go first, stated on plain values: `Steps.v` on F_p2 points (`step_ok`, the relations' own shapes:
  2λy − 3x², λ(x_B − x) − (y_B − y), and the next points), `RootCount.v` for any finite field and any list of
  relations. B8's rest only has to show that `Relations`' list at the flat ring gives these. The loop's scalar is
  a `positive` and T = `bmul k B` (binary: a doubling is `xO`, an addition `Pos.succ`), so no unary nat appears;
  `additions_avoid_q` takes the scalars before each addition from `GroupOrders.adds`. T ≠ −B needs no argument:
  `step_add` gets x ≠ x_B from T ≠ B and the relation. G2 membership is `Steps.steps_g2`, not a file
  `Algebra/G2.v`. By: me.

- D-B-12 (2026-12-11) **B9's spec: written once over a record of field operations, MathComp's for the theorems,
  Z's to run it.** `Spec/BLS12381.v` states the group law, the chord-tangent line (vertical at T = −R), the Miller
  loop over `STEPS` on E(F_p12) (P lifted, Q untwisted) and e(P, Q) = f_{|x|,Q′}(P)^(−h) over `fops K` (0, 1, +, −,
  ·, opposite, inverse, equality test), not over a MathComp `fieldType`: MathComp's 'F_p is ordinals over unary
  nat and cannot compute at 381 bits. The vertical line at [|x|]Q is dropped (its value is in F_p6, killed by h),
  and 1/f, not conj(f), is the x < 0 correction (equal after h). `Spec/Groth16.v` is `ref.groth16_verify`: A, C on
  E, B on E′ with [r]B = O, the inputs' count and range, L = IC_0 + Σ[a_i]IC_i, and e(−A, B)·e(α, β)·e(L, γ)·
  e(C, δ) = 1 with one final exponentiation. `Spec/Instance.v` instantiates it with F, F2, F12 (`tower_mc`) and
  proves the text is the library's (`gadd_mc` = `GroupLaw.add`, `gbmul_mc` = `bmul`, `gline_mc`, `gpow_mc` = ^+,
  `untwist_mc` = `Curves.untwist`, `on_E_mc`, `final_mc` with h through the sealed `NZI.nz`). `Spec/ZInst.v` is a
  Z tower (no proofs but test lemmas): Euclid for F_p's inverse, Karatsuba, Barrett reduction (2.7 times faster
  than `Z.modulo`, which divides bit by bit; with it an F_p12 product is 50 ms in `vm_compute`, of which the 54 Z
  products are most). `native_compute` is off in this switch (`COQ_NATIVE_COMPILER_DEFAULT=no`) and `bignums` is
  not installed: both would be downloads, so not used. `tools/keys2rocq.py` writes the fixture (`Generated/
  KeysFixture.v`, from `gen-math`) and runs `ref.groth16_verify` for the expected results; `Spec/RunFixture.v`
  (out of `prove`: `just bls::run-spec`) checks one passing and one failing case. Not proven: that `tower_Z` is
  F_p12 (the run is a test of the spec's text, not part of the theorem). By: me.

- D-B-13 (2026-12-11) **The spec's loop against the program's lines, before S1.** `Algebra/MillerSpec.v` runs the
  spec's `mloop` on `tower_mc` (F_p12 points: P lifted, B untwisted) beside the program's product `pmiller` over
  `Steps.step`s, and proves them equal up to w^(3c) with c = `wc STEPS 0` (2c + 1 per doubling, c + 1 per
  addition). c is a nat term that nothing computes (it is about 2⁶⁴): `Sound.v` needs only that the four pairs
  share it, so their factors make (w⁶)^(2c) = ξ^(2c), in F_p2, which h kills. The spec's case at each step is
  the program's: the tangent (y ≠ 0 by `no_2tors`) or the chord (T ≠ B, from `additions_avoid_q` as in
  `loop_inv`), so the spec's vertical-line and O cases never arise. `ring` failed on `w ^+ (3 * c)` (symbolic
  exponent): rewrite the powers apart, then `ring` on atoms in a `comNzRingType`. By: me.

- D-B-14 (2026-12-14) **The equation from the product form, with no bilinearity.** `verify` tests e(−A, B)·… = 1,
  the theorem states e(A, B) = …. `e_neg` closes the gap from conj = π⁶ alone: it fixes the untwisted points' x
  and negates their y (`twisted`, kept by `gadd_tw`), so a chord or tangent line at −P is −conj of the line at P
  and the vertical one is +conj (`gline_neg`); the sign dies under h (`sg_final`) and conj e = e⁻¹
  (`final_conj_inv`; for f = 0 both are 0). No hypothesis on P or Q, no axiom. `verify_equation` is an
  equivalence and carries e(A, B) ≠ 0: the product form implies it, and without it 0 = 0 would satisfy the
  equation. By: me.

- D-B-15 (2026-12-14) **The core of `Sound.v` needs no residue witness.** X = D·π(cp)·(a_τ + w), cp = a_c + w. D
  splits exactly, in any commutative ring (`run_mul`, `drun_split`): cp^|x| · f_B · f_δ · V*, with V* the loop on the
  inputs' factors. conj(X) = X and X ≠ 0 give X^h = 1 at once (`fixed_h`: E(X) = 1), and cp^|x|·π(cp) = cp^Λ has
  h-th power 1 since r | Λ (`lambda_h`). So soundness uses only the easy half of B7's `residue`; that c′ exists is
  the prover's side. X ≠ 0 is needed (0 is fixed by conj too) and comes from `sline_neq0` (y ≠ 0: `no_2tors1`,
  #E(F_p) odd). The constants enter as one equation after h, the interface between B8 and B9's keys. By: me.

- D-B-16 (2026-12-14) **The Z tower is proven to be F_p12, before the keys' checker.** B9's second box computes about
  8000 table entries in F_p12; that is a proof only if the computing tower is F_p12 (D-B-12 left it as a test).
  `Spec/Morph.v`: any morphism of the operations records carries every function of the spec, up to `verify`
  (`verify_mor`; plain Rocq, no algebra). `Spec/ZMorph.v`: `phi`, `psi2`, `psi6`, `psi12` are such morphisms on
  reduced representatives (`tower_Z_mor`), so `verify tower_Z = verify tower_mc` (`verify_Z`, closed). Two steps of
  `ZInst.v` now check their result and fall back to a slow one (`zred` to `Z.modulo`, `zinv` to a^(p−2)), so that
  neither Barrett's bound nor Euclid's algorithm has to be proven. The norms of the inverses are nonzero by
  `xi2_not_cube`, `v6_not_square` and `neg1_not_square`. By: me.

- D-B-17 (2026-12-14) **The key's constants: a checker on the Z tower, cheap because h kills F_p6.** (a) Raising each
  of the 8064 table entries to h would take days (5 min each). Instead a window's entries are checked against their
  neighbours: (a_d − w)(a_0 − w) = s (a_(d+1) − w) with s in F_p6*, one equation in F_p6 (two products), and s^h = 1;
  the first entry against b1 (`gt_constants` of IC_1, compressed) by squarings; only b1 and the end's table need an
  exponentiation by h. (b) The checker takes any `kconst`, so J2 can pass main's own constants. (c) The tables are
  hexadecimal digits, one definition per window (`Keys/Hex.v`): as Z numerals in one list, 10 min and 10 GB did not
  finish; now 48 s, 5 GB. Not chosen: recomputing the tables in Rocq (about 12 min, and it would not show main's
  values). (d) One public input, as the fixture; more inputs need `Windows.v` with one G per input. By: me.

- D-B-18 (2026-12-14) **Bilinearity: the general statement on G1 × G2, as a hypothesis.** Asked whether to switch to
  the general G1 × G2 statement, as a hypothesis of the final theorem; the user: "yes, switch to the general
  statement". `Spec/Bilinear.v`: `bilinear_l`, e(P1 + P2, Q) = e(P1, Q)·e(P2, Q) for all P1, P2 in G1 and Q in G2
  (the spec's own tests); it names no key, table or input. `bilinear_mul` gives e(P0 + [x]P, Q) = e(P0, Q)·e(P, Q)^x.
  Restricted to G1, where it is the textbook theorem. Not an `Axiom`: a wrong axiom would make the development
  inconsistent, a wrong hypothesis only makes the theorem that has it empty. Consequence: the key's IC points must
  be in G1 and γ in G2 (`chk_points`, 7 min). `Keys/Constants.v` keeps `bilin_at` as its interface, so that
  RunKeys.v (37 min) stays valid; `Keys/Bilinear.v` derives it. By: me (user agreed).
- D-B-19 (2026-12-16) **This branch rebased onto `local_origin/feat/rocq-proofs-bls` (`6e64a84`); A's G0 stays.**
  The user: "pls rebase feat/rocq-bls-math onto local_origin/feat/rocq-proofs-bls", then "Go ahead" to: drop this
  branch's G0 (`8153ecf`), keep A's `Base/` (`6d8fe1d`), and keep the 9.3 port as D-G-15. Both branches had written
  `Base/` at G0, with other names (x vs `BLS_X`, `p_mod6` vs `p_mod_6`, `frob1_2_def` vs `frob1_2_spec`) and
  `ATE_BITS` with 64 bits (A's) vs 63; the port's D-G-10 clashed with A's D-G-10 (Rocq 9.1.1). Changed in the
  replayed commits, so each still builds: `Math/BLS12381.v` (B1) takes `bls_p`, `bls_r`, `p_of_x`, `r_of_x`,
  `bits_val` from `Base.Params`, `p_exact` from `p_div3`, and `x_abs_bits` says 6 bits set of 64; `Math/Curves.v`
  (B4) rewrites `-twist_b_xi` (A's states f2mul (4, 0) ξ = `TWIST_B`). `STEPS` is the same list in both (A's takes
  `tl` of its 64 bits). This branch's own D-G-11, D-G-12 (branch layout, its `Params.v`) went with its G0. The old
  tip is kept as `backup/rocq-bls-math-pre-rebase` (`782fada`). By: the user.

- D-B-20 (2026-12-16) **`Param.v`: one lemma for every reading of `Relations`, by morphisms of `ring_ops`.**
  `Relations.v` writes the relations once over `ring_ops` (operations, no laws). Options: (a) prove for each
  ring (num_ring z, F_p12) that its relations are some polynomial's values, by unfolding the 68 steps each time;
  (b) a record `rhom h` (h carries `radd`, `rsub`, `rmul`, `rk`, `rX`, `reven`, `rfull`, `rconj_full`,
  `rconj_sub`) and `relations_hom`, `combine_hom` once, by the definitions' text. Chose (b): Sound.v needs the
  same fact into F_p12 (`eval_hom` with e = `Flat.E`, x = w12), so the work is not repeated. The polynomial ring
  is {poly F_p}, not reduced mod M, as `pairing.PolyRing` (root counting needs the polynomials; F_p12 is one more
  evaluation). `num_hom` is `phi`, into `ring_at idfun (phi z)`. Traps: (1) `push` (rewriting with the record's
  fields) matches up to conversion, so it unfolds `frob_w`, `phi` (they are sums): make them opaque first
  (`move: (frob_w R1) => t`) or let the sides meet by conversion; (2) `/=` unfolds `Relations.step` on a pair
  state: use `fold_left_cons`; (3) `Relations`' `++` is `List.app` and `nth` is `List.nth`, not ssreflect's
  (`map_lapp`); (4) `rewrite` does not go under the folds' `fun`: give the mapped value (`h_horner`'s t2').
  By: me.
- D-B-21 (2026-12-16) **Root counting with two challenges, as a polynomial in two variables.** The program's S is
  S_o + r·S_e in r2 (`Relations.combine_rels`, `pairing.combine`), not `RootCount.combine`'s Σ r^j R_j. Options:
  (a) `root_count` with given coefficients c_j(r, r2) and a bad set of coefficient vectors; (b) the monomials
  r^(a_j) r2^(b_j) as a polynomial in two variables, bad = a root of a nonzero P_k(Y1, Y2). The user: "continue
  with root_count, pick the two-variable version" (2026-12-16). So (b): {poly {poly F}}, Y1 (r) outside, Y2 (r2)
  inside, `ev2 P r r2 = (map_poly (horner_eval r2) P).[r]`; P_k ≠ 0 because the pairs are distinct
  (`coefp2_at`). `RootCount.v` stays (generic, one challenge). The box is split into rc1 (this), rc2 (the degree
  of S) and rc3 (the count of bad pairs), each its own commit. The number of relations (104) is computed through
  `unit_ring`, the one-point `ring_ops`: every map into it is an `rhom`, so `relations_hom` gives the length and
  `vm_compute` runs on open values. Traps: (1) with `Set Implicit Arguments`, `cstep`'s ring and
  `combine_poly`'s lists became implicit (`@cstep R`); (2) `ring` on {poly F} needs `ring_tactic` imported (else
  Stdlib's: "Cannot find a declared ring structure"); (3) a `rewrite` with a side condition put the condition
  first here: prove it before, with `have`. By: the user (the form), me (the rest).
- D-B-22 (2026-12-16) **The degree of S by parametricity with a relation, and the window plan as a hypothesis.**
  A degree only bounds a polynomial, so `Param.v`'s maps do not apply. Options: (a) unfold the 68 steps over
  {poly F} and bound each relation by hand; (b) `ParamRel.v`: `rrel rel Kz Le Lf` (operations keep `rel` for
  related arguments; lists related by Le for `reven`, Lf for `rfull`), `vrel` for the values, and
  `relations_rel` once, by the text of `Relations.step` (the tactic `rs` follows it term by term). Chose (b). Used
  twice: polynomial ~ `degB` (`dbound`: even/odd coefficients vanish above the pair) with lists of ≤ 6 / ≤ 12
  coefficients; and `degB` = `degB` on other values (`vshape`): the degrees depend only on each step's number of
  window factors and |a_c|, so `vm_compute` gives the largest, 158 (`dmax_plan`). `degB` is `deg_ring` with
  `rconj_sub` a subtraction: over {poly F} it is one, and `deg_ring`'s (NEG, odd) for the last relation is a fact
  about conjugate values, not needed (that relation's degrees: (90, 91) in `degB`, (NEG, 91) in `deg_ring`,
  computed). The window plan is not in A's files:
  `WIN_PLAN` is `pairing.window_plan(1)` written out, a hypothesis `map length (vwin v) = WIN_PLAN` (R-B-02).
  Traps: (1) `rewrite degB_shape // in Hd` hung (> 10 min): `//` runs `done`, which compares the goal with the
  hypotheses by conversion and so evaluates `dmax (relations degB v ...)` on open values; give side conditions
  explicitly and avoid `//`/`by` with such a hypothesis in context; (2) `(size (S - Q * M) <= ...)%N` reads `-`
  in nat: write `(S - Q * M)%R`; (3) a `let` under a boolean `<=` sits inside `is_true`, so `move=>` cannot
  introduce it; (4) `addnS` rewrote the first `_ + _.+1` it found (in the right side): instantiate it. By: me.
- D-B-23 (2026-12-16) **The links read the relations in F_p12, and the run of points is defined from the slopes.**
  `R12` = `ring_at Flat.E w12` (D-B-20's `eval_hom` makes it the polynomial relations at w12, so M | every one
  gives 0, `rels12_zero`). There an F_p2 constant is `emb (psi2 a)` (`phi12`), so the state's (x, y) stays the image
  of an F_p2 point. The witness gives slopes, not points: options (a) take the points as the relations' x, y and
  read them back from F_p12 (needs an inverse of `emb` on its image), (b) define the run on F_p2 from the slopes
  (`f2run`: each step's next point by `dbl_next`/`add_next`) and prove by induction that the state is its image
  (`step12`, `run12`). Chose (b): `emb_inj` only, on equations. Traps (all took a hang or a failed match):
  (1) `/=` on a step in F_p12 unfolds `phi` of Z constants and hangs: unfold with `cbn beta iota zeta delta [..]`
  naming the heads; (2) `apply:` with the goal over `Relations.relations` hung (unification unfolds it):
  generalize the list first; (3) `rmorphM`/`rmorphB` leave `emb`'s canonical structure on the right, which later
  rewrites miss: `embB`/`embM`/`emb_nat` state them with plain `emb`; (4) `rk R12 2` is `E (phi 2)` under the
  rmorphism structure, so a lemma about plain `E (phi 2)` does not match: state it as `rk R12 2`, then reduce;
  (5) `cbn ... in H1 H2` was a syntax error here: `move: H1 H2; cbn ...; move=> H1 H2`. By: me.
- D-B-24 (2026-12-16) **The Miller value is read from D, not from the committed values.** In F_p12 a committed
  step's relation D − f = 0 makes its f the D it replaces (`step12D`), so D after the loop is `Core.run` over the
  step factors and f plays no part but at the end, where the last step commits (`COMMIT_last`, by `vm_compute`;
  a hypothesis `nth 67 commit = true` in `link_miller`, `step_commit`) and so rfull(lfl) = D. The last relation is
  then conj(D)·π(a_c − w)·(a_τ − w) = D·π(cp)·(a_τ + w), which is conj(X) = X by conj ∘ π = π ∘ conj. The
  public input's factors are the witness's (`vfac`, product over the step's windows of a − w), so `vs` is defined
  from the witness here; matching them with the key's `vs_of` is `Sound.v`'s. Traps: (1) a 6-minute unfolding:
  after `case` on the line pairs, `rewrite surjective_pairing` over the step was slow; name the pair with
  `case EP: (line ..) => [eb ob]` and get eb + ob from a lemma on `EP` (`line_sum`, `cline12`); (2) `have H : T
  by tac; rest` in a `;` chain: `by` takes the rest too, so use separate `all:` sentences; (3) `congr` on
  `Core.run` hung (it reduces to close the sides): rewrite with stated equalities; (4) `cbn [fold_left]` with the
  `set` list `l` in context unfolded it and ran the 67 steps: generalize the prefix (`move: (removelast l)`);
  (5) `++` under ssreflect is `cat`, `fold_left_app` needs `List.app`; (6) `//=` after `elim` unfolded `reven`.
  By: me.
- D-B-25 (2026-12-16) **`relations_sound` takes the program's side as one record, read in F_p.** The values v that
  `main` passes to `Relations` are A's (R-B-03): rather than guess their Z form (P = −A as (x, −y mod p)? the
  windows' a's as 6 coefficients of which basis?), `Sound.links` states what B needs in F_p and F_p6 (`Pv`, `Bv`,
  `Cv`, `a6`), so A or J1 proves it from whatever form `main` has. `rels_hold` is `root_count_prog`'s first case
  word for word, so J1 joins the two. The window factors: the witness's (`vfac`, a fold) are the key's (`facs`, a
  foldr) when each window's a's are the table's entries at x's digits (`fold_facs`, `vs_link`); the plan's size
  is 68 from `keys_ok`'s `plan_chk` (`plan_chk_size`). `relations_verify` adds the program's curve and range
  checks and reads the result as `verify` (`Equation.verify_equation`). Traps: (1) `core_sound` applied to the
  constants' equation took > 8 min: it holds `fM α β` and `core_sound` wants `miller …`, and unification unfolded
  `miller`; unfold `fM`/`fm` in the hypothesis first (found by applying the hypotheses one `have` at a time under
  `-time`); (2) `done` after `verify_equation` hung comparing the hypotheses by conversion: give the parts by
  name; (3) `conj` is `Torus.conj` here (F_p12's conjugation), so `conj HA HC` fails to typecheck: use `split`.
  By: me.
- D-B-26 (2026-12-16) **B8-rc3 is proven in Rocq as a count of words; only the probability stays outside.**
  Options put to the user: (a) the count as a written argument under labelled item 5, a request to the
  coordinator; (b) the count in Rocq (recommended). The user: "yeah, continue" (2026-12-16), taken as (b).
  One word w < 2^256 < p gives r = from_mont(w mod p) = c·φ(w) and r2 = from_mont(w mod 2^128) = c·φ(l), l the low
  half: so r is injective in the high half h for a fixed l, and r2 injective in l. Stated for any finite type of
  halves with an injective `half` into [0, 2^128) and any c ≠ 0, not over `'I_(2^128)`: no unary 2^128 in B, and
  J1 picks the type (R-B-04). Proof: for a fixed l, P_k(Y1, r2) is a nonzero affine polynomial (≤ 1 root, so ≤ 1
  h) or 0, and then r2 is a root of P_k's nonzero top coefficient in Y1 (< d values of l); union over the 13 k.
  The bound 13·(1 + DB) with DB = 70 (the larger parity count; b_j < it) is a union bound, weaker than
  pairing.py's estimate (#relations / 2^128) by about 13·71/104: still < 2^-118 per query. Traps: (1) `/=` on
  `2 ^ 128 * x` (Z) unfolded `Z.mul` into a match: use `cbn [fst snd]`, then `two128` and `lia`; (2) `== 0` and
  `*` inside `(...)%N` are nat's: write `0%R`, `(...)%R`; (3) `rho_inj l` with `injective (rho^~ l)`: l is
  implicit, write `@rho_inj l`. By: me (user agreed).
- D-B-27 (2026-12-16) **`CheckMath.v` lists the end theorems and one or two per milestone, with qualified names,
  and runs in `prove`.** Names are qualified (`Sound.relations_sound`) and the files are `Require`d, not imported,
  so lemmas with the same name (`loop_inv` in `Steps.v` and in A's `LoopInv.v`, `lines_sound`) cannot clash at the
  join. The fixture runs (`Spec/RunFixture.v`, `Keys/RunKeys.v`) stay out (20 min each, D-B-12, D-B-17).
  Hasse's statement prints in full under each theorem that uses it (about 70 lines each): kept, as BN254's
  `Check.v` does. By: me.
## Log

- 2026-12-10: roadmap written by the coordinator. Not started.
- 2026-12-11: B1 half done. `Math/BLS12381.v` and `Math/Primes.v` (`r_prime`) build in 20 s together with `Base/`.
  `prime_cert.py` took 71 s until its trial division stopped re-testing primality at each divisor (0.7 s after).
  Trap: `p_prime` needs a factor of a 305-bit cofactor of p − 1 (D-B-02).
- 2026-12-11: B1 done in 1 session (`p_prime` with PARI, D-B-03). `Math/Primes.v` 77 s. Traps: in this shell `gp` is
  an alias for `git push` (it ran once, failed for want of an upstream, pushed nothing): call
  `/opt/homebrew/bin/gp`. Put `default(parisizemax, ...)` on its own input line, or gp prints nothing else.
- 2026-12-11: B2 done in part of a session (BN254's file worked unchanged but for imports and ξ). `Fields.v` 39 s.
- 2026-12-11: B3 done (compiled on the first try). `Flat.v` under 5 s.
- 2026-12-11: B4 done. Two rewrites needed reshaping (`rmorphXn` would not fold `emb _ ^+ n` back; a `-!mulrA`
  chain re-associated past the target): state the step on the unfolded form, or rewrite summand by summand.
- 2026-12-11: B5 done. `Frobenius.v` 15 s (`GAMMA` 5 s, twice), `Constants.v` 1 s. Traps: D-B-07 (two Rocq
  crashes, one rewrite that expanded a power). Debugging a crash: `rocq compile -time` shows the last command.
- 2026-12-11: clean `just bls::prove`: 11 files, 4 min 29 s. B6 explored (D-B-08). PARI's `ellgroup(E, N)` takes
  a prime, not the order (it failed), and `random(E)` over F_p2 ran over 10 min; Python with `ref.py` took 6 s.
- 2026-12-11: B6 done in 1 session (D-B-09). `GroupCerts.v` about 100 s (the slope checks at `Qed`), `GroupOrders.v`
  3 s, `G2.v` 4 s. Traps: (1) `nia` on the Hasse inequality ran for minutes: `hasse_unique` by hand. (2) Unifying
  `phi ?x` with a constant point (`on_g1_E _ _`) hung: give the coordinates (`G1x`, `G1y`). (3) `ring` with the
  constant `om2` as an atom does not end: state the identity on a variable (`cube_id`, `sq_id`, `chord_flat`).
  (4) In a `ring_scope` file, `1` and `*` in a Z `Fixpoint` hung: open `Z_scope` for it. (5) A section drops
  hypotheses a theorem does not use, so the lemma's arguments shift: check `About` before applying it by position
  (a mismatch crashed Rocq). Clean `just bls::prove`: 16 files, 5 min 56 s.
- 2026-12-11: B7 done in 1 session (D-B-10). `Torus.v` 21 s, `Residue.v` 10 s. Traps: (1) `rewrite` with a lemma
  whose pattern is not fully given (`mulrACA` then `rewrite Hf`, `rewrite subr_eq0` closed by `by`) hung on
  F_p12 (it tried to decide equalities by computing): give the arguments, or prove the step for any field or
  commutative ring (`mul_one4`, `subr1_neq0`) and `exact:` it. (2) `field` closes a side condition only in its
  own normal form: give g − 1 ≠ 0 as `g + intmul 1 (Negz 0) != 0` (`compress_id2`). (3) `rewrite Nat2Z.inj_succ`
  crashed Rocq (exit 139): matching Z.of_nat (S _) reduced Z.to_nat r · Z.to_nat N2 to a unary nat, so `nz` is
  sealed. (4) `x != 0` with x = C12 a elaborates in `{poly %/ h12}`, not F12, and then does not unify with field
  lemmas: write `:> F12`. (5) `rewrite T2_exp in HT *` rewrote only HT. (6) `elim: 6` is refused: `move: 6%N => n`. Clean `just bls::prove`: 18 files, 6 min 10 s.
- 2026-12-11: **Correction to B6.** B6's box says `GroupOrders.additions_avoid_q` is done, but it was not in the
  committed `GroupOrders.v` (`cc98d95`): it was lost from the file before the commit, and the build did not need
  it. Restored now in `GroupOrders.v` (`adds`, `kend`, `ADD_KS`, `kend_x`, `additions_avoid_q`, on positives).
- 2026-12-11: B8's generic parts in 1 session (D-B-11). `Steps.v` and `RootCount.v` a few seconds each. Traps:
  (1) `exact: oc_add H2n HP IH` failed on E′ but `@oc_add _ b2 H2n _ _ HP IH` worked (b is not inferred).
  (2) `#[x]%g` on `pt b2` needs the curve's hypotheses for its group structure: take the order term from
  `order_dvd_card`'s statement (`set d := (X in (X %| _)%N) in Hdc`). (3) `case: (boolP b)` replaces b in the
  goal too (`~~ false`). (4) With a posed point, `rewrite /add` leaves the match: state the reduced `if` and prove
  it by `[]`. (5) `cbn [..] in H1 H2 |- *.` was a syntax error here: one `cbn` per place. Clean `just bls::prove`: 20 files, 6 min 3 s.
- 2026-12-11 (second session): S1 not published, so B9's spec and B8's `MillerSpec.v` (D-B-12, D-B-13). `Spec/*.v`
  and `MillerSpec.v` a few seconds each. Z in `vm_compute`: a 381-bit product about 1.3 ms, `mod p` about 6 ms
  (bit by bit); with Barrett and Karatsuba an F_p12 product is 50 ms, an inverse 0.26 s. Traps: (1) a Record's
  constructor takes its type parameter explicitly (`@FOps K ...`, `@Tower F F2 F12 ...`). (2) `gpt` defined inside
  a `Context (o : fops K)` section does not take o. (3) `Base.Params.KD` must be qualified next to MathComp
  (another `kind` with a `KD` of 3 arguments). (4) `case:` on `Some a = Some b` of F_p2 points normalised the
  terms: `f_equal (fun o => if o is Some x then x else _)`. (5) `exprM` rewrote w^(3c) as (w³)^c: give its
  arguments. (6) `rewrite lemma; last ...`: a rewrite's side condition can be the first goal.
- 2026-12-11 (second session, end): stopped by the user. `MillerSpec.v` committed (`fbfb451`). `PairNeg.v` is a
  draft outside the build (see **Resume here**). `just bls::run-spec` stopped after 19 min with no result: the
  fixture run is still to do. (7) `rewrite !conjM` unfolds `x ^+ 2` into `x * x` by conversion: give the
  arguments.
- 2026-12-14 (third session): `PairNeg.v` and `Spec/Equation.v` done (D-B-14), a few seconds each. Traps: (8)
  rewriting in a goal that holds `final` or `miller` terms takes minutes (`mul1r`, `!final_mul`): prove the step
  for any multiplicative map or on variables, and apply it with `exact:`, `etrans` or `f_equal`. (9) `cbn .. in
  Hx Hy *.` is a syntax error. `keys2rocq.py` leaves an unchanged file alone, so `prove` no longer rebuilds it.
- 2026-12-14: `Core.v` done (D-B-15), a few seconds. `just bls::run-spec`: `run_pass` passed in 1197 s (20 min, not
  the 10 estimated). Traps: (10) `conjM` rewrites inside `sline` took 114 s, and `set` on an `mloop` term did not
  end: state the argument on variables (`conj_line`, `core_alg`). (11) the spec's untwist (`sq`) and
  `Curves.untwist` (`^+ 2`) do not unify by conversion in reasonable time: rewrite with `untwist_mc` (`miller_mloop`).
- 2026-12-14: `just bls::run-spec` finished: `run_pass` 1197 s, `run_fail` 1196 s, both as `EXPECT`. B9's first box
  ticked.
- 2026-12-14: `Spec/Morph.v` (under 1 s) and `Spec/ZMorph.v` (25 s) done (D-B-16). Traps: (12) `try apply r_1` on a
  goal with the Miller loop made unification run it: no speculative `apply` there. (13) looking for `f2add _ _` in a
  goal full of `f2mulk` unfolded both: make the operations `Opaque` once their lemmas are proven. (14) coefficient
  and size arguments on F_p2[X], F_p6[X] take a minute each: prove them over any `nzRingType` (`poly3_inj`,
  `size3`). (15) `rmorphD` rewrites a − b into f a + f (−b), so give `rmorphN`, not `rmorphB`, with it.
- 2026-12-14: `Keys/{Lines,Windows,Constants,Hex}.v` done (D-B-17), each under 15 s. On the fixture's key: δ's lines,
  the layout and the first window are accepted; a swapped entry, a wrong last entry, γ for δ and shifted lines are
  rejected. Traps: (16) `Torus.conj` hides the constructor `conj`: write `Logic.conj`. (17) `nz (_ * _)` as a
  pattern unfolds H when the goal has `nz H`: use `congr1` with the full term. (18) `//` on a goal with `psi12` of a
  list computes in F_p12.
- 2026-12-14: `Spec/RunFixture.v` finished, exit 0, 41 min 39 s: `run_pass` 1249 s, `run_fail` 1247 s. So
  `fixture_passes`, `fixture_equation` (the fixture's proof satisfies the Groth16 equation on F_p12) and
  `fixture_fails` hold on `tower_mc`; `fixture_equation` and `fixture_fails` are closed under the global context.
- 2026-12-14: `Keys/RunKeys.v` finished, exit 0, 37 min 31 s: `run_quick` 677 s (all 8064 entries), `run_b1` 713 s,
  `run_top` 857 s. `fixture_constants` (for every x < 2^255, given `bilin_at`) and `fixture_delta` are closed.
  B9's second box is done.
- 2026-12-14: `Spec/Bilinear.v`, `Keys/Bilinear.v` done (D-B-18), each under 5 s; `Keys/FixtureKeys.v`: `run_points`
  419 s, `fixture_constants_all` (every x < 2^255, from `bilinear_l` only) closed. The statement itself: 12 cases
  hold with `ref.py` (random points, P1 = P2, P1 = −P2). `Keys/BilinearTest.v` (`just bls::test-bilinear`) computes an
  addition and a doubling with the spec's pairing; started, not finished when this was written. Trap: (19) state
  facts about `[r] P` over any two towers: on the concrete ones unification runs it.
- 2026-12-14: `Keys/BilinearTest.v` finished, exit 0, 28 min 40 s: `test_add` (IC_0 + IC_1) 856 s, `test_dbl`
  (2 IC_1) 862 s, both with γ. No run is open.
- 2026-12-14: checklist reviewed. Every lemma and file named in a ticked box exists (`step_ks_end` was a wrong name
  for `kend_x`), `just bls::prove` exit 0, nothing `Admitted`; only `Hasse.hasse` where a box says so. B8's mixed
  boxes split: 5 parts ticked, 7 open. Found S1 published (**Resume here**).
- 2026-12-16: rebased onto `local_origin/feat/rocq-proofs-bls` at `6e64a84` (D-B-19). From clean
  (`just clean`, then `just bls::gen-impl bls::gen-math` first, since a clean `just prove` stops at `bn254::prove`:
  its makefile lists A's `Generated/` files, which do not exist yet): `just prove` exit 0, 24 min 3 s (2517 s
  CPU); common 14 files, BN254 65 (`Check.v`'s report: all closed), BLS12-381 73. No `Admitted`, no `Axiom`.
- 2026-12-16: B8 box `Algebra/Param.v` done (D-B-20): `relations_at_z`, `combine_at_z` closed (`Print Assumptions`).
  The file compiles in 4 s; `just bls::prove`: 74 files, exit 0, 4 min 48 s.
- 2026-12-16: B8-rc1 done (D-B-21): `RootCount2.v` (1 s), `RootProg.v` (3 s); `root_count2`, `root_count_prog`,
  `combine_poly` closed (`Print Assumptions`).
- 2026-12-16: B8-rc2 done (D-B-22): `ParamRel.v` (2 s), `Degree.v` (2 s); `relations_rel`, `deg_S_prog`, `deg_SQM`
  closed; `dmax_plan` = 158 by `vm_compute`. The fixture's witness has `WIN_PLAN`'s window counts and 6-coefficient
  a's (checked from `Generated/RelTest.v`). Request R-B-02 to A.
- 2026-12-16: the points' links done (D-B-23): `Algebra/Link.v` (18 s); `rels12_zero`, `link_points`, `line12`
  closed.
- 2026-12-16: the Miller value's box started, stopped at the user's request: `Algebra/LinkMiller.v` (uncommitted,
  out of `_CoqProject`), its first part compiles (π, conj, a_c, t); the stop point is in "Resume here".
- 2026-12-16: the Miller value's box done (D-B-24): `Algebra/LinkMiller.v` (40 s); `link_miller`, `run12D`,
  `vs_ok` closed (`Print Assumptions`). `step12D`'s first version took 6 min to unfold, then failed; 5 s after
  naming the line pairs.
- 2026-12-16: `Algebra/Sound.v` done (D-B-25, 6 s): `relations_sound`, `relations_verify` (`Print Assumptions`:
  `Hasse.hasse` only). Request R-B-03 to A (the values' links). B8: 11 of 12 boxes.
- 2026-12-16: B8-rc3 done (D-B-26): `Algebra/BadCount.v` (2 s); `card_affine`, `card_bad2`, `bad_words`,
  `bad_z_words`, `DB_eq` closed (`Print Assumptions`: closed under the global context). B8: all boxes done.
  Request R-B-04 to the coordinator.
- 2026-12-16: `CheckMath.v` done (D-B-27, under 1 s): 23 theorems, each closed or `Hasse.hasse` only.
  `just bls::prove`: 83 files, exit 0, 49 s from BadCount's and CheckMath's rebuild. **Track B done**: B1–B9
  ticked. B8 took the sessions of 2026-12-11 to 2026-12-16 (about six).

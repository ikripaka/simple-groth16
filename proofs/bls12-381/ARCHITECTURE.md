# Architecture of the BLS12-381 proofs

What each file proves, how the parts fit, and where the constants are. Paths are relative to this folder.
For the plan and status, see [roadmap.md](helpers/roadmap.md); for the rules, [CLAUDE.md](helpers/CLAUDE.md).

## The argument

`main` does not compute a pairing. The prover gives hints (slopes, the Miller loop's values, a residue witness,
a quotient Q); `main` folds many small polynomial relations into one sum S with hashed challenges r, r2, and
checks one identity at a hashed point z: **S(z) = Q(z)·M(z)**, with M = w¹² − 2w⁶ + 2.

```text
 main accepts
   │  track A: main_impl                 theories/Main/Impl.v
   ▼
 S(z) = Q(z)·M(z); r, z are SHA-256 of the transcript;
 −A, B, C on their curves; x < r; x bound to the transaction
   │  track B: root_count_prog           theories/Algebra/RootProg.v
   ▼
 every relation is a multiple of M   ── or ──   (r, r2) or z is a bad challenge
   │  track B: relations_sound           theories/Algebra/Sound.v        (BadCount.v counts the bad hash words)
   ▼
 B ∈ G2 and e(A, B) = e(α, β)·e(L, γ)·e(C, δ)
   │  coordinator: main_sound            theories/Join/Sound.v
   ▼
 Groth16 Verify accepts (A, B, C) for x   ── or ──   (r, r2) or z is a bad challenge
   ▲
   │  coordinator (J4): contract_sound   theories/Join/Contract.v
 a spend whose program has the contract's CMR runs   ── or ──   it holds a SHA-256 collision with main
```

**Trusted:**

- Hasse's bound, the one axiom (`../common/theories/Math/Hasse.v`).
- Bilinearity on G1 × G2. It is a hypothesis in the statements, not an axiom (`Spec/Bilinear.v`).
- The probability that a challenge is bad, argued on paper from `BadCount.v`'s counts.
- `../common/tools/simpl2rocq.py`, which translates `main`'s Simplicity text into Rocq. The Python generator
  that wrote `main` is not trusted: every theorem is about `eval` of the translated text.
- For J4: the jets' CMRs copied from rust-simplicity 0.9.0 (`../common/theories/Simplicity/MerkleRoot.v`), and
  Rocq's primitive 63-bit integers, on which its SHA-256 runs, with Stdlib's two axioms specifying their
  equality (`Uint63Axioms.eqb_correct`, `eqb_refl`). That nobody finds a SHA-256 collision is not
  assumed: `contract_sound` names the collision as its last case. The CMR Rocq computes equals the contract's,
  which checks the translation of `main`'s whole text against rust-simplicity's parse of it.

**Not vacuous:** `Run/RunVerifier.v` (A2) runs `main_top`, the term `main_impl` and `contract_sound` are about, on
the fixture's two real spends: it accepts each on its own sighash and rejects the second on the first's. So the
hypotheses of the end theorems hold for a real spend of the contract.

## Track A: what the program computes

| File                                                                 | Proves                                                                                                                                                                      |
|----------------------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `Base/Params.v`                                                      | Shared and frozen. x, p, r, F_p2 on Z pairs, ξ, b′, the Frobenius and ψ constants, the loop's 68 steps.                                                                     |
| `Base/Zp.v`                                                          | `ring` for equality mod p on Z: `../common/theories/Cert/ZpRing.v`'s, for any p (G5), with this p.                                                                          |
| `Base/OnCurve.v`                                                     | The curve equations E: y² = x³ + 4, E′: y² = x³ + 4ξ, on integers mod p.                                                                                                    |
| `Arith/Constants.v`                                                  | The constants of two-word Montgomery arithmetic on the secp256k1 jets, each checked by a lemma.                                                                             |
| `Arith/Montgomery.v`                                                 | The two-step CRT–Montgomery reduction is exact, and the fold keeps the residue.                                                                                             |
| `Arith/Blocks.v`, `Arith/Dot.v`                                      | `fp.py`'s blocks (`Fp.dot`, `Fp.lin`, the 2^384 checks) compute the right value in F_p.                                                                                     |
| `Cert/IR.v`                                                          | A block IR and a checker for it, proven sound (`acheck`). It gives each element's word bounds and value, so large terms are proven by running it.                           |
| `Functions/StepD.v`, `StepDG.v`, `StepA.v`                           | The doubling and addition steps: their outputs as polynomials in their inputs, for any input.                                                                               |
| `Functions/QChunk.v`                                                 | Horner's rule on 8 coefficients of Q.                                                                                                                                       |
| `Functions/Eval.v`                                                   | a(z) − z, a window factor.                                                                                                                                                  |
| `Functions/Words.v`                                                  | Bits and digits of a word, for the table lookups.                                                                                                                           |
| `Functions/Tighten.v`                                                | A run that passes the 2^384 checks gives the input's tighter bounds.                                                                                                        |
| `Pairing/Relations.v`                                                | **The interface between the tracks.** The loop's relations and their combination over any ring (`relations`, `combine_rels`).                                               |
| `Pairing/Bridge.v`                                                   | The step functions are steps of `relations`' loop.                                                                                                                          |
| `Pairing/Bounds.v`                                                   | The generator's word bounds; the loop state's bounds `B_STATE` are a fixed point.                                                                                           |
| `Main/Setup.v`, `SetupChecks.v`, `SetupEnd.v`, `Start.v`             | The setup. On-curve checks of −A, B, C, the END values and τ, and the loop's start state (`setup_spec`, `main_start_ok`, `main_end`).                                       |
| `Main/Steps.v`, `Loop.v`, `Bodies.v`                                 | The loop as a list of 68 steps, rebuilt from the program's text, and the shared step bodies.                                                                                |
| `Main/StepOk.v`, `LoopInv.v`                                         | Each step keeps the loop invariant.                                                                                                                                         |
| `Main/Windows.v`, `WinStep.v`, `WinProd.v`, `WinVal.v`, `WinSteps.v` | The steps with windows: the table entries at the input's digits give the factor g_D.                                                                                        |
| `Main/WinLoop.v`, `Values.v`                                         | The whole loop (`main_loop_ok`); the witness's values and the line constants in the program (`LINES`).                                                                      |
| `Main/Horner.v`                                                      | The loop's running sums are `combine_rels`' sums.                                                                                                                           |
| `Main/Final.v`, `FinalMain.v`                                        | The final: S(z) = Q(z)·M(z) and the two hashes (`main_final_ok`).                                                                                                           |
| `Main/Range.v`                                                       | x < r (`lt_const_spec`, from `../common/theories/Cert/LtConst.v`, G5), and every input element is below 2^384 (`main_range`, `main_elems_low`).                             |
| `Main/Impl.v`                                                        | **`main_impl`**, the end of track A. Also the binding X = SHA-256(sighash ‖ e) with the top 3 bits cleared (`main_bind_spec`) and the padding's independence (`pad_indep`). |
| `Examples/FpMulCorrect.v`                                            | The A4 pilot: one field product, proven end to end.                                                                                                                         |
| `Tests/*.v`                                                          | Differential tests: the relations and blocks against the fixture's values.                                                                                                  |
| `Run/RunVerifier.v`                                                  | `main_top` accepts the fixture's spend and the `_other_sighash` spend, each on its own sighash, and rejects the latter on the fixture's (`fixture_accepted`, `other_accepted`, `other_rejected`; `vm_compute`, 8 min, 2.7 GB; outside `prove`: `just bls::prove-run`). |
| `CheckImpl.v`                                                        | `Print Assumptions` for 53 track A theorems.                                                                                                                                |

## Track B: why those facts give the pairing equation

| File                                                | Proves                                                                                     |
|-----------------------------------------------------|--------------------------------------------------------------------------------------------|
| `Math/BLS12381.v`                                   | The integers derived from x: h₁, Λ, h.                                                     |
| `Math/Primes.v`, `CofactorPrimes.v`                 | p, r and the cofactors' factors are prime, by certificates (`p_prime`, `r_prime`).         |
| `Math/Fields.v`                                     | The tower F_p ⊂ F_p2 ⊂ F_p6 ⊂ F_p12 in MathComp, with the maps `phi`, `psi2`.              |
| `Math/Flat.v`                                       | F_p12 written as F_p[w]/M.                                                                 |
| `Math/Constants.v`                                  | 2 and 4 are not 0 in F_p and F_p2; the field constants the relations use.                  |
| `Math/Curves.v`, `Lines.v`                          | E, E′ (M-type twist), the untwist, the Miller lines.                                       |
| `Math/Frobenius.v`                                  | π on F_p12 and ψ on E′.                                                                    |
| `Math/GroupOrders.v`                                | #E(F_p) = h₁·r, from Hasse (`card_E`).                                                     |
| `Math/G2.v`                                         | ψ(Q) = [x]Q implies [r]Q = O, the G2 check (`g2_member`).                                  |
| `Math/GroupData.v`, `GroupCerts.v`                  | The certificates for points and orders, and their checks.                                  |
| `Algebra/Torus.v`, `Residue.v`                      | The torus compression and the residue witness, which replace the final exponentiation.     |
| `Algebra/Param.v`, `ParamRel.v`                     | The relations at z are the polynomial relations evaluated at z.                            |
| `Algebra/RootCount.v`, `RootCount2.v`, `RootProg.v` | One identity at random points gives each relation, or a bad challenge (`root_count_prog`). |
| `Algebra/Degree.v`                                  | deg(S − Q·M) ≤ 158 (`deg_SQM`).                                                            |
| `Algebra/BadCount.v`                                | How many hash words give a bad (r, r2) or z (`bad_words`, `bad_z_words`).                  |
| `Algebra/Steps.v`                                   | The loop's steps are E′'s group law; its end puts B in G2.                                 |
| `Algebra/MillerSpec.v`                              | The product of the program's scaled lines is the spec's Miller loop.                       |
| `Algebra/Link.v`, `LinkMiller.v`                    | The relations read in F_p12 give the run's points and the Miller value.                    |
| `Algebra/Core.v`                                    | The relations' end gives the pairing product (`core_sound`).                               |
| `Algebra/PairNeg.v`                                 | e(−P, Q) = e(P, Q)⁻¹.                                                                      |
| `Algebra/Sound.v`                                   | **`relations_sound`**, the end of track B.                                                 |
| `Spec/BLS12381.v`, `Groth16.v`                      | The textbook optimal ate pairing and Groth16 Verify, with nothing from the program.        |
| `Spec/Equation.v`                                   | Verify accepts iff the curve checks and the pairing equation hold (`verify_equation`).     |
| `Spec/Instance.v`, `ZInst.v`, `Morph.v`, `ZMorph.v` | The spec on MathComp's fields equals the spec on Z, which can be run.                      |
| `Spec/RunFixture.v`                                 | The spec run on the fixture.                                                               |
| `Spec/Bilinear.v`                                   | The statement of bilinearity (the hypothesis).                                             |
| `Keys/Constants.v`                                  | `keys_ok`, a checker of the key's constants on Z, and `keys_sound` (also `delta_sound`).   |
| `Keys/Lines.v`                                      | δ's line constants are a valid run of the loop.                                            |
| `Keys/Windows.v`                                    | The window tables give the public input's term.                                            |
| `Keys/Bilinear.v`                                   | The key's instance of bilinearity, from the general statement.                             |
| `Keys/Hex.v`                                        | Big tables as hexadecimal digits, so they compile.                                         |
| `Keys/RunKeys.v`, `FixtureKeys.v`, `BilinearTest.v` | Run on the fixture's key, outside `prove`.                                                 |
| `CheckMath.v`                                       | `Print Assumptions` for 23 track B theorems: closed, or Hasse only.                        |

## The join

| File               | Proves                                                                                             |
|--------------------|----------------------------------------------------------------------------------------------------|
| `Join/Consts.v`    | `main`'s tables and lines are the key's constants, for every input (`prog_links`).                 |
| `Join/Impl2Math.v` | Track A's facts on Z read in F_p: curves, the identity at z, the challenges as hash words.         |
| `Join/Sound.v`     | **`main_sound`**, the end theorem: `main_impl`, `root_count_prog` and `relations_verify` composed. |
| `Join/Fixture.v`   | `main_sound` for the fixture's key, outside `prove` (`just bls::check-join`).                      |
| `Join/CmrMain.v`   | `main`'s sig_all_hash node, its witness names once, its CMR = the contract's (`main_cmr`, 3 min).  |
| `Join/Contract.v`  | **`contract_sound`**: a spend of the contract's CMR that runs ⇒ `main_sound`'s conclusion, or a collision. |
| `Check.v`          | `Print Assumptions main_sound`: Hasse only; `contract_sound`: also Rocq's primitive integers and their `eqb` axioms. |

## Constants

A constant written as a literal is checked by a lemma against its definition, so a wrong digit breaks the
build.

| Constants                                                                                                             | File                                              | Checked by                                                                                                                             |
|-----------------------------------------------------------------------------------------------------------------------|---------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------|
| x = −0xd201000000010000, \|x\|; p (381 bits); r (255 bits)                                                            | `Base/Params.v`                                   | `p_of_x`: p = (x−1)²·r/3 + x; `r_of_x`: r = x⁴ − x² + 1; `p_bits`, `r_bits`, `p_mod4`, `p_mod6`; `Math/Primes.v`: `p_prime`, `r_prime` |
| ξ = 1 + u; b′ = 4ξ; γ₁,₂, γ₁,₃; `PSI_X`, `PSI_Y`; `FROB_W`                                                            | `Base/Params.v`                                   | `twist_b_xi`, `frob1_2_def`, `frob1_3_def`, `psi_x_inv`, `psi_y_inv`                                                                   |
| `ATE_BITS` (the bits of \|x\|), `STEPS` (63 doublings, 5 additions)                                                   | `Base/Params.v`                                   | `ate_bits_ok`, `steps_count`                                                                                                           |
| p_s = 2²⁵⁶ − 2³² − 977 (= ρ), n_s                                                                                     | `../common/theories/Simplicity/Jets.v`            | the jets' moduli                                                                                                                       |
| q = Q0 + Q1·ρ; C1 = −q⁻¹ mod ρ; C3; R⁻¹ (R = ρ²); K128; the fold table; FOLD0, FOLD1                                  | `Arith/Constants.v`                               | `q_eq` (q = p), `q_split`, `C1_spec`, `C3_spec`, `R_inv_spec`, `fold_table_ok`, bounds lemmas                                          |
| Word bounds: TOP, `folded`, KB, GB, R2B, RAW, `B_STATE`                                                               | `Pairing/Bounds.v`                                | `B_STATE` is a fixed point of the steps                                                                                                |
| h₁ = (x−1)²/3, Λ = p − x, h = (p¹²−1)/r                                                                               | `Math/BLS12381.v`                                 | computation on Z                                                                                                                       |
| N2 = (p⁶+1)/r; the Bezout pair LINV, KB                                                                               | `Algebra/Residue.v`                               | `bezout`, `lambda_gcd`                                                                                                                 |
| M = w¹² − 2w⁶ + 2; u = w⁶ − 1                                                                                         | `Math/Flat.v`                                     | `quad_id`, `lin_id` (`ring`)                                                                                                           |
| G1's generator; points of order r and q403 on E′                                                                      | `Math/GroupData.v` (generated)                    | `Math/GroupCerts.v`                                                                                                                    |
| DB = 70; size M = 13                                                                                                  | `Algebra/BadCount.v`, `Math/Flat.v`               | `DB_eq`, `size_M` (`vm_compute`)                                                                                                       |
| The verifying key of `../../examples/multiplier_bls12381`: α, β, γ, δ, IC₀, IC₁, δ's lines, the window and end tables | `theories/Generated/KeysFixture.v`, `KeysConst.v` | `Keys/Constants.v`: `keys_ok`, `keys_sound`; run on the fixture by `just bls::check-keys` (`Keys/RunKeys.v`, outside `prove`)          |
| The key as the program has it: δ's lines in each step (`LINES`), the table entries, `WIN_COUNTS`                      | `Main/Values.v`, `Main/Impl.v`                    | read off `main`'s text; equal to the checked key by `Join/Consts.v`, run in `Join/Fixture.v`                                           |
| `main.simpl`'s SHA-256, `3ed229c8…893d`; the shared functions' text's SHA-256                                         | `justfile` (`main_sha256`, `functions_sha256`)    | `gen-impl` stops if the generator wrote another program                                                                                |
| The contract's CMR, `cb740253…8427` (rust-simplicity 0.9.0's `deploy compile`)                                      | `Join/CmrMain.v` (`contract_cmr`)                 | `main_cmr`: the CMR Rocq computes from `main_top`'s text is this one                                                                   |

## Generated files and tools

`theories/Generated/` is git-ignored and rebuilt by `just bls::gen-impl` (track A) and `just bls::gen-math`
(track B); `KeysConst.v` only by `just bls::check-keys`. `gen-impl` first runs `just bls::main`, which writes
`main.simpl` into `../../build/proofs/bls12-381/` with `../../tools/groth16_snarkjs.py program`
(`groth/bls12_381/verifier.py`'s `Groth16.compile`). This folder has its own `_CoqProject`, with nothing from
`../groth16-bn254/`.

| Tool                                         | Writes                                                                                                                     |
|----------------------------------------------|----------------------------------------------------------------------------------------------------------------------------|
| `../common/tools/simpl2rocq.py`              | `main`'s text and its parts: `Main.v`, `MainSetup.v`, `MainLoop.v`, `MainFinal.v`, `MainRange.v`, `Functions.v`, `Cores.v` |
| `tools/top2rocq.py`                          | `MainTop.v`: `main` with its four parts as the proven constants                                                            |
| `tools/loop2rocq.py`                         | `MainSteps.v`: the loop's 68 steps as a list                                                                               |
| `tools/ir2rocq.py`                           | `IR*.v`: the block IR of the functions, the loop's own bodies, the setup and the final                                     |
| `tools/cores.py`, `tools/fp_mul.py`          | the reduction's fixed parts and the A4 pilot, as programs                                                                  |
| `tools/rel2rocq.py`                          | `RelTest.v`: the fixture's relations, for `Tests/RelationsTest.v`                                                          |
| `tools/prime_cert.py`, `tools/group_data.py` | `Math/Primes.v`, `CofactorPrimes.v`, `GroupData.v` (committed)                                                             |
| `tools/keys2rocq.py`                         | `KeysFixture.v` (the fixture's key and proofs), `KeysConst.v` (the key's constants as `main` has them)                     |
| `../../tools/groth16_snarkjs.py witness`, then `tools/wit2rocq.py` | `Witness.v`, `WitnessOther.v`: the two spends' witness values by name, for `Run/RunVerifier.v` (A2)       |

# BLS12-381 proofs (the previous README)

This was `bls12-381/README.md` until 2026-12-21, written along the two-track plan; the current summary and how to
run the proofs are in [../README.md](../README.md). Paths below are relative to `bls12-381/`.

Proofs about simple-groth16's BLS12-381 Groth16 verifier `main` (`groth/bls12_381/`: `verifier.py`, `pairing.py`),
for the key in `examples/multiplier_bls12381` (one public input, bound to the spending transaction). fflonk
(`fflonk.py`, `msm.py`) comes later. Logical root `BLS12381`; nothing here may be imported by `common/`.
How the parts fit, file by file: [ARCHITECTURE.md](../ARCHITECTURE.md).

## What is proven

The end theorem is `main_sound` (`theories/Join/Sound.v`): if `main` accepts a witness, then the public input X is
bound to the transaction (X = SHA-256(sighash ‖ e) mod 2^253), the challenges r and z are SHA-256 of the
transcript, and either Groth16 Verify accepts the proof (A, B, C) that `main` read, for X (A and C on E, B on E′ and
in G2, X < r, e(A, B) = e(α, β)·e(L, γ)·e(C, δ)), or a challenge was bad: (r, r2) in a set of at most
13·71·2^128 words, or z a root of a nonzero polynomial of size at most 164. Its hypotheses: bilinearity of the
pairing (`bilinear_l`), and a key whose constants pass track B's checker and are `main`'s (for the fixture's key
these are computations: `Join/Fixture.v`'s `main_sound_fixture`, `just bls::check-join`). `Check.v`'s
`Print Assumptions main_sound` lists one axiom, `Common.Math.Hasse.hasse`.

J4 ties it to the chain: `contract_sound` (`theories/Join/Contract.v`). The contract commits to `main`'s CMR,
`cb740253…8427`, and Rocq computes the same CMR from `main`'s text (`Join/CmrMain.v`'s `main_cmr`). If a spend's
program has that CMR and runs on the transaction, then `main_sound`'s conclusion holds for the witness values the
spend carries (read by name: each of `main`'s 80 witness names occurs once in its tree), whatever the spend pruned;
or the spend's program and `main` hold two nodes at the same place with different contents and equal CMRs, a
SHA-256 collision, which the theorem names (labelled axiom 4 is a case of the conclusion, not an axiom).
`Print Assumptions contract_sound` lists `Hasse.hasse`, Rocq's primitive 63-bit integers, which the CMR's
SHA-256 uses, and Stdlib's two axioms specifying their equality (`Uint63Axioms.eqb_correct`, `eqb_refl`).

| Steps | Theorem | Where | What it says |
| --- | --- | --- | --- |
| A1–A2 | the jets, `main` translated | `common/`, `Tests/` | the seven missing jets in the model; `main` runs in it |
| A3 | `Relations` | `Pairing/Relations.v` | the polynomial relations the program checks, over any ring |
| A4–A6 | two-word blocks, the checker | `Arith/`, `Cert/IR.v` | F_p in two words, Montgomery with R = ρ², checked block by block |
| A7–A8 | `main_loop_ok` | `Main/LoopInv.v` … `Main/Values.v` | the 68 steps keep the loop invariant |
| A9–A10 | `main_end`, `main_final_ok`, `main_range` | `Main/Setup*.v`, `Main/Final*.v`, `Main/Range.v` | setup, curve checks, S(z) ≡ Q(z)·M(z), X < r |
| A11 | `main_impl`, `main_bind_spec` | `Main/Impl.v` | acceptance ⇒ the facts at z, the binding, the hashes |
| B1–B3 | `p_prime`, `r_prime`; the tower, the flat form | `Math/` | the fields |
| B4–B6 | `psi_on`, `card_E`, `g2_member` | `Math/` | curves, ψ, group orders, G2 membership |
| B7–B8 | `residue`, `root_count_prog`, `relations_sound`, `bad_words` | `Algebra/` | relations ⇒ pairing equation, or a bad challenge |
| B9 | `verify_equation`, `keys_sound` | `Spec/`, `Keys/` | Groth16 Verify as a spec; the key's constants checked |
| J1 | `main_sound` | `Join/Impl2Math.v`, `Join/Sound.v` | A's facts read in F_p, composed with B's theorems |
| J2 | `prog_links` | `Join/Consts.v`, `Join/Fixture.v` | `main`'s tables and lines are the key's constants |
| J3 | the report | `Check.v` | `CheckImpl.v`, `CheckMath.v`, and `main_sound`'s assumptions |
| J4 | `cmr_prunes`, `spend_sound`, `main_cmr`, `contract_sound` | `common/`'s `Simplicity/MerkleRoot.v`, `Prune.v`; `Join/CmrMain.v`, `Join/Contract.v` | the CMR; a pruned spend runs `main`; the contract's CMR spends ⇒ `main_sound`'s conclusion, or a named collision |

## Layout

```text
bls12-381/
├── theories/
│   ├── Base/        p, r, x, F_p2 on Z; eqp; on_g1, on_g2 (shared, frozen at G0)
│   ├── Arith/ Cert/ Functions/ Pairing/ Main/ Tests/    track A: the program (CheckImpl.v)
│   ├── Math/ Algebra/ Spec/ Keys/                       track B: the math (CheckMath.v)
│   ├── Join/        the join: Consts.v, Impl2Math.v, Sound.v, CmrMain.v, Contract.v; Fixture.v (out of prove)
│   ├── Check.v      the report
│   └── Generated/   written by gen-impl and gen-math, not committed
├── tools/           the generators (track A's and B's)
├── _CoqProject      this part's own: roots BLS12381 and Common (../common), no BN254
└── justfile         main, translate, prove, prove-run, run-spec, check-keys, check-join, clean
```

## Prerequisites

The versions the proofs were checked with (2026-12-21, macOS on arm64):

| What | Version | Needed for |
| --- | --- | --- |
| Rocq (`rocq-core`) | 9.3.0 | the prover. 9.3 renamed ssreflect's `rewrite` to `rw`; `_CoqProject` silences the warning (D-G-15) |
| Rocq's standard library (`rocq-stdlib`) | 9.2.0 | `ZArith`, `Lia`, `List`, `String`, `Uint63`. 9.2 moved `FinFun` to `Lists/Finite.v` |
| MathComp (`rocq-mathcomp-ssreflect`, `-algebra`, `-field`) | 2.6.0 | the fields, polynomials and finite groups of track B and `common/Math/`, and the `ring`/`field` tactics (`ring_tactic`, `field_tactic`, part of MathComp's algebra since 2.6) |
| installed with MathComp | `rocq-elpi` 3.7.0, `rocq-hierarchy-builder` 1.10.4, `rocq-micromega-plugin` 1.1.2 | |
| OCaml | 4.14.2 (Rocq 9.3 needs 4.14 or later) | the switch's compiler |
| GNU Make | 4.3 or later (4.4.1 here) | Rocq's makefiles use grouped targets. macOS's `/usr/bin/make` is 3.81 and fails |
| `just` | 1.38.0 or later (1.58.0 here) | the recipes. The justfiles set `minimum-version := '1.38.0'` and use modules |
| Python | 3.10 or later (3.14.6 here), standard library only | the generator (`groth/`, `tools/groth16_snarkjs.py`) and the translators (`simpl2rocq.py`, `tools/*.py`) |
| `bash`, `sed`, `shasum` | the system's | the pins on `main.simpl` and `Functions.v` in `gen-impl` |

The libraries the proofs import (`bls12-381/theories/` and the `common/theories/` files they use), and the opam
package that provides each:

| opam package | Modules imported | Used in |
| --- | --- | --- |
| `rocq-stdlib` 9.2.0 | `ZArith`, `ZArithRing`, `Znumtheory`, `Zpow_facts`, `Wf_Z`, `PArith`, `BinNums`, `Lia`, `Ring`, `Ring_theory`, `Setoid`, `Morphisms`, `Bool`, `List`, `Permutation`, `Finite`, `String`, `Ascii`, `Hexadecimal`, `Uint63` | everywhere: the Simplicity model, track A, `common/Cert/`, the CMR (`Uint63`) |
| `rocq-mathcomp-boot` 2.6.0 | `ssreflect`, `ssrfun`, `ssrbool`, `eqtype`, `ssrnat`, `seq`, `path`, `div`, `choice`, `fintype`, `finfun`, `bigop`, `finset`, `prime` | track B (`Math/`, `Algebra/`, `Spec/`, `Keys/`), `Join/`, `common/Math/` |
| `rocq-mathcomp-algebra` 2.6.0 | `ssralg`, `ssrint`, `zmodp`, `finalg`, `poly`, `polydiv`, `qpoly`, `ring_tactic`, `field_tactic` | rings, polynomials, F_p as `'F_p`, the `ring` and `field` tactics |
| `rocq-mathcomp-field` 2.6.0 | `qfpoly`, `finfield` | the tower F_p2 / F_p6 / F_p12 as `{poly %/ p with mi}` (`Math/Fields.v`), finite fields |
| `rocq-mathcomp-finite-group` 2.6.0 | `fingroup` | the point groups (`common/Math/PointGroup.v`, `common/Math/GroupModel.v`), G2 in `Algebra/Steps.v`, `Algebra/Core.v`, `Spec/Bilinear.v` |
| `rocq-mathcomp-solvable` 2.6.0 | `cyclic` | cyclic groups (`common/Math/PointGroup.v`, `Algebra/Steps.v`) |
| `rocq-hierarchy-builder` 1.10.4 | `HB.structures` | structures declared with Hierarchy Builder (`Math/Curves.v`, `Math/Flat.v`, `Math/GroupOrders.v`, `Math/GroupCerts.v`, `common/Math/PointGroup.v`) |

`rocq-mathcomp-field` depends on all the MathComp packages above, and they pull in `rocq-hierarchy-builder`,
`rocq-elpi` and `rocq-micromega-plugin`. So `opam install rocq-core.9.3.0 rocq-stdlib.9.2.0
rocq-mathcomp-field.2.6.0` installs every library listed. The command below also names `rocq-mathcomp-ssreflect`
and `-algebra`, as the switch used here was installed (D-G-15). No other library is used: no CoqPrime,
fiat-crypto or Coq-interval.

Not needed for `just bls::prove`: the Rust harness (`tools/harness`). `gen-impl` passes a fixed `--pad`, so the
witness is made without running `hand`. The contract's CMR is pinned in [roadmap.md](roadmap.md), **Target**. Only
re-deriving it with rust-simplicity's `deploy compile` (8 min) needs the harness.

Memory: `just bls::prove-run` peaks at 12.5 GB, while it compiles `Generated/Main.v`.

To install the same versions with opam, into a new switch:

```sh
opam switch create rocq-9.3 ocaml-base-compiler.4.14.2
eval $(opam env --switch=rocq-9.3)
opam repo add coq-released https://coq.inria.fr/opam/released    # MathComp's packages
opam install rocq-core.9.3.0 rocq-stdlib.9.2.0 \
  rocq-mathcomp-ssreflect.2.6.0 rocq-mathcomp-algebra.2.6.0 rocq-mathcomp-field.2.6.0
brew install make just                                            # macOS
export PATH="/opt/homebrew/opt/make/libexec/gnubin:$PATH"         # so that `make` is GNU Make 4
```

The switch used here is older: `CP.2025.08.0~9.0~2025.08`, from the Rocq Platform 2025.08, upgraded to these
versions on 2026-12-11 (D-G-15). The commands above have not been re-run from scratch.

## How to run

From `proofs/`, after loading the Rocq switch (**Prerequisites** above, or CLAUDE.md step 1):

- `just bls::prove`: regenerates `main` and the generated files, builds the 127 files of this folder's `_CoqProject` (with the `common/` files it lists; nothing of
  BN254) and prints
  `CheckImpl.v`, `CheckMath.v` and `Check.v`. About 9 min from clean before J4, plus up to 3 min for `Join/CmrMain.v`; under a minute and a half when up to date.
- `just bls::check-join`: `main_sound` for the fixture's key; runs `check-keys` (track B's `Keys/RunKeys.v`,
  about 37 min) and `Join/Fixture.v` (about 8 min).
- `just bls::run-spec`, `just bls::test-bilinear`, `just bls::prove-run`: track B's and A's longer runs.

## What carries over

From `common/` (root `Common`), unchanged:

- the Simplicity model (`Simplicity/`), `Cert/Lift.v`, and the translators `simpl2rocq.py`, `wit2rocq.py`;
- `Simplicity/MerkleRoot.v`, `Simplicity/Prune.v` (since J4): CMRs, and a spend's program (pruned, with witness values);
- `Cert/ZpRing.v` (since G5): `ring` modulo any p, which `Base/Zp.v` instantiates with BLS12-381's p;
- `Cert/LtConst.v` (since G5): `lt_const_t`, `lt_const_spec` (x < r in `Main/Range.v`), `and1_t`, `or1_t`;
- `Math/Prime.v`: Pocklington certificates, for p (381 bits) and r (255 bits);
- `Math/Affine.v`, `Math/GroupLaw.v`, `Math/PointGroup.v`, `Math/Hasse.v`, `Math/GroupModel.v`: y^2 = x^3 + b over
  any field, as a group, with the slope-checked model for group-order certificates. BLS12-381's E has b = 4.

From `groth16-bn254/` as a pattern, not as code: the block IR and its checker (`Cert/IR.v`), the loop invariant
(`Main/LoopInv.v`), the relations over a ring (`Pairing/Relations.v`), the fields in MathComp (`Math/Fields.v`).

## What is new

| Area | BN254 | BLS12-381 | Source |
| --- | --- | --- | --- |
| F_p arithmetic | one word, `Arith/Blocks.v` | two words in base rho, Montgomery with R = rho^2, five products per term | `fp.py` |
| F_r | not needed by Groth16 | one word with less room (fflonk only) | `fr.py` |
| tower | u^2 = -1, v^3 = 9 + u | u^2 = -1, v^3 = 1 + u, w^2 = v | `ref.py` |
| flat F_p12 | w^12 - 18 w^6 + 82 | w^12 - 2 w^6 + 2 | `poly.py` |
| curves | b = 3, D-type twist | b = 4, b' = 4 (1 + u), M-type twist | `ref.py` |
| loop | 88 steps, NAF, Frobenius additions | 68 steps over \|x\| = 0xd201000000010000: 63 doublings, 5 additions, no Frobenius additions | `pairing.py` |
| loop value | the torus fraction N / D | D alone, twelve coefficients; conj(D) at the end only | `pairing.py` |
| G1, G2 orders | #E(F_p) = r | cofactors h1 = (x - 1)^2 / 3 and h2; G2 membership from the loop | `pairing.py`, `tests/test_bls_pairing.py` |
| residue witness | | LAMBDA = p - x, a multiple of r, prime to (p^6 + 1) / r | `ref.py`, `pairing.py` |

The plain-Python reference `groth/bls12_381/ref.py` is not cross-checked against py_ecc (its docstring names
`tests/test_bls12_381_ref.py`, which does not exist); `tests/test_bls_pairing.py` checks the curve facts numerically.

## The plan

[CLAUDE.md](../CLAUDE.md) (start here), [roadmap.md](roadmap.md) (the split, the merge, the join),
[roadmap-impl.md](roadmap-impl.md) (track A, the program) and [roadmap-math.md](roadmap-math.md) (track B, the math).

# BLS12-381 proofs

Machine-checked proofs, in Rocq, about simple-groth16's BLS12-381 Groth16 verifier: the Simplicity program `main`
that `groth/bls12_381/verifier.py` writes for the key in `examples/multiplier_bls12381` (one public input, bound to
the spending transaction). Rocq checks `main`'s own text, translated from the generated `main.simpl`; the Python
generator is not trusted.

File by file: [ARCHITECTURE.md](ARCHITECTURE.md). The development's plan, decisions and logs: [helpers/](helpers/).

## What is proven

**`main_sound`** (`theories/Join/Sound.v`). If `main` accepts a witness, then:

- the public input X is bound to the transaction: X = SHA-256(sighash ‖ e) with its top 3 bits cleared;
- the Fiat–Shamir challenges r and z are SHA-256 of the transcript;
- and either Groth16 Verify accepts the proof (A, B, C) for X: A and C are on E, B is on E′ and in G2, X < r, and
  e(A, B) = e(α, β)·e(L, γ)·e(C, δ);
- or a challenge was bad: (r, r2) is one of at most 13·71·2^128 hash words, or z is a root of a nonzero polynomial
  of size at most 164.

It holds for any key whose precomputed constants pass the key checker and are the ones written in `main`.

**`contract_sound`** (`theories/Join/Contract.v`). The contract commits to `main`'s CMR, `cb740253…8427`, and Rocq
computes the same CMR from `main`'s text (`Join/CmrMain.v`). So: if a spend's program has that CMR and runs on the
transaction, then `main_sound`'s conclusion holds for the witness values the spend carries, whatever the spend
pruned; or the spend contains a SHA-256 collision with `main`, which the theorem names.

**On the real example**, outside the main build:

- `main` accepts the fixture's two real spends, each on its own sighash, and rejects one on the other's
  (`Run/RunVerifier.v`), so the theorems' hypotheses hold for a real spend;
- the example key's constants pass the checker and are `main`'s (`Join/Fixture.v`, `main_sound_fixture`);
- the textbook Groth16 spec accepts the fixture's proof and rejects it with the other public input
  (`Spec/RunFixture.v`).

## What the proofs rest on

- One axiom: Hasse's bound on the number of points of an elliptic curve (`common/theories/Math/Hasse.v`).
- One hypothesis, stated in the theorems rather than assumed: bilinearity of the pairing (`bilinear_l`). It is
  tested on the key's points by `just bls::test-bilinear`.
- For `contract_sound` only: Rocq's primitive 63-bit integers, on which its SHA-256 runs, with Stdlib's two axioms
  about their equality (`Uint63Axioms.eqb_correct`, `eqb_refl`), and the jets' CMRs copied from rust-simplicity.
- The translator `common/tools/simpl2rocq.py`. The CMR check compares its output for all of `main` with
  rust-simplicity's parse.
- On paper, outside Rocq: that a hashed challenge is bad with negligible probability, and that nobody finds a
  SHA-256 collision.

## Prerequisites

Checked with (2026-12-21, macOS on arm64):

| What | Version |
| --- | --- |
| Rocq (`rocq-core`) | 9.3.0 |
| Rocq's standard library (`rocq-stdlib`) | 9.2.0 |
| MathComp (`rocq-mathcomp-ssreflect`, `-algebra`, `-field`) | 2.6.0 |
| installed with MathComp | `rocq-elpi` 3.7.0, `rocq-hierarchy-builder` 1.10.4, `rocq-micromega-plugin` 1.1.2 |
| OCaml | 4.14.2 (Rocq 9.3 needs 4.14 or later) |
| GNU Make | 4.3 or later. macOS's `/usr/bin/make` is 3.81 and fails on Rocq's makefiles |
| `just` | 1.38.0 or later |
| Python | 3.10 or later, standard library only |
| `bash`, `sed`, `shasum` | the system's |

The libraries the proofs import, by opam package:

| opam package | Modules |
| --- | --- |
| `rocq-stdlib` | `ZArith`, `ZArithRing`, `Znumtheory`, `Zpow_facts`, `Wf_Z`, `PArith`, `BinNums`, `Lia`, `Ring`, `Ring_theory`, `Setoid`, `Morphisms`, `Bool`, `List`, `Permutation`, `Finite`, `String`, `Ascii`, `Hexadecimal`, `Uint63` |
| `rocq-mathcomp-boot` | `ssreflect`, `ssrfun`, `ssrbool`, `eqtype`, `ssrnat`, `seq`, `path`, `div`, `choice`, `fintype`, `finfun`, `bigop`, `finset`, `prime` |
| `rocq-mathcomp-algebra` | `ssralg`, `ssrint`, `zmodp`, `finalg`, `poly`, `polydiv`, `qpoly`, `ring_tactic`, `field_tactic` |
| `rocq-mathcomp-field` | `qfpoly` (the tower F_p2 / F_p6 / F_p12), `finfield` |
| `rocq-mathcomp-finite-group` | `fingroup` |
| `rocq-mathcomp-solvable` | `cyclic` |
| `rocq-hierarchy-builder` | `HB.structures` |

`rocq-mathcomp-field` pulls in every other MathComp package, `rocq-hierarchy-builder`, `rocq-elpi` and
`rocq-micromega-plugin`. To install into a new opam switch:

```sh
opam switch create rocq-9.3 ocaml-base-compiler.4.14.2
eval $(opam env --switch=rocq-9.3)
opam repo add coq-released https://coq.inria.fr/opam/released    # MathComp's packages
opam install rocq-core.9.3.0 rocq-stdlib.9.2.0 \
  rocq-mathcomp-ssreflect.2.6.0 rocq-mathcomp-algebra.2.6.0 rocq-mathcomp-field.2.6.0
brew install make just                                            # macOS
```

These commands have not been re-run from scratch: the switch used here, `CP.2025.08.0~9.0~2025.08`, came from the
Rocq Platform 2025.08 and was upgraded to these versions.

Not needed: the Rust harness (`tools/harness`). The witness is made with a fixed padding, and the contract's CMR is
pinned; only re-deriving that CMR with rust-simplicity needs the harness.

## How to run

In every new shell, load the switch and put GNU Make first on PATH:

```sh
eval $(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)   # or your own switch
export PATH="/opt/homebrew/opt/make/libexec/gnubin:$PATH"
cd proofs
```

Then:

| Command | What it checks | Time | Memory |
| --- | --- | --- | --- |
| `just bls::prove` | **the theorems**: regenerates `main`, translates it, builds all 127 files, and prints every end theorem's assumptions | about 12 min from clean; under 1.5 min when up to date | |
| `just bls::prove-run` | `main` runs in Rocq on the fixture's two real spends | about 12 min | 12.5 GB peak |
| `just bls::check-join` | `main_sound` for the example key: its constants are correct and are `main`'s (runs `check-keys` first) | about 45–55 min | |
| `just bls::check-keys` | the example key's constants and points pass the checker | about 37 min | |
| `just bls::run-spec` | the textbook Groth16 spec accepts the fixture's proof, and rejects it with the other public input | about 40 min | 2.4 GB |
| `just bls::test-bilinear` | the bilinearity hypothesis on sums of the key's points | about 29 min | |
| `just bls::clean` | removes the build and the generated files | | |

Each command first runs `prove` (which is quick when nothing changed). `just bls::clean && just bls::prove` checks
everything from scratch.

## Reading the output

A run passed if:

- the command exits with 0 (`echo $?`);
- `just bls::prove` ends with `bls12-381: built 127 files`;
- no `Error:` appears. Lines starting with `Warning:` are harmless.

A failed proof prints `File "…", line N, …: Error: …`, then `make: *** … Error 1` and `error: recipe … failed`.
`rocq: command not found` (exit code 127) means the switch is not loaded. ``make: `…' is up to date`` with a
backtick means macOS's old make is first on PATH.

The longer runs end in `Qed`s over `vm_compute`: their success is silence, or `Finished transaction in … (successful)`
where they time a step.

When `theories/Check.v` is compiled, it prints each end theorem's assumptions. The expected report:

| Theorem | Assumptions |
| --- | --- |
| `main_sound` | `Hasse.hasse` |
| `contract_sound` | `Hasse.hasse`, `Uint63Axioms.eqb_correct`, `Uint63Axioms.eqb_refl`, `PrimInt63.*` |
| `main_cmr` | `PrimInt63.*` |
| `main_names_once` | none (`Closed under the global context`) |

`CheckImpl.v` and `CheckMath.v` print the same for the intermediate theorems: each is closed or uses `Hasse.hasse`
only. Any other name under `Axioms:` is a problem. If nothing changed since the last build, `Check.v` is not
recompiled and prints nothing; `touch bls12-381/theories/Check.v` before `just bls::prove` reprints it.

## Layout

```text
bls12-381/
├── theories/
│   ├── Base/                      p, r, x, F_p2 on integers, the curve equations
│   ├── Arith/ Cert/ Functions/    two-word F_p arithmetic, the block checker, the shared step functions
│   ├── Pairing/ Main/             the relations main checks; main's setup, loop, final, range and binding (main_impl)
│   ├── Math/ Algebra/             fields, curves, Frobenius, group orders; relations => pairing equation
│   ├── Spec/ Keys/                textbook pairing and Groth16 Verify; the key checker
│   ├── Join/                      main_sound, the CMR, contract_sound
│   ├── Run/ Tests/ Examples/      main run on real spends; differential tests; one field product
│   ├── CheckImpl.v CheckMath.v Check.v    the assumption reports
│   └── Generated/                 written by `prove`, not committed
├── tools/                         Python generators of Rocq files (see ARCHITECTURE.md)
├── helpers/                       the plan, decisions and logs of the development, and the previous README
├── ARCHITECTURE.md                every file, what it proves, the constants and how they are checked
├── _CoqProject                    roots BLS12381 and Common (../common); nothing from groth16-bn254/
└── justfile
```

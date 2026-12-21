# BN254 proofs

Machine-checked proofs, in Rocq, about the Groth16 verifier on BN254, for the key in `fixtures/multiplier`:

- the **export**, `export : (main, hints) -> 1`, the closed Simplicity function that simplicityhl-simple-groth16's
  contract imports as `extern fn groth16_verify` (written by `tools/export.py`);
- simple-groth16's own program **`main`** for the same key.

**Status: stopped on 2026-12-21.** Only the BLS12-381 proofs (`../bls12-381/`) are continued. Here the
implementation side is proven, the math side in part, and there is no end theorem: nothing yet says "if the
verifier accepts, the Groth16 proof is valid". The plan, decisions and log are in
[helpers/roadmap.md](helpers/roadmap.md).

## What is proven

**The program** (milestones M0–M5, done):

- `main_impl` (`Main/Impl.v`): if `main` accepts, then −A and C are on E and B on E′, the public input is below r,
  the combined relations at z equal Q′(z²)·z·M(z) with M = w¹² − 18w⁶ + 82, and r and z are SHA-256 of the
  transcript. The binding to the transaction is a parameter (it needed M7b).
- `export_impl` (`Main/Export.v`): the export, run on `main`'s words and hints, gives what `main_impl` states.
- Along the way: the F_p blocks (`Arith/Blocks.v`), the block checker (`Cert/IR.v`, `acheck_sound`), the nine
  shared functions (`Functions/`), the 88-step loop (`Main/LoopInv.v`, `main_loop_ok`), and a pilot,
  `fp_mul_correct` (`Examples/FpMulCorrect.v`): one field product accepts exactly the right witnesses.

**The math** (M6a done, M6b in part):

- M6a: p and r prime, the tower F_p2 / F_p6 / F_p12, the flat form F_p[w]/M, the curves and lines, Frobenius, the
  group law, the group orders (from Hasse's bound), and a cross-check of the definitions against `bn254.py`.
- M6b, done: computed facts on the orders, parametricity, root counting, the torus, the window factors (T6), the
  residue witness, the loop's steps as the group law (B ∈ G2), and the links read in F_p12 (the run's points, N
  and D).
- Not done: the last M6b box (the relations give the pairing product: `Core.v`, `relations_sound`), M7a (the
  Groth16 spec and the key's constants) and M7b (the binding, the CMR and the final theorem).

**Runs** (`Run/RunVerifier.v`, `just bn254::prove-run`): the deployed export runs in Rocq. It accepts the fixture's
witness, and on the 11 differential cases of `fixtures/multiplier/cases.json` whose binding holds, it accepts
exactly the proofs arkworks accepts.

## What the proofs rest on

- One axiom: Hasse's bound (`../common/theories/Math/Hasse.v`), used by the group orders.
- The model of Simplicity and its jets (`../common/theories/Simplicity/`), checked by runs against hashlib and the
  harness, not proven.
- The translators `../common/tools/simpl2rocq.py` and `wit2rocq.py`.

## How to run

The prerequisites are those of BLS12-381: Rocq 9.3.0, Stdlib 9.2.0, MathComp 2.6.0, GNU Make 4.3 or later, `just`
1.38 or later, Python 3.10 or later. See [../bls12-381/README.md](../bls12-381/README.md), **Prerequisites**.

In every new shell, load the switch and put GNU Make first on PATH:

```sh
eval $(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)   # or your own switch
export PATH="/opt/homebrew/opt/make/libexec/gnubin:$PATH"
cd proofs
```

| Command | What it does |
| --- | --- |
| `just bn254::prove` | writes the export, `main` and the fixture's witness into `build/proofs/`, translates them, builds `common/` and BN254 (from `proofs/_CoqProject`), and prints `theories/Check.v`'s report |
| `just bn254::prove-run` | also runs the export in Rocq on the fixture's witness and the differential cases (about 10 min) |
| `just bn254::export`, `just bn254::main` | only write the export or `main` into `build/proofs/` |
| `just bn254::clean` | removes this part's build and generated files |

A run passed if the command exits with 0 and no `Error:` appears. `Check.v` prints each theorem's assumptions:
every one should be `Closed under the global context` or list `Hasse.hasse` only. On 2026-12-21, at the last
commit, it reported 279 closed and 13 with `Hasse.hasse` only.

## Layout

```text
groth16-bn254/
├── theories/
│   ├── Arith/ Cert/ Functions/    F_p blocks, the block checker, the nine shared functions
│   ├── Pairing/ Main/             the relations; main's setup, loop, final, range, main_impl; the export (export_impl)
│   ├── Math/ Algebra/             fields, curves, groups (M6a); the pairing-check algebra (M6b, in part)
│   ├── Run/ Tests/ Examples/      the export run in Rocq; differential tests; the fp_mul pilot
│   ├── Check.v                    the assumption report
│   └── Generated/                 written by `prove`, not committed
├── fixtures/multiplier/           the contract's key, proof and differential cases
├── tools/                         export.py and the Python generators of Rocq files
├── helpers/roadmap.md             the milestones, decisions and log
└── justfile
```

Comments in `.v` and `.py` files that say `roadmap.md` mean `helpers/roadmap.md`.

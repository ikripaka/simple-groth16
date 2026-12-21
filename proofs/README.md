# Formal proofs (Rocq)

Machine-checked proofs about this repository's Simplicity programs. A test checks the inputs someone
tried; a theorem here holds for every input, and the proof assistant [Rocq][rocq] checks each step.

The proofs are in two parts, each a Rocq logical root:

| Part | Root | What |
| --- | --- | --- |
| [common/](common/) | `Common` | what holds for any curve and protocol: the Simplicity model, its jets and translators, the CMR and pruning, primality certificates, the group law of y² = x³ + b |
| [bls12-381/](bls12-381/) | `BLS12381` | the Groth16 verifier on BLS12-381 (`groth/bls12_381/`): if `main` accepts, the Groth16 proof is valid for its public input and that input is bound to the transaction, or a Fiat–Shamir challenge was bad (`main_sound`); the same for any spend of the contract's CMR (`contract_sound`). See [bls12-381/README.md](bls12-381/README.md) |

`common` imports nothing from `bls12-381`.

## Running

Prerequisites (Rocq 9.3.0, Stdlib 9.2.0, MathComp 2.6.0, GNU Make 4.3 or later, `just`, Python 3.10 or later) and
how to install them: [bls12-381/README.md](bls12-381/README.md), **Prerequisites**.

```sh
eval $(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)   # or your own switch
export PATH="/opt/homebrew/opt/make/libexec/gnubin:$PATH"            # GNU Make 4, not macOS's 3.81
cd proofs
just prove            # every proof: common, then BLS12-381 with its Check.v report
just common::prove    # only common/
just bls::prove       # BLS12-381, with the common files it uses
just                  # every recipe, part by part
```

Each part has its own `justfile`, which `proofs/justfile` loads as a module (`common`, `bls`); a part's recipes
run in its folder. `common` builds with the `_CoqProject` in `proofs/`; BLS12-381 builds with its own,
`bls12-381/_CoqProject`, which lists the `common/` files it uses. The longer checks (the program run on real
spends, the example key, the textbook spec) and how to read the output are in
[bls12-381/README.md](bls12-381/README.md).

Stepping through a proof interactively needs an editor extension (VsRocq or coq-lsp). Their language servers are
installed with opam; Homebrew has none.

## What the proofs rest on

1. **The model of Simplicity** (`common/theories/Simplicity/Term.v`). The denotational semantics of
   BlockstreamResearch/simplicity's `Coq/Simplicity/Core.v`, written untyped: a value of the wrong shape makes a
   program fail. On the well-typed programs and inputs that Simplicity accepts, the two agree. The Bit Machine's
   resource limits and the spend's budget are outside the model; they can only make a program fail where the model
   succeeds.
2. **The jets** (`Simplicity/Jets.v`, `Simplicity/Sha256.v`). What each jet computes, as Simplicity's specification
   and its C implementation define it. They are checked by tests against Python (`Tests/Sha256Tests.v`,
   `Tests/JetTests.v`) and by running real programs, not proven.
3. **The translation** (`common/tools/simpl2rocq.py`). It maps each `.simpl` line one-to-one onto a Rocq
   definition, and refuses any construct the model lacks. For BLS12-381, Rocq computes the translated program's CMR
   and gets the contract's, which checks the translation of the whole program.
4. **Rocq** itself, and the labelled axioms and hypotheses each part lists: for BLS12-381, Hasse's bound, the
   bilinearity hypothesis, and for `contract_sound` Rocq's 63-bit integer primitives. That a hashed challenge is
   bad with negligible probability, and that nobody finds a SHA-256 collision, are argued outside Rocq.

## Layout

```text
proofs/
├── justfile                       prove, clean; loads the parts' justfiles as modules common, bls
├── _CoqProject                    the root Common (bls12-381/ has its own)
├── common/                        root Common: imports nothing from bls12-381/
│   ├── theories/
│   │   ├── Simplicity/            the model: Value.v, Sha256.v, Jets.v, Term.v, Layout.v (the generator's patterns),
│   │   │                          MerkleRoot.v (the CMR), Prune.v (a spend's pruned program)
│   │   ├── Cert/                  Lift.v, ZpRing.v (ring modulo any p), LtConst.v (a word below a constant)
│   │   ├── Math/                  Prime.v (Pocklington certificates), Affine.v, GroupLaw.v, PointGroup.v
│   │   │                          (y^2 = x^3 + b as a group), Hasse.v (the labelled axiom), GroupModel.v
│   │   └── Tests/                 Sha256Tests.v, JetTests.v: the model against Python
│   ├── tools/                     simpl2rocq.py, wit2rocq.py, gen_tests.py
│   └── justfile                   prove, sha256-tests, clean
└── bls12-381/                     root BLS12381: README.md, ARCHITECTURE.md; plan and logs in helpers/
```

[rocq]: https://rocq-prover.org

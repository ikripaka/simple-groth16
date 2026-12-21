# Roadmap: the BLS12-381 proofs, general (split, sync, merge, join)

This file belongs to the coordinator session (branch `feat/rocq-proofs-bls`). It covers what comes before the split
(G0), the one sync point between the tracks (S1), the merge (G1–G5), and the join that proves the final theorem
(J1–J3). The tracks never edit this file. They write requests in their own roadmaps, and the coordinator copies
them here. Read [CLAUDE.md](CLAUDE.md) first.

## Resume here

- **Branch:** `feat/rocq-proofs-bls`, folder `simple-groth16/` (one branch for all work since D-G-14).
- **Stopped at (2026-12-18), by the user ("update roadmap and stop"): ALL BOXES DONE, J4 left.** G5 is
  `19e36c0`, `25a7949` (D-G-23). Before it: **THE JOIN IS DONE.** Both tracks done; G1-G4 and J1-J3 ticked (G3's all-parts build
  done; `prove-run` done 2026-12-18, see the Log). Commits: `18211da` (G1-G3), `e7beb1f` (J2, `Join/Consts.v`), `980c71f` (J1,
  `Join/Impl2Math.v`, `Join/Sound.v`), `7f802ea` (J3, `Check.v`, `Join/Fixture.v`), then G4 (the READMEs). Not
  pushed. `Join/Sound.v`'s `main_sound` is proven; `Check.v`'s `Print Assumptions main_sound` lists only
  `Hasse.hasse` (labelled axiom 2); bilinearity is the hypothesis `bilinear_l` (D-B-18). For the fixture's key,
  `just bls::check-join` (54 min) proves `main_sound_fixture`: the key's checks are discharged, `bilinear_l` is
  the only hypothesis left.
- **What `main_sound` says** (D-G-18): for a key vk with one public input whose constants c pass track B's checker
  (`keys_ok`, `chk_points`) and are main's (`prog_consts c`, J2), and the witness's types (as `main_impl`): if
  `main_top sighash` runs to `Some u`, then X = `bound_x sighash e` (the binding), r and z are SHA-256 of the
  transcript (`fs_ok`), and `verify tower_mc vk (proof_of E RW ZW) [X]` (Groth16 Verify: A, C on E, B on E' and in
  G2, X < r, the pairing equation), or `bad_r` ((r, r2) = (cR phi(RW), cR phi(RW mod 2^128)) in `bad2_set`), or
  `bad_z` (z = cR phi(ZW) a root of the nonzero G = S - Q M, size G <= 164).
- **Load and check:** `eval "$(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)"`, GNU Make 4.4.1 first on
  PATH (`/opt/homebrew/opt/make/libexec/gnubin`), then `cd proofs && just bls::prove` (124 files since J4a, from this
  folder's own `_CoqProject`, D-G-21; from clean about 9 min). `just prove` builds all three parts (17 min).
- **G5 done (2026-12-18, D-G-23):** `Zp`'s ring and `lt_const` are in `../common/theories/Cert/` (`ZpRing.v`,
  `LtConst.v`), used by both parts; BN254's `Cert/Zp.v` and `Arith/Blocks.v` changed (no proof did). So BN254's
  `Cert/Zp.v`, `Arith/Blocks.v` and BLS's `Base/Zp.v`, `Cert/IR.v`, `Main/Range.v` now depend on those two
  `common/` files; BLS still builds from its own `_CoqProject` without BN254 (D-G-21).
- **J4 done (2026-12-21, D-G-25..29):** commits `a3fe7d0` (J4a), `3e4aefb` (J4b), `12555cb` (J4c), then J4d. Not
  pushed. The end theorem is now `Join/Contract.v`'s `contract_sound`: a spend whose program P has the contract's
  CMR (`cb74…8427`, computed in Rocq: `main_cmr`) and runs on the transaction gives `main_sound`'s conclusion for
  the witness values P carries, by name, or `coll` finds in P and main's commitment two nodes with different
  headers and equal CMRs (a SHA-256 collision; labelled axiom 4 as a named case, D-G-26). `Check.v`: `Hasse.hasse`
  and Rocq's `PrimInt63` primitives (D-G-29), with Stdlib's `Uint63Axioms.eqb_correct`, `eqb_refl` (D-G-30). **Next:** nothing planned.
- **A2 done (2026-12-21, D-A-33, D-A-34):** the last open item. `Run/RunVerifier.v` runs `main_top` (the term
  `main_impl` and `contract_sound` are about, whose CMR is the contract's) by `vm_compute`: it accepts the fixture's
  witness on its sighash and the `_other_sighash` spend on its own, and rejects the latter on the fixture's
  sighash, as the Bit Machine does. So `contract_sound`'s hypotheses hold for a real spend. `just bls::prove-run`
  compiles `Generated/Main.v` (3 min, 13.2 GB peak), then the witnesses and `Run/RunVerifier.v` (486 s, 2.66 GB
  peak); see `roadmap-impl.md`, Log.
- **Earlier stop point (G0, kept for the record):** G0 done 2026-12-10; G0 commit `bls: G0 base`
  (`git log --format=%h -1 --grep='bls: G0 base'`).

## Target (pins)

| | |
| --- | --- |
| simple-groth16 revision | `a0290b70c5fede4dff89d5fcf2ab19091b72d777` (branch `feat/rocq-proofs-bls`) |
| program | `main`, written by `just bls::main`: `tools/groth16_snarkjs.py program examples/multiplier_bls12381/verification_key.json --values 1` |
| key (sha256 of `examples/multiplier_bls12381/verification_key.json`) | `db0532179aa6d6b850f7307f222f055bb9475c2ea0d75d693fdfa8c33bd064a8` |
| `main` text (sha256), 8,252,008 bytes | `3ed229c8cce63cc3bd21bcd70eb1c22186074d8ee31ab438ff3f0d04dfc2893d` |
| `main` definitions | 26,039, of which 19,702 are constants (`k…`) and 80 are witness nodes (`w_in`, `wl0`..`wl67`, `wq`, `wpsel`, `wpad0`..`wpad8`) |
| cost | 142,890,865 mWU before padding; the generator takes about 5 s |
| contract's CMR (J4c) | `cb740253000c3fa067160a4f494058949370567c5938548751b5c0c2cafd8427`: `tools/harness/target/release/deploy compile build/proofs/bls12-381/main.simpl <out>` (rust-simplicity 0.9.0, 8 min); `Join/CmrMain.v`'s `contract_cmr`, equal to the CMR Rocq computes (`main_cmr`) |

If the generator or the key changes, the coordinator updates this table and logs it. The tracks check `main`'s
sha256 in `gen-impl`, as BN254 checks `functions_sha256`.

The final theorems:

```text
main_impl       (A, A11): eval w main tt = Some tt -> ImplFacts w           (facts at z, binding, ranges, curves)
root_count      (B, B8) : ImplFacts' -> RelationsHold \/ BadChallenge r \/ BadChallenge z
relations_sound (B, B8) : RelationsHold -> e(A,B) = e(alpha,beta) e(L,gamma) e(C,delta) /\ B in G2
main_sound      (J1-J3) : eval w main tt = Some tt ->
                            Groth16Verify vk x pi /\ Bound x tx \/ BadChallenge r \/ BadChallenge z
```

`ImplFacts'` is the part of `ImplFacts` stated with `Base/` and `Pairing/Relations.v` only, so J1 is mostly
composition. Out of scope: an export (BLS has none; D-G-08), fflonk (`fflonk.py`, `msm.py`: later), and Groth16's
own soundness (BN254's M9–M11: it does not depend on the curve, so it can be shared later).

## The split

The order is G0 (the base, frozen), then A and B in parallel (they share one sync, S1), then G1–G4 (the merge),
then J1–J3 (the join), which gives `main_sound`.

| Step | Track A, implementation (`feat/rocq-bls-impl`) | Track B, math (`feat/rocq-bls-math`) |
| --- | --- | --- |
| 1 | A1 the missing jets; `main` translates | B1 integers and primes |
| 2 | A2 `main` runs in the model | B2 the tower is a field |
| 3 | A3 `Pairing/Relations.v` → **publishes S1** | B3 the flat form |
| 4 | A4 two-word Montgomery | B4 curves and lines (M-type) |
| 5 | A5 the two-word blocks | B5 Frobenius, ψ |
| 6 | A6 the checker (gate) | B6 group orders, G2 membership |
| 7 | A7 the loop's shape | B7 the torus, the residue witness |
| 8 | A8 steps, loop invariant, windows | B8 **merges S1**, then `root_count`, `relations_sound` |
| 9 | A9 setup | B9 spec, Groth16 Verify, the key's constants |
| 10 | A10 final | |
| 11 | A11 `main_impl` | |

The rows do not mean the steps happen at the same time; each track goes at its own pace.

Why it splits here:

- It follows BN254's two tracks, I (implementation) and S (spec and math), which were planned to run in parallel.
- The dependency goes one way and comes late. B needs A's `Pairing/Relations.v` only at B8. A3 makes it early
  (it is a port of Python). A needs nothing from B: its statements are about integers mod p, through `Base/`.
- No file has two writers (CLAUDE.md, **Ownership**). Merging only adds files, plus lines in two marked blocks.
- The two tracks are of similar size: about 20–34 sessions for A and 20–31 for B.

## Interface between the tracks

**`Base/`, written at G0 and frozen.** Neither track edits it. A change is a request; the coordinator makes it on
the base branch, and both tracks then merge the base branch (it changes only `Base/`).

| File | Contents | Copied from (BN254) |
| --- | --- | --- |
| `Base/Params.v` | `x` (= −0xd201000000010000), `X_ABS`, `p`, `r` (each checked against its formula in x by `vm_compute`); `fp2`, `f2mul`, `f2conj`, `f2neg` (Z pairs mod p); `XI` = (1, 1), `TWIST_B` = (4, 4); `g2pt`, `g2_neg`, `FROB1_2`, `FROB1_3`, `g2_frobenius` (ψ); `FROB_W` (`poly.FROB_W`: t = w^p, two terms); `kind` = `KD \| KA`, `ATE_BITS`, `STEPS`, with `steps_count` (63 D, 5 A) | the head of `Pairing/Relations.v`; `Arith/Constants.v` (only p); `Math/BN254.v` (the integers) |
| `Base/Zp.v` | `eqp` and the ring modulo p | `Cert/Zp.v` (import `Base.Params` instead of `Arith.Constants`) |
| `Base/OnCurve.v` | `on_g1 x y := eqp (y·y) (x·x·x + 4)`, `on_g2` with `TWIST_B`, and the fact that `TWIST_B` = 4ξ | `Main/SetupChecks.v`, lines 17–30 |

The constants come from `groth/bls12_381/ref.py` and `poly.py`. Print them with a scratch script, or with
`tools/params.py` if G0 decides to keep one (log the choice).

**`Pairing/Relations.v`, A's, published to B at S1.** It is the spec of the loop over `ring_ops`; `num_ring z`
evaluates it at z. A's `main_impl` concludes with its `combine`; B's `root_count` and `Param.v` start from it.

**Constants both sides define.** Some, like δ's lines in A's `LINES` or ω, are needed by both tracks and cannot
wait for `Base/`. Each track defines its own and logs it, and J2 proves the two equal by computation.

## Sync points

| ID | When | Who publishes | Who takes it | How |
| --- | --- | --- | --- | --- |
| S1 | A3 done | A: `Published for track B: Pairing/Relations.v at <hash>` under its **Resume here** | B, before B8 | B runs `git merge <hash>` (A's branch, at that commit) and logs the hash. After that, A only adds to `Relations.v`. A change to an existing definition is a request to B with a decision entry. |
| (base) | the coordinator changes `Base/` or merges BN254 work into `feat/rocq-proofs-bls` | the coordinator logs it here | both tracks, at the start of their next session | `git merge feat/rocq-proofs-bls`: no conflicts, since it touches only `Base/` and `groth16-bn254/` |

There are no other cross merges. To see what a merge would do without changing anything (git 2.38 or later):

```bash
git merge-tree --write-tree --name-only feat/rocq-bls-impl feat/rocq-bls-math
```

## Labelled axioms (what `Check.v` may list)

1. The model of Simplicity: `Term.v`, the jets in `Jets.v` and `Sha256.v` (definitions, tested; `Tests/`, A2's run).
2. Hasse's bound (`Common.Math.Hasse`), for E(F_p) and E′(F_p2).
3. Bilinearity of the pairing on G1 × G2, for the key's GT constants and the sign conventions, if B8 cannot avoid it.
4. SHA-256's collision resistance, only if the CMR and pruning are added (J4). Not an `Axiom` (D-G-26): J4's
   theorem names the collision it would need, found in the spend's program, as a case of its conclusion.
5. Outside Rocq: the Fiat–Shamir probability (the theorem keeps the bad challenges explicit), and Rocq itself,
   with its primitive 63-bit integers (`PrimInt63.*`, which `Print Assumptions` lists since J4, D-G-29) and
   Stdlib's two specification axioms of their equality, `Uint63Axioms.eqb_correct` and `Uint63Axioms.eqb_refl`
   (listed for `contract_sound`, D-G-30).

A new axiom is a decision for the coordinator and the user, never for a track alone.

## Milestones

### G0: The base, before the split (coordinator, one session)

- [x] `theories/Base/Params.v`, `Base/Zp.v` and `Base/OnCurve.v` as in **Interface** (copied from BN254, as CLAUDE.md
  says). `vm_compute` checks: p and r against x and against `ref.P`, `ref.R`; `steps_count`; `FROB1_2` and
  `FROB1_3` against their definitions as powers of ξ (on Z pairs).
- [x] `../_CoqProject`: add `-Q bls12-381/theories BLS12381`, the three `Base/` files, and the two blocks:
  ```text
  # ---- BLS12381 track A (impl): add your files on the lines just above the end marker
  # ---- end of track A
  #
  #
  # ---- BLS12381 track B (math): add your files on the lines just above the end marker
  # ---- end of track B
  ```
- [x] `../.gitignore` (`proofs/.gitignore`): `bls12-381/theories/Generated/`.
- [x] `justfile`: `prove` depends on `gen-impl` and `gen-math` (stubs that do nothing), then builds every
  `bls12-381/` file of `_CoqProject`. Add `prove-run` (a stub) and the section markers `# ---- track A` and
  `# ---- track B`. `just prove` in `proofs/` is green for all three parts; quote it.
  Done: `Params.v` (`r_of_x`, `p_of_x`, `p_div3`, `frob1_2_def`, `frob1_3_def`, `psi_x_inv`, `psi_y_inv`,
  `twist_b_xi`, `ate_bits_ok`, `steps_count`: 63 D, 5 A, 68), `Zp.v` (`Zp_ring`, `half3_spec`), `OnCurve.v`
  (`on_g1`, `on_g2`). `bls::prove` builds from `_CoqProject.bls` (D-G-11). From clean: `just bls::prove` 17 s
  (`bls12-381: built 3 files`); `just bn254::prove` 12 min 38 s, 211 "Closed under the global context".
- [x] Commit (`bls: G0 base`), and write the hash under **Resume here**. Then make the worktrees:
  ```bash
  git worktree add ../simple-groth16-bls-impl -b feat/rocq-bls-impl feat/rocq-proofs-bls
  ```
  ```bash
  git worktree add ../simple-groth16-bls-math -b feat/rocq-bls-math feat/rocq-proofs-bls
  ```
- [x] Start the two sessions, one in each worktree, with these first messages (done otherwise: this session
  became track A (D-G-13), then both tracks ran on the one branch, D-G-14):
  - A: `You are track A (implementation) of the BLS12-381 Rocq proofs, on branch feat/rocq-bls-impl. Read
    proofs/bls12-381/CLAUDE.md, then proofs/bls12-381/helpers/roadmap-impl.md, and continue from its "Resume here".`
  - B: `You are track B (math) of the BLS12-381 Rocq proofs, on branch feat/rocq-bls-math. Read
    proofs/bls12-381/CLAUDE.md, then proofs/bls12-381/helpers/roadmap-math.md, and continue from its "Resume here".`

### G1: Ready to merge (each track, then the coordinator)

- [x] Each track has reached the end of its roadmap (`CheckImpl.v` or `CheckMath.v` reports as expected), or the user
  asks for an intermediate merge. Each track's **Resume here** is current; its **Decisions** and **Requests** are
  complete; its last commit builds from clean.
  Done 2026-12-17: A at `23a0f75` (A1-A11, `CheckImpl.v`: 53 closed), B at B9 (`CheckMath.v`: closed or
  `Hasse.hasse` only); both **Resume here** say "done"; the last commit builds from clean (G3).
- [x] Copy the tracks' open requests and cross-track decisions here, then settle each one with the user.
  **Requests** below: R-B-01 (the user, D-B-18), R-B-02/03 (A, D-A-32; the key's side is J2), R-B-04 (J1,
  D-G-20). D-A-30's skipped check is kept skipped (D-G-16).
- [x] Run `git merge-tree` (above) and record the conflicts it reports. If the ownership rules held, the only
  conflicts are in `_CoqProject` and the justfile.
  Nothing to merge: one branch since D-G-14 (D-G-16).

### G2: Merge (coordinator)

- [x] On a merge branch, so the base stays clean until the build passes (not needed: one branch, D-G-14, D-G-16):
  ```bash
  git switch -c feat/rocq-bls-merge feat/rocq-proofs-bls
  ```
  ```bash
  git merge --no-ff feat/rocq-bls-math
  ```
  ```bash
  git merge --no-ff feat/rocq-bls-impl
  ```
  B goes first: it touches nothing outside `bls12-381/`. A brings the jets in `common/`.
- [x] Settle conflicts by these rules, and log each one (none: nothing was merged). In `_CoqProject` and the justfile, keep both sides. In
  `common/` (if BN254's session also added `sig_all_hash`), keep one definition and check that both parts still
  build. A conflict in any other file means an ownership rule was broken: find the cause, and log it as a decision.

### G3: Build from clean (coordinator)

- [x] `cd proofs && just clean && just prove`: all three parts. Quote the reports of `CheckImpl.v` and `CheckMath.v`,
  and record the time.
  Done for this part only (D-G-17): `just clean && just prove` stopped at BN254 at once (GNU Make 4 is gone from
  this machine, macOS's make 3.81: "No rule to make target `.Makefile.rocq.d'"), then `just bls::prove` from
  clean (after `just clean`): 103 files, green, 8 min 48 s (1621 s CPU); `CheckImpl.v` and `CheckMath.v`:
  71 "Closed under the global context", 6 with `Hasse.hasse` only. BN254 and `common/` from clean: still to do.
  All three parts, 2026-12-18 (D-G-21), with GNU Make 4.4.1: `just clean && just bls::prove` (107 files, 9 min 14 s;
  it compiled the 11 `common/` files it uses and never wrote BN254's `Generated/`), then `just prove` (BN254,
  `common`, BLS12-381 up to date): green, 17 min 2 s; BN254's `Check.v`: 211 closed, 4 with `Hasse.hasse` only.
- [x] `just bls::prove-run` (A2's run), if A2 kept it. It is kept (compiles all of `Generated/Main.v`, 14 GB,
  D-A-03). Run 2026-12-18: green, `Main.v` (26,052 lines, 26,039 definitions) in 174 s, 13.2 GB peak, 196 MB `.vo`.
  The recipe only compiles `main`'s text; running it on the fixture's witness is still A2's "not yet".
  Since A2 (2026-12-21, D-A-33): it also runs `main_top` on both spends (`Run/RunVerifier.v`).
- [x] Fast-forward the base: `git switch feat/rocq-proofs-bls && git merge --ff-only feat/rocq-bls-merge`. Push only
  if the user asks. (Nothing to fast-forward: one branch.)

### G4: Docs (coordinator)

- [x] `README.md` (in `bls12-381/`): "What is proven", a table built from the tracks' ticked boxes (as BN254's README
  has), the layout, and how to run. Remove "(not started)".
  Also dropped its stale "Recipes", "First gap" and "Order" sections; links `ARCHITECTURE.md` (the user's).
- [x] `../README.md`: the BLS12-381 row of the parts table, and the layout.
- [x] Mark both track roadmaps as merged under their **Resume here**, with the merge commit (no merge commit: the
  J commits instead, D-G-16).

### G5: Promote shared lemmas to `common/` (coordinator, optional)

- [x] For each decision tagged "candidate for `common/`": move the lemma to `common/`, change both parts to import
  it, and check that BN254 and BLS12-381 still build. One commit per lemma group.
  Not done at first, by choice (D-G-22); done 2026-12-18 at the user's choice (D-G-23). Moved:
  `../common/theories/Cert/ZpRing.v` (`Modulus`, `Make`: `eqp`, its instances, `Zp_ring`, `Zp_ext`, `Zp_morph`;
  both parts' `Zp.v` `Include` it) and `../common/theories/Cert/LtConst.v` (`lt_const_t`, `lt_const_spec`,
  `and1_t`, `or1_t`). Skipped, with reasons in D-G-23: `ptrack`, `bshp`, `abstr` (BLS's IR, diverged from BN254's)
  and `ttail` (no BN254 user). No proof changed; the four `Print Assumptions` reports are as before.

### J1: `main_sound` (coordinator, after G3)

- [x] `Join/Impl2Math.v`: `ImplFacts` (A11) implies the hypotheses of `root_count` (B8). Here go the bridges that
  need both sides, such as A's block-level F_p2 helpers versus MathComp's F_p2 (BN254's `Math/Fp2.v` pattern),
  and A's constants versus B's.
  `eqp_phi`; `on_g1_E`, `on_g1_neg_E`, `on_g2_E'` (`Base.OnCurve` as `on_E`, `on_E'` on `tower_mc`, via
  `psi2_mul`, `psi2_u2add`); `proof_of E RW ZW` (A = −(rho 3, rho 4), B, C), `links_P`, `links_B`, `links_C`,
  `curves_of`; `sizes_main` (R-B-02), `win_counts` (`WIN_COUNTS = WIN_PLAN`, `reflexivity`); `eq_at_z` (A's
  `eqp … (peval … · (z^12 − 2z^6 + 2))` as `phi S = (pphi q · M).[phi z]`); `cR`, `cR_nz`, `challenges` (R-B-04).
- [x] `Join/Sound.v`: `main_sound`, the composition of `main_impl`, `root_count` and `relations_sound`.
  `main_sound` (D-G-18): `main_impl`, then `RootProg.root_count_prog` and, in its first case,
  `Sound.relations_verify`; `bad_r`, `bad_z` (with `size_Gp`: size G <= 164 by `Degree.deg_SQM`), `fs_ok`.

### J2: The key's constants (coordinator)

- [x] `main`'s constants (A's `LINES`, the window tables, τ, the (α, β) value) are the ones B9 checked against the
  key, by computation.
  `Join/Consts.v` (D-G-19): `prog_consts c` (`LINES = k_lines c`, `plan_chk c`, `top_chk c`: each of main's
  table entries, read as flat coefficients `ent_a`, equals the key's entry `z6 t` mod p) and `prog_links` (then
  `Sound.links`' `l_win` and `l_tau` hold for every X >= 0; `a6_z6`, `tleaf6_mod`, `bleaf_mod`, `win_of_own`).
  On the fixture's key `KC`: `Join/Fixture.v` (J3's commit). The (α, β) value is not a constant of main: it
  enters through τ's table, which B9's `chk_top` checks against e(α, β)·e(IC_0, γ).

### J3: The final theorem and the report (coordinator)

- [x] `Check.v`: requires `CheckImpl.v`, `CheckMath.v` and `Join/`; prints `Print Assumptions main_sound`. That lists
  exactly the labelled axioms above. `just prove` prints it.
  `Check.v`: `prog_links`, `eq_at_z`, `challenges`, `curves_of` closed; `main_sound`: `Hasse.hasse` only (axiom 2;
  axiom 3 is the hypothesis `bilinear_l`; axiom 1 is definitions and does not show). `just bls::prove` prints it.
  For the fixture's key, `Join/Fixture.v` (`just bls::check-join`, out of `prove`): `main_sound_fixture :
  bilinear_l -> …`, `Hasse.hasse` only.
- [x] Optional (J4): the CMR computed in Rocq, and pruning. For BLS12-381 alone (D-G-24); BN254's M7b plan
  (`../groth16-bn254/helpers/roadmap.md`, M7b) lists the same steps and can be read, not waited for. Split into J4a-J4d
  below (D-G-25).

### J4: The contract's CMR, pruning, witness names (coordinator; D-G-25..27)

The user, 2026-12-21: "Start J4". The chain checks a spend against the CMR the contract commits to; the program
the spend carries may be pruned, shared differently, and carries a value per witness node. J4 ties `main_sound`
to that.

- [x] J4a The CMR (`../common/theories/Simplicity/MerkleRoot.v`, adapted from upstream's
  `Coq/Simplicity/MerkleRoot.v`, MIT, and rust-simplicity 0.9.0's constants, CC0). `hash` (eight 32-bit words in
  `Uint63`), `compress` (SHA-256's compression; `compress_test1`, `compress_test2` against `Sha256.compress`),
  `tag` and the commitment tags (`tags_rust`: all 13 equal rust-simplicity's hard-coded IVs), `tmr_word`
  (`tmr_rust`), `word_cmr` (a word constant: its scribe's identity root, wrapped as a jet), `jet_cmr` (the 33 jets
  `Jets.v` models, copied), `sig_all_hash_cmr`; `rterm` (a spend's program: every node kind, `assertl`/`assertr`
  with the pruned branch's CMR, `fail`, `disconnect`, witness values, `RSig`, `RXJet` for the jets the model
  leaves out), `header`, `nh`, `cmr`, `cmr_header`. `just bls::prove` now builds the `../common/` files its
  `_CoqProject` lists too (124 files).
- [x] J4b A spend's program (`../common/theories/Simplicity/Prune.v`): `reval` (its semantics; `ox` for the
  nodes the model leaves out), `prt` and `prt_eval` (a pruned program that succeeds gives the unpruned one's
  result), `wenv`/`tnames`/`prt_eval_names` (a value per occurrence is a value per name when every witness name
  occurs once in the tree), `lift`, `commit` (the model's program with its sig_all_hash node at a path),
  `cmr_prunes` (equal CMRs: pruned, or `coll` finds two nodes at the same place with different headers and
  equal hashes, D-G-26), `spend_sound`. Also `coll_some`, `coll_none`, `pr_commit`, `full_commit`, `nodupb_ok`.
- [x] J4c main (`Join/CmrMain.v`): `main_sig_at` (main's sig_all_hash node, at `sig_path`), `main_names_once`
  (D-A-30's check: each of the 80 witness names occurs once in main's tree, by computation), `main_cmr` (the CMR
  computed in Rocq is the contract's, `contract_cmr`, pinned under **Target**).
  Done: `sig_path`, `main_commit sh` (= `commit sig_path (main_top sh)`), `contract_cmr`, `main_sig_at`,
  `main_names_once` (by `nodupb_ok`), `main_cmr ocmr sh` (for any `ocmr`, `sh`; `vm_cast_no_check`: the kernel
  walks the 846,373 nodes once, 3 min). The file takes 3 min 1 s.
- [x] J4d `Join/Contract.v`: `contract_sound` (a spend of the contract's CMR that runs gives `main_sound`'s
  conclusion, or a collision of the CMR's node hash in the spend's program); `Check.v` prints it; READMEs.
  Done: `spend_env P sh` (the spend's witness values by name), `contract_runs`, `contract_sound` (in a section
  with `main_sound`'s hypotheses; any `ox`, `ocmr`). `Check.v`: `main_names_once` closed; `main_cmr`: Rocq's
  primitive integers only; `contract_sound`: those, `PrimInt63.eqb`, `Uint63Axioms.eqb_correct`, `eqb_refl`
  (D-G-30) and `Hasse.hasse` (D-G-29).

## Requests (copied from the tracks)

Copied 2026-12-17 (G1); all settled.

- R-B-01 (B, 2026-12-14) the form of labelled axiom 3: **answered** by the user the same day (D-B-18):
  bilinearity on G1 x G2 is the hypothesis `bilinear_l` of the end theorem, not an `Axiom`.
- R-B-02 (B to A, 2026-12-16) the witness's shape for `Degree.deg_S_prog`: **answered** by A
  (`Impl.main_values_shape`, `q_coefs_length`, D-A-32); J1 reads it as `Join/Impl2Math.v`'s `sizes_main`, and
  `WIN_COUNTS = WIN_PLAN` by `reflexivity` (`win_counts`).
- R-B-03 (B to A, 2026-12-16) the values' links for `Sound.relations_sound`: **answered** on Z by A
  (`Impl.main_values_links`, D-A-32); the key's side (the tables' entries and lines are c's) is J2's
  `Join/Consts.v` (`prog_links`, D-G-19).
- R-B-04 (B to the coordinator, 2026-12-16) the challenges as words for `BadCount`: **answered** by J1
  (`Impl2Math.challenges`, `Sound.bad_r`, `bad_z`; D-G-20).

## Decisions (across the tracks)

- D-G-01 (2026-12-10) **Two tracks: A, implementation (the program to facts at z), and B, math (fields to the
  pairing equation), and a coordinator for the base, the merge and the join.** Options: split by levels (this),
  split by halves of the program (setup/loop versus final), or one session. Chose levels: it is BN254's I/S split,
  the dependency is one-way and late (S1), and the files are disjoint. By: the user asked for two parallel sessions
  that merge easily.
- D-G-02 (2026-12-10) **Reuse BN254 by copying files into `bls12-381/theories/`, never by importing `BN254`.** The
  user's words: "we need to reuse as much as we can, just via copying needed proofs". Why: the parts stay
  independent; a copied file keeps its name, its lemma names and its proof structure, so a `diff` against BN254
  shows the BLS changes; curve-independent lemmas move to `common/` at G5.
- D-G-03 (2026-12-10) **Every session keeps a decision log** (`D-A-nn`, `D-B-nn`, `D-G-nn`, append-only), separate from
  the Log. The user's words: "we need to include logging of our decisions in order to catch what've done".
- D-G-04 (2026-12-10) **A frozen `Base/` at G0.** BN254's `Math/*.v` files import `Arith.Constants`, `Cert.Zp`,
  `Pairing.Relations`, `Main.SetupChecks` and `Main.Final` (implementation files) only for p, the F_p2 helpers, the
  ψ constants, `FROB_W` and `on_g1`/`on_g2`. With these in `Base/`, B can copy the BN254 math files and change
  only their imports, without waiting for A.
- D-G-05 (2026-12-10) **`Pairing/Relations.v` belongs to A and goes to B once (S1).** A uses it in about ten files
  (bridge, steps, loop, Horner, final), B in two or three (B8). A can write it early, since it is a port of Python.
- D-G-06 (2026-12-10) (superseded by D-G-14) **One git worktree and branch per track; the merge happens on a merge branch, B first.**
  Worktrees share the repository, so a track can read the other's roadmap with `git show` and B can merge A's
  commit at S1, with no push.
- D-G-07 (2026-12-10) **Shared files get marked regions instead of shared lines.** In `_CoqProject` there is a block
  per track, apart. The justfile has `gen-impl` and `gen-math` recipes that `prove` calls, and a section per
  track. The reports are `CheckImpl.v` and `CheckMath.v`, and `Check.v` comes at the join. The READMEs change
  only at G4.
- D-G-08 (2026-12-10) **The target is `main` only.** `groth16-bn254/tools/export.py` writes the BN254 contract's
  export; BLS12-381 has none. fflonk comes later.
- D-G-09 (2026-12-10) **Lemmas that need both tracks go in `Join/`, after the merge** (for example BN254's
  `Math/Fp2.v` pattern, and constants both tracks define), so neither track waits on the other.
- D-G-10 (2026-12-10) **The toolchain: the switch `CP.2025.08.0~9.0~2025.08` holds Rocq 9.1.1 (OCaml 4.14.2),
  Stdlib 9.0.0, MathComp 2.6.0 (HB 1.10.4, rocq-elpi 3.7.0); GNU Make 4.4.** The user rebuilt the switch on this
  machine (the old one was gone). opam chose Stdlib 9.2.0, which moved `FinFun.Injective_map_NoDup` to
  `Lists/Finite.v`, so `common/theories/Math/Prime.v:100` failed; the user chose to downgrade it ("Downgrade to 9.0.0
  (Recommended)", 2026-12-10), one package, 1 min. Rocq 9.1's makefiles use grouped targets (`&:`): macOS's GNU Make
  3.81 stops with "No rule to make target `.Makefile.rocq.d'"; the user installed Homebrew's make, with its
  `gnubin` first on PATH. CLAUDE.md, step 1, says so. The switch keeps its old name, so no command changes.
- D-G-11 (2026-12-10) **`just bls::prove` builds from `_CoqProject.bls`, which is `_CoqProject` without
  groth16-bn254's `.v` files; `../justfile`'s `prove` runs `bn254::prove` before `common::prove`.** On a clean tree
  (a new worktree, or after `just clean`) a makefile over the whole `_CoqProject` stops at BN254's git-ignored
  `Generated/FpMul.v`, which only `bn254::prove` writes ("No rule to make target ... FpMul.v, needed by
  .Makefile.rocq.d"). So `common::prove` failed when run first, and `bls::prove` would have needed BN254's
  generator in every track's worktree. Found on 2026-12-10 after `just clean`.
- D-G-12 (2026-12-10) **`Base/Params.v`'s shape.** Beyond the Interface table: `PSI_X`, `PSI_Y` (BLS's ψ multiplies by
  the inverses of `FROB1_2`, `FROB1_3`, `ref.g2_frobenius`; `psi_x_inv`, `psi_y_inv`), `f2pow` by binary digits
  (for `frob1_2_def`, `frob1_3_def`: about 8 s each with `Qed`; the file takes 17 s), `bits_lsb`/`bits_val` and
  `ate_bits_ok` (|x| has 64 bits, top bit 1), `p_bits`, `r_bits`, `p_mod6`, `p_mod4`. `FROB_W` is one list (only
  t = π(w) is used), and its value is left to B5. p is a plain `Definition` of a Z literal: the `PNI` seal is for
  MathComp's nat conversions, so B makes it in its own files. `kind` is `KD | KA`. `Base/Zp.v` is BN254's `Cert/Zp.v`
  with p from `Base.Params` (it keeps `half3`); it is curve-independent but for p (a candidate for `common/` at
  G5, as a functor over p). No Python tool (`tools/params.py`): the constants were printed once from `ref.py`,
  `poly.py`, `pairing.py`, and each is checked in Rocq.
- D-G-13 (2026-12-10) **This session does G0 and then continues as track A.** The user: "you can cancel it and start
  to workin on bls12-381, I want you to do roadmap-impl part"; asked whether to do G0 first, they chose "G0, then A1
  (Recommended)". Track A runs in the worktree `../simple-groth16-bls-impl` on `feat/rocq-bls-impl`; track B is not
  started.

- D-G-14 (2026-12-10) **One branch: all work is committed on `feat/rocq-proofs-bls`.** The user, after asking why
  their editor's `roadmap-impl.md` (in `simple-groth16/`, on this branch) did not show track A's progress (it was
  on `feat/rocq-bls-impl`, in the other worktree): "You can commit everything on one branch". Track A's commits
  were merged here (`e1c909a`); the track branches and worktrees are not used from now on. What stays: the
  ownership table (each file one writer), the decision logs, the sync point S1 as a commit (B reads
  `Relations.v` in place). What changes: CLAUDE.md, **Which session are you?** and step 4; G1–G2 have nothing to
  merge, so the join starts from a build from clean. Supersedes D-G-06 (one worktree and branch per track).
- D-G-15 (2026-12-11) **Rocq 9.3.0 with Stdlib 9.2.0 and MathComp 2.6.0; supersedes D-G-10** (Rocq 9.1.1, Stdlib 9.0.0).
  On 2026-12-10 (18:07-18:12) an opam upgrade in the switch `CP.2025.08.0~9.0~2025.08` stopped halfway:
  `rocq-runtime` was 9.3.0, with no `rocq-core`, Stdlib or MathComp, so nothing compiled ("File not found:
  .../Init/Prelude.vo"). The cause was the pin `rocq-stdlib.9.0.0` (it needs Rocq < 9.2). Options: (a) go back to
  9.1.0; (b) finish 9.3.0. Chose (b), the user's words: "can we install 9.3.0 and bind with it?", then "port the
  proofs to 9.3 then". Removed the pins `rocq-stdlib` and `coq` (9.0.1) and installed `rocq-core.9.3.0`,
  `rocq-stdlib.9.2.0`, `rocq-mathcomp-{ssreflect,algebra,field}.2.6.0` (with `rocq-elpi` 3.7.0,
  `rocq-hierarchy-builder` 1.10.4, `rocq-micromega-plugin` 1.1.2). The port: one error. Stdlib 9.2 moved
  `Logic/FinFun.v` to `Lists/Finite.v` (`Require Import FinFun` now finds `Vectors/FinFun.v`), so
  `common/Math/Prime.v` imports `Finite`. Ssreflect's `rewrite` is renamed `rw` in 9.3 and warns at every use: the
  proofs keep `rewrite` (BN254's text, and copies diff cleanly) and `_CoqProject` passes `-w -rewrite-rw`. The order
  of `prove` (BN254 first) is D-G-11's. On `feat/rocq-bls-math` this was D-G-10, renumbered when that branch was
  rebased onto `feat/rocq-proofs-bls`. By: the user.

- D-G-16 (2026-12-17) **G1-G2 on the one branch: nothing to merge; the requests settled; D-A-30's skipped check
  stays skipped.** Both tracks committed on `feat/rocq-proofs-bls` (D-G-14), so `git merge-tree`, the merge branch
  and the conflict rules have nothing to act on; G1-G3 reduce to "both tracks done, requests settled, build from
  clean". R-B-01..04 are copied under **Requests** with their answers. D-A-30 left out A11's "each witness node is
  used once" check; its argument (the theorem quantifies over every environment by name, and a real run gives one,
  each name being one node of main's text) holds, so the join does not add it. By: me (the coordinator), the
  session that started this one said the coordinator "may revisit it".
- D-G-17 (2026-12-17) **GNU Make 4 is no longer on this machine; G3's build from clean covers BLS12-381 only.**
  `/opt/homebrew/opt/make/libexec/gnubin` is gone (no Homebrew `make`), so `make` is macOS's 3.81. `just clean &&
  just prove` stops at BN254's first step ("No rule to make target `.Makefile.rocq.d'", D-G-10's symptom), but
  `just bls::prove` builds from clean with 3.81 (103 files, 8 min 48 s): its makefile (`_CoqProject.bls`) worked.
  Installing GNU Make again is a download: it needs the user's OK (CLAUDE.md), so it is left to the user; G3's
  all-parts build is to be redone then.

- D-G-19 (2026-12-17) **J2 compares main's tables with the key's constants entry by entry, on Z, in the flat
  basis; the fixture's check runs out of `prove`.** A's window values are `ent_a e`, six coefficients of 1, v, ..,
  v^5 (`LinkMiller.a6` reads them in F_p6); B's are `fp6` triples read by `psi6`. Options: (a) map A's entries to
  `fp6` and compare there; (b) map B's to six coefficients, `z6 ((x0, y0), (x1, y1), (x2, y2))` = [x0 − y0; x1 −
  y1; x2 − y2; y0; y1; y2] (u = v^3 − 1), and compare mod p. Chose (b): one lemma `a6_z6` (a6 (z6 t) = psi6 t,
  from v^3 = ξ = 1 + u) covers every entry, and the check is plain Z. The check is over digits, not over X:
  `plan_chk` reads each table at all 256 digits (τ: 128), and `tleaf6_mod`/`bleaf_mod` (a case tree of depth k
  reads only the low k bits) give every X >= 0. `prog_consts c` is a hypothesis of `main_sound` (any key), as
  `keys_ok vk c` is; for the fixture's `KC` it is a computation (`plan_chk` 437 s, `top_chk` 8 s, the lines 5 s),
  so it goes with track B's `RunKeys.v` (37 min) in `just bls::check-join`, out of `prove`. By: me.

- D-G-18 (2026-12-17) **`main_sound`'s statement.** The roadmap's sketch `Groth16Verify vk x pi /\ Bound x tx \/
  BadChallenge r \/ BadChallenge z` made concrete: for any key vk with one public input and any constants c with
  `keys_ok vk c`, `chk_points vk` (B's checkers) and `prog_consts c` (J2), given `bilinear_l` (D-B-18) and the
  witness's types (`main_impl`'s hypotheses: `inputs_ok`, `leaves_typed`, `qs_ok`, w_in's and wq's values), a run
  `eval w (main_top sighash) VUnit = Some u` gives `X = bound_x sighash e /\ fs_ok /\ (verify tower_mc vk
  (proof_of E RW ZW) [X] \/ bad_r \/ bad_z)`. The binding and the hashes hold in every case, so they sit outside the
  disjunction. The proof is the one main reads: A = (rho 3, −rho 4 mod p), since the witness gives −A (P = −A in
  the relations). The key's checks stay hypotheses, not facts about one key, so `prove` stays fast; the fixture
  closes them in `Join/Fixture.v` (D-G-19). Options for the bad cases: (a) say "r is bad" with B's `bad2_set` on
  F_p values; (b) the same on the words, through `cR`. Chose (b), D-G-20. By: me.
- D-G-20 (2026-12-17) **R-B-04: the challenges as words.** A gives r = `wval RW`, r2 = `fe2 (RW mod 2^128) 0`,
  z = `wval ZW` (`Start.rho_of` 1, 2, 0); `fe2 W 0 = (W · R^-1) mod p` and `wval W = fe2 W 0 · 1 + 0`, so
  phi(r) = cR·phi(RW), phi(r2) = cR·phi(RW mod 2^128), phi(z) = cR·phi(ZW) with cR = phi(R^-1) ≠ 0 (`cR_nz`, from
  `R_inv_spec`: ρ²·R^-1 ≡ 1). These are `BadCount.rch`, `r2ch` and `bad_z_words`' c·phi(w) with c = cR and RW =
  `wordz (h, l)` for its halves, so `bad_words` (at most 13·71·2^128 words) and `bad_z_words` (fewer than size G,
  at most 164) count the words that make `bad_r`, `bad_z` true. The probability over SHA-256 stays outside Rocq
  (labelled item 5). By: me.

- D-G-21 (2026-12-18) **BLS12-381 builds from its own `bls12-381/_CoqProject`; `../_CoqProject` keeps only `common/`
  and BN254. Supersedes D-G-11's filtered copy (`_CoqProject.bls`) and corrects D-G-17's diagnosis.** With GNU Make
  4.4.1 (the user installed Homebrew's `make` on 2026-12-18, "we have gnu 4"), `just clean && just prove` still
  failed, now with a clear message: "No rule to make target 'bls12-381/theories/Generated/RelTest.v', needed by
  '.Makefile.rocq.d'". The cause was never the make version: BN254's makefile is made over the whole shared
  `_CoqProject`, which lists BLS12-381's generated files, and after `just clean` only `bls::prove` (run last)
  writes them. (Make 3.81 printed the same failure as "No rule to make target `.Makefile.rocq.d'".) Options: (a)
  run BLS's generators before BN254 in `../justfile`; (b) one project file per part. The user: "can we make proof
  for bls independent from bn254 proofs", then "Yes, split it" (2026-12-18). Chose (b). `bls12-381/_CoqProject`
  (paths relative to `bls12-381/`): `-Q ../common/theories Common`, `-Q theories BLS12381`, the `common/` files
  this part uses (they stay listed in `../_CoqProject` too), Base, and the track A, track B and join blocks as
  before. `just bls::prove` runs `rocq makefile` in `bls12-381/` (`Makefile.bls` there); `prove-run` and `clean`
  follow; `../justfile`'s `prove` order is D-G-11's again. `common/theories/Tests/JetTests.v` (A1, in A's block)
  is also listed in `../_CoqProject` now, so `common::prove` builds it. No proof file changed. Nothing is copied
  from `common/`: it is the shared trusted base (the Simplicity model), and BLS12-381 imports nothing from BN254
  (only "Copied from" comments name it). By: the user.

- D-G-22 (2026-12-18) **G5 is not done; the work stops after the join.** Options: (a) G5, move the
  curve-independent lemmas (`Base/Zp.v` as a functor over p, `ptrack` with `Cert/IR.v`, `Range.v`'s `and1_t`,
  `or1_t`) to `common/` and make BN254 import them; (b) leave them copied. Chose (b): (a) edits `groth16-bn254/`
  and makes the two parts share code again, against D-G-21's split. J4 waits for BN254's M7b. By: me; the user,
  2026-12-18: "yeah, ok proceed". Superseded by D-G-23.

- D-G-23 (2026-12-18) **G5 is done after all, for the two candidates whose BN254 counterpart is the same text;
  supersedes D-G-22.** The user, asked again, chose "G5, shared lemmas" (2026-12-18). The rule: move a lemma only
  if no proof changes in either part; check the BN254 counterpart first. Moved (one commit each):
  (1) `Base/Zp.v` / BN254's `Cert/Zp.v` (D-G-12): the same file but for p. `../common/theories/Cert/ZpRing.v`:
  `Module Type Modulus` (`Parameter Inline p`, `p_nz`) and the functor `Make` (`eqp`, the five instances,
  `Zp_ring`, `Zp_ext`, `Zp_morph`, BN254's proofs verbatim). Each part's `Zp.v` keeps `p_nz`, defines
  `Modp`, `Include ZpRing.Make Modp`, and keeps `half3` (an `Eval vm_compute` on its p) and the test. Options
  for the abstraction: a section over p (then `eqp` is `ZpRing.eqp p`, and every `unfold eqp` downstream sees
  another term), a plain functor (the instance's `eqp` reads `Modp.p`, a different constant), or the functor
  with `Inline`. Chose the last: in a scratch test, `eqp`'s body after `Include` is syntactically
  `x mod p = y mod p` with the part's own p (an Ltac `lazymatch` on the constant), setoid `rewrite` and
  `Add Ring` work, and the names stay the part's (`BN254.Cert.Zp.eqp`, `BLS12381.Base.Zp.eqp`). No other file
  changed; `Base/` is edited under G5's own licence.
  (2) `lt_const_t`/`lt_const_spec` with `and1_t`, `or1_t` (D-A-29): BN254's `Arith/Blocks.v` and BLS's
  `Main/Range.v` + `Cert/IR.v` (copies) are the same text, over `Common.Simplicity` only. Moved to
  `../common/theories/Cert/LtConst.v`; BN254's `Blocks.v` re-exports it (`Require Export`), so BN254's users
  (`Main/Range.v`, `Check.v`, `Tests/BlocksExport.v`) are unchanged; BLS's `Cert/IR.v` and `Main/Range.v`
  import it.
  Skipped: `ptrack`/`ptrack_ok` (D-A-24), `bshp`/`eval_bshp`, `abstr`/`pden_abstr` (D-A-26): they are over
  BLS's `Cert/IR.v` (`blk`, `aval`), and BN254's IR has diverged (`AWord hi f`, one word, vs `AElem b0 b1 f`,
  two; different block constructors: `BConst`/`BAdd`/`BRd`/`BTop2`/`BEq` vs `BKonst`/`BDot`/`BLin`/`BAny`), so a
  shared IR would mean rewriting both parts' checkers; BN254 has no `ptrack` either. `ttail`/`tsub`/`eval_ttail`
  (D-A-26) are over `Common`'s `term` only, but BN254 does not use them: moving them would share nothing.
  `eval_or_fold` (in both, untagged) left as is. Each commit: `just prove` green and the four `Print
  Assumptions` reports (`Check.v`, `CheckImpl.v`, `CheckMath.v`, BN254's `Check.v`) byte-identical to the
  baseline's. BLS keeps its own `_CoqProject` (D-G-21); each new `common/` file is listed in both project
  files. By: the user (the choice), me (what moved).
- D-G-24 (2026-12-21) **Only BLS12-381 is proven; J4 no longer waits for BN254's M7b.** The user, 2026-12-21:
  "ok, we don't need bn254 proofs.... we're only proving bls". BN254's work stops where it is (its last box,
  LinkND, `c1e75b4`; its roadmap says so). J4 (CMR and pruning) is done, if at all, in BLS12-381 alone; BN254's
  M7b plan is only a reference. Supersedes the "together with BN254's M7b" of J4 and D-G-22/23's notes. By: the user.

- D-G-25 (2026-12-21) **J4's shape: the spend's program is a type of its own, `rterm`, beside the model's `term`;
  the model is not changed; J4a-J4d.** The user: "Start J4" (2026-12-21). The model's `term` lacks what a spend
  carries (`assertl`/`assertr` with a CMR, `fail`, `disconnect`, witness values) and writes `sig_all_hash` as the
  constant `Const 8 sighash` (`Jets.v`, `simpl2rocq.py`), so its CMR cannot be read off `main_top`. Options:
  (a) add constructors to `term` and a `SigAllHash` jet: every fixpoint over `term` (`eval`, `decompile`, `ttail`,
  `Lift.v`, both parts) gains cases, and `main_bind_spec`'s `Const 8 sighash` changes; (b) a second translation of
  main as an `rterm`: tying it to `main_top` needs a lemma per definition (26,039); (c) `rterm` beside `term`,
  `lift : term -> rterm`, and `commit p t` = `lift t` with the node at path p (main's `sig_all_hash`, found by a
  script on main's text and checked by computation, `main_sig_at`) replaced by `RSig`. Chose (c): `Term.v`,
  `Jets.v` and `simpl2rocq.py` are unchanged; two new model files in `../common/theories/Simplicity/`
  (`MerkleRoot.v`, `Prune.v`, listed in both project files as G5's were), `Join/CmrMain.v`, `Join/Contract.v`.
  Steps 2 and 3 of the plan (witness names once; pruning) are generic and go together in `Prune.v` (J4b); main's
  facts are J4c. By: me.
- D-G-26 (2026-12-21) **SHA-256's collision resistance is not an `Axiom`: the theorem names the collision.**
  An axiom "the compression is injective" is false (512 bits to 256; pigeonhole), so Rocq would be inconsistent;
  a disjunct "a collision exists" is provable, so it would make the theorem empty. So `cmr_prunes` and
  `contract_sound` end in `collision ocmr P Q`: the walk `coll P Q` down the spend's program P and main's
  commitment Q stops at two nodes with different headers (kind, children's CMRs, word, jet) and equal node
  hashes `nh`. Every `nh` is a SHA-256 compression of its header under a tag, the jets' CMRs included (rust-
  simplicity's tables are such outputs), so the pair is a SHA-256 collision found from the spend: labelled axiom 4
  is the belief that nobody finds one, as item 5 is for the challenges. `Check.v`'s `Print Assumptions` does not
  change. By: me.
- D-G-27 (2026-12-21) **The CMR hashes with SHA-256's compression on `Uint63`, checked against rust-simplicity;
  the jets' CMRs are copied.** `Sha256.compress` on `Z` takes 3.6 ms in the VM; main's CMR needs about 4 million
  compressions over its 846,373-node tree (the 19,702 word constants are 2048, 1024 or 256 bits; a scribe needs a
  compression per pair; a table of the 256 bytes' scribes cuts it 8 times). `MerkleRoot.compress` on eight
  `Uint63` words takes 33 us (100,000 in 3.3 s). It is a definition of the model (labelled axiom 1, as `Sha256.v`),
  tested against `Sha256.compress` (`compress_test1/2`) and through every tag (`tags_rust`). Upstream's VST-based
  SHA-256 is not used (it is not installed, and would be a download). A jet's CMR comes from its specification,
  which the model has not: the 33 modelled jets' and `sig_all_hash`'s are copied from rust-simplicity 0.9.0
  (`jet/init/elements.rs`); the other jets are `RXJet i` with CMR `ocmr i`, and `disconnect` and those jets run as
  `ox` says: every theorem holds for every `ocmr` and `ox`. The reference: `deploy compile` (the repository's
  harness, rust-simplicity 0.9.0, the version the generators follow) prints main's CMR
  `cb740253000c3fa067160a4f494058949370567c5938548751b5c0c2cafd8427` (8 min). Five small programs
  (`const` of 8, 1 and 512 bits, `sig_all_hash` with a witness and jets, `case`) gave rust's CMRs. By: me.

- D-G-28 (2026-12-21) **D-A-30's check is made after all (J4c): each witness name occurs once in main's tree.**
  D-G-16 kept it skipped, on the argument that a real run gives one environment by name. That holds for main's
  own text, but a spend may share nodes differently from main's text (the CMR does not see sharing), so it gives
  a value per occurrence; with each name once in the tree, that is a value per name (`Prune.prt_eval_names`).
  The check is one computation, `main_names_once` (`nodupb` of `tnames (main_top sh)`, 80 names, 0.02 s).
  Supersedes D-G-16's "the join does not add it". By: me; the session that started this one listed it as J4's
  step 2.

- D-G-29 (2026-12-21) **`Print Assumptions` now lists Rocq's primitive integers.** `main_cmr` and
  `contract_sound` depend on `PrimInt63.int`, `add`, `sub`, `land`, `lor`, `lxor`, `lsl`, `lsr`: the kernel's
  primitive 63-bit integers, which `MerkleRoot.compress` uses (D-G-27). They are declared by Rocq's Stdlib as
  primitives (`Primitive int := #int63_type`), implemented and trusted by the kernel and the VM, not `Axiom`s of
  ours; they belong to labelled item 5, "Rocq itself". Option: compute the CMR with `Sha256.compress` on `Z`
  (no primitives; about 4 hours per evaluation, D-G-27). Chose the primitives. The roadmap's item 5 and
  `Check.v`'s header say so. By: me.

- D-G-30 (2026-12-21) **`contract_sound` also rests on `Uint63Axioms.eqb_correct` and `Uint63Axioms.eqb_refl`;
  D-G-29 missed them.** Track B's session found them in `Check.v`'s report (`main_cmr` does not list them;
  `contract_sound` does, with `PrimInt63.eqb`). Source: `Prune.hash_eq_dec` decides hash equality with Stdlib's
  `Uint63.eqs`, which uses both. `coll` needs that decision to tell whether two headers differ. They are Stdlib's
  `Axiom`s specifying the kernel's primitive `eqb` (eqb i j = true -> i = j; eqb x x = true), the same kind of trust
  as the primitives themselves. Options: (a) avoid them; but equality of primitive integers can only be decided
  through `PrimInt63.eqb`, whose specification is exactly these axioms, so this means another hash type (`Z`, with
  the CMR computed on `Z`, about 4 hours, D-G-27; or `Z` in headers only, converting each node hash); (b) name
  them. Chose (b): labelled item 5 and `Check.v`'s header list them. No statement changed. By: me, at track B's
  session's request.
- D-G-31 (2026-12-21) **The roadmaps and the previous README move to `helpers/`; a new `README.md` summarizes the
  proofs and how to run them without the two-track plan.** The user, 2026-12-21: "let's move current readme,
  roadmapA, roadmapB roadmap into helpers/ directory and create new Readme". Moved with `git mv`: `roadmap.md`,
  `roadmap-impl.md`, `roadmap-math.md`, and `README.md` as `README-old.md`. Links in the `.md` files and the
  justfiles' comments point to `helpers/`; comments in `.v` and `.py` files still say `roadmap.md` (CLAUDE.md says
  they mean `helpers/`), so that no proof file changes and nothing is rebuilt. By: the user.

## Log

- 2026-12-10: Plan written: CLAUDE.md, this file, roadmap-impl.md and roadmap-math.md. `just bls::main` regenerated
  `main` (5 s); pins recorded under **Target**.
- 2026-12-10: Toolchain rebuilt (D-G-10). `just bls::main` again: key and `main` sha256 match the pins (4 s).
- 2026-12-10: G0 done. `Base/Params.v` 17 s (two `f2pow` checks, 8 s each), `Zp.v`, `OnCurve.v` under 1 s. BN254 on
  Rocq 9.1.1 from clean: 12 min 38 s, 211 closed (the old switch's times are in `../groth16-bn254/helpers/roadmap.md`).
  Trap: `**Ownership**)` in a comment ends it (`*)`).
- 2026-12-10: S1 published by track A at `c47f2f3` (`Pairing/Relations.v`, its differential test passes). Track B
  merges that commit before B8.
- 2026-12-10: Track A's branch merged into `feat/rocq-proofs-bls` (`e1c909a`, no conflicts); one branch from now on
  (D-G-14). The worktrees `../simple-groth16-bls-impl` and `../simple-groth16-bls-math` are left in place, unused.
- 2026-12-11: Rocq 9.3.0 port (D-G-15). `just clean && just prove`: green in 5 min 29 s (340 s CPU); BN254's
  `Check.v` report is unchanged (its only axiom is `Hasse.hasse`).
- 2026-12-17: G1-G3 (coordinator, D-G-16, D-G-17). Baseline `just bls::prove` green (103 files, 47 s). `just clean
  && just prove` failed at BN254 (make 3.81); `just bls::prove` from clean: 103 files, 8 min 48 s wall, 1621 s CPU;
  `CheckImpl.v` + `CheckMath.v`: 71 closed, 6 with `Hasse.hasse` only.
- 2026-12-17: J2, `Join/Consts.v` (under 1 s). On the fixture's key: `LINES = k_lines KC` 4.8 s, `top_chk KC` 8.1 s,
  `plan_chk KC` 437 s (`Qed`); all three hold. Traps: a `/=` on `wins_chk` unfolded the 256-entry check (hung,
  > 10 min): use `cbn [wins_chk]`; MathComp's `ring` needs `ring_tactic` imported, and on `F6` only through a lemma
  over an abstract `comNzRingType` (`flat_id`); `rmorphD` on `qpolyC` leaves canonical wrappers that `rewrite`
  cannot match: use `qpolyCD`/`qpolyCN`/`qpolyCM`.
- 2026-12-17: J1, `Join/Impl2Math.v` (1 s), `Join/Sound.v` (`main_sound`, `Qed` 0.01 s). Traps: `phi` of A's large
  constants (R^-1) hangs, since `phi` unfolds to unary nats: state such steps over variables (`unit_nz`,
  `phi_fe2_gen`); unifying `phi ?r` with `cR * phi RW` (in `apply: leq_trans (deg_SQM …)`) hangs the same way:
  give the arguments; `apply: relations_verify … => //` hung (open evars, `done` on large goals): build each
  premise as a named term; `!=` on `'F_pn` needs `fintype` imported, `bad2_set`'s `\in` needs `finset`.
- 2026-12-17: J3, `Check.v` (7 s, the `Print Assumptions` of `main_sound`); `just bls::prove`: 107 files, green.
- 2026-12-18: `just bls::check-join`, exit 0, 54 min 20 s (3245 s CPU): track B's `RunKeys.v` (`run_quick` 673 s,
  `run_b1` 710 s, `run_top` 857 s), `FixtureKeys.v` (`run_points` 428 s), then `Join/Fixture.v`
  (`fixture_lines` 5 s, `fixture_plan` 458 s, `fixture_top` 7 s): `main_sound_fixture`, `Hasse.hasse` only.
  The join took one session (2026-12-17/18, stopped once by the user).
- 2026-12-18: G4: `bls12-381/README.md` (what is proven, layout, how to run), `../README.md` (the row, the layout),
  both track roadmaps marked joined.
- 2026-12-18: D-G-21: `just clean && just prove` failed with GNU Make 4.4.1 too (BLS's generated files missing for
  BN254's whole-project makefile); split the project files. `just clean && just bls::prove`: 107 files, 9 min 14 s
  (`Check.v` & co.: 75 closed, 7 with `Hasse.hasse` only); then `just prove`: green, 17 min 2 s (BN254: 211 closed,
  4 with `Hasse.hasse` only).
- 2026-12-18: `just bls::prove-run` green. Step `prove`: up to date, 47 s (regenerating `Generated/`). Step `Main.v`:
  174 s wall, 166 s user, 7.7 GB max resident, 13.2 GB peak footprint, `Main.vo` 196 MB. The 26,039 definitions
  take about 60 s; the module's `End Tx.` takes 109 s of the rest.
- 2026-12-18: G5 left undone (D-G-22). The BLS12-381 work ends at the join; nothing is planned.
- 2026-12-18: G5 (D-G-23), group 1, `Cert/ZpRing.v`. Baseline `just prove` up to date (1 min 4 s); after the move,
  `just prove` recompiled 102 files (nearly all of BN254 and BLS12-381 depend on `Zp.v`): green, 22 min 7 s
  (2115 s CPU). Reports: BLS 75 closed, 7 with `Hasse.hasse` only; BN254 211 and 4; all four identical to the
  baseline's.
- 2026-12-18: G5 (D-G-23), group 2, `Cert/LtConst.v`. `just prove` recompiled 78 files (BN254 from `Arith/Blocks.v`,
  BLS12-381 from `Cert/IR.v`): green, 21 min 43 s (1542 s CPU). The four reports again identical to the
  baseline's. G5 took one session.
- 2026-12-18: the user stopped the work after G5. Last commit `25a7949`, not pushed. Open: J4 only (waits for BN254's M7b).
- 2026-12-21: BN254's proofs dropped by the user (D-G-24); J4 stands alone, not started.
- 2026-12-21: J4 started (D-G-25..27). Baseline `just bls::prove` up to date: 107 files, 47 s. `deploy compile` on
  main: CMR `cb74…8427`, 8 min. J4a: `MerkleRoot.v` compiles in under 1 s (the tags and tests by `vm_compute`). `prove` now builds every file
  its `_CoqProject` lists, the `../common/` ones too (a model file nothing imports yet was skipped): 124 files.
- 2026-12-21: J4b: `Prune.v` (under 1 s); `just bls::prove` green, 125 files.
- 2026-12-21: J4c: `Join/CmrMain.v`, 3 min 1 s (`main_cmr`: one kernel evaluation of main's CMR; `vm_compute`
  would run it twice). Its `Print Assumptions` comes with J4d's `Check.v`. `just bls::prove`: green, 126 files,
  3 min 48 s.
- 2026-12-21: J4d: `Join/Contract.v` (3 s), `Check.v`; `just bls::prove`: green, 127 files, 1 min 20 s (CmrMain up to
  date). J4 took one session.
- 2026-12-21: D-G-30, after track B's session read `Check.v`'s report: `contract_sound` also lists
  `Uint63Axioms.eqb_correct`, `eqb_refl` (from `Prune.hash_eq_dec`); documented, no proof changed.
- 2026-12-21: D-G-31: roadmaps and the old README moved to `helpers/`; new `README.md`.

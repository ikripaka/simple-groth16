# Roadmap, track A: the program (implementation)

Track A proves what `main` computes: from its text to facts at z. Its end theorem is `main_impl` in `CheckImpl.v`,
closed. These are levels L0–L3, as BN254's M1–M5 (`../groth16-bn254/helpers/roadmap.md`). Read [CLAUDE.md](CLAUDE.md)
first: it has the ownership table, the copy rule, the decision log and the checklist for stopping.

Session: branch `feat/rocq-bls-impl`, worktree `simple-groth16-bls-impl/` (next to `simple-groth16/`). Commit
prefix: `bls-impl:`.

## Resume here

- **A2 done (2026-12-21, track A for this box, at the coordinator's request; last commit is the one with this
  text).** `Run/RunVerifier.v`: `main_top` accepts the fixture's witness on its sighash (`fixture_accepted`) and
  the `_other_sighash` spend on its own (`other_accepted`), and rejects the latter on the fixture's sighash
  (`other_rejected`), all by `vm_compute` (D-A-33, D-A-34). Run it: `cd proofs && just bls::prove-run` (Log for its
  time and memory). Every box of track A is ticked; nothing is planned.

- **Joined (2026-12-17, the coordinator, G4):** this track's results are used by `Join/Sound.v`'s `main_sound`
  (J1 `980c71f`, J2 `e7beb1f`, J3 `7f802ea`) on `feat/rocq-proofs-bls`. There was no merge commit: one branch since
  D-G-14. See `roadmap.md`, **Resume here**.

- **Branch:** `feat/rocq-proofs-bls`, folder `simple-groth16/` (one branch since 2026-12-10, D-G-14; the work up
  to `5954872` was on `feat/rocq-bls-impl`, merged at `e1c909a`).
- **Stopped at (2026-12-17, last commit is the one with this text): TRACK A IS DONE.** A1–A11 ticked; `CheckImpl.v`
  prints `Print Assumptions` of 53 theorems, all "Closed under the global context"; the end theorem is
  `Main/Impl.v`'s `main_impl`. From clean, `just bls::clean && just bls::prove`: 103 files, green, 8 min 42 s wall (1533 s CPU, make -j), on 2026-12-17. Load:
  `eval "$(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)"`, GNU Make first on PATH
  (`/opt/homebrew/opt/make/libexec/gnubin`), then `cd proofs && just bls::prove`. Track A has nothing left; any
  further change is a request from the coordinator (J1–J3).
- **For the coordinator (J1, `Join/`):** what `main_impl` gives and what J1 must add.
  - Statement: `main_impl sighash E X RW ZW e Qe w u : inputs_ok E X RW ZW e -> leaves_typed w -> qs_ok Qe ->
    w "w_in" = Some (VPair (input_of E X RW ZW) (encode 8 e)) -> w "wq" = Some (q_value Qe) ->
    eval w (main_top sighash) VUnit = Some u -> impl_spec sighash E X RW ZW e w Qe`. The hypotheses before the run
    are the witness's types (as BN254's `words_ok`, `leaves_typed`); a typed program's witness has them.
  - `impl_spec` (rho := `rho_of E RW ZW`): `on_g1 (rho 3) (rho 4)`, `on_g2 (rho 5, rho 6) (rho 7, rho 8)`,
    `on_g1 (rho 9) (rho 10)` (`Base.OnCurve`: −A, B, C); X < r (`Base.Params.r`); `snd (E i) ≤ TOP` (i = 3..16),
    `snd (Qe i) ≤ TOP` (i < 152), `leaf_low w n` (n < 68); `eqp (combine_rels (num_ring z) (relations (num_ring z)
    (main_values E X RW ZW w) LINES COMMIT) (parities COMMIT) r0 r2) (peval (q_coefs Qe) z * (z^12 − 2z^6 + 2))`
    with z, r0, r2 = rho 0, 1, 2; r = SHA(h) of the transcript (`setup_h`, `tstep`); z = SHA(r, Q) (`zctx`);
    X = `bound_x sighash e` (= SHA-256(sighash ‖ e) mod 2^253, `Common.Simplicity.Sha256.sha256`).
  - The challenges (R-B-04): z = rho 0 = `wval ZW` = `fe2 ZW 0` = ZW·R⁻¹ mod q (R = p_s², from_mont), r0 = `fe2
    RW 0`, r2 = `fe2 (RW mod 2^128) 0` (`Start.rho_of`, `Setup.wval`, `Arith.Blocks.fe2`); RW, ZW are the
    SHA-256 words of `impl_spec`.
  - R-B-02: `Impl.main_values_shape` (|vac| = |vtau| = 6, every `nth i (vf v)` ≤ 12, every window's a has 6,
    `map length (vwin v) = WIN_COUNTS`: `WIN_COUNTS`'s text is `Degree.WIN_PLAN`'s, so equal by reflexivity;
    B's `sizes_ok` uses `size`, which is `length` on seq), `Impl.q_coefs_length` (152).
  - R-B-03: `Impl.main_values_links`: vP = (rho 3, rho 4) (the program's P is −A as the witness gives it), vB,
    vC, vac = rho 5 .. 16, vwin = `map (win_of X) (seq 0 68)` (`Values.wins_at`: the tables' entries at X's
    digits, `WinLoop.wents wtqN X`), vtau = `tau_vals X` (`SetupEnd`); the lines are `Values.LINES`. Left to
    J1/J2: these entries and `LINES` are the key's (`kconst`, `psi6`, `k_lines c`), by computation (J2), and the
    proof (A, B, C) is read from E's words (φ of `fe2`).
  - Trust: `main_top` is main's text with 4 parts named (D-A-30, `tools/top2rocq.py`, which imports
    simpl2rocq.py's `parse`); `Generated/Main.v` (all of main) is not compiled in `prove` (D-A-03).
  - Trap for J1: never `cbn`/`simpl` a hypothesis about a run on main's concrete input (D-A-28, D-A-32): state
    such steps for any input, or the kernel evaluates the program at `Qed`.
- **Earlier stop point (A11 in progress, kept for the record):** A11 boxes 1–3 done (see below). A10 done (boxes 1 `Main/Horner.v`, 2
  `Main/Final.v`/`Main/FinalMain.v`, 3 `Main/Range.v`); A11 is next. A8 and A9 done (boxes 1 `Main/Setup.v`:
  `setup_spec`; 3 `Main/Start.v`: `main_start_ok`; 2 `Main/SetupChecks.v`: `main_on_curve`; 4 `Main/SetupEnd.v`:
  `main_end`). A10 (final) is next (see below). `just bls::prove` builds 93 files (track B's included), green.
  Load: `eval "$(opam env --switch='CP.2025.08.0~9.0~2025.08' --set-switch)"`, GNU Make first on PATH
  (`/opt/homebrew/opt/make/libexec/gnubin`), then `cd proofs && just bls::prove`. Another session may be
  editing track B's files in the same checkout: touch only track A's files (CLAUDE.md's ownership table).
- **What exists for the loop (all closed, `Print Assumptions` = closed):**
  - Specs of the functions (`Functions/`): `STEP_D__spec`, `STEP_D_spec` (`StepD.v`), `STEP_A_spec` (`StepA.v`),
    `STEP_DG_spec`, `STEP_DGE_spec` (`StepDG.v`), `AZ_spec` (`Eval.v`, output bound `azb`), `QCHUNK_spec`
    (`QChunk.v`). Inputs `stepX_raw` (witness words only < 2^256); the 2^384 checks by `Tighten.tighten`.
  - `Pairing/Bridge.v`: each body's spec is one `Relations.step` (`stepd_step`, `stepdc_step`, `stepa_step`,
    `stepdg_step`, `stepdge_step`; valuations `stepX_val`; the window product is the hypothesis `wfold …`).
  - `Main/StepOk.v`: `sval` (state valuation: D, se, x, y, so, then `run_any`, `run_commit`), `step_run`,
    `restv` (c_p, X_B, Y_B at z), `run_keep`; shared bodies `step_d_ok` (`n7159`), `step_dc_ok` (`n11830`),
    `step_a_ok` (`n11822`, g_D = c_p); with g_D given (windows): `step_aw_ok` (`STEP_A`), `step_dgw_ok`
    (`STEP_DG`), `step_dgew_ok` (`STEP_DGE`, the last step: its result matches `step_state_last` under
    [fe; fo; se r2 + rel; x'; y'; so r2 + crel], with fe + fo ≡ D' and fe − fo ≡ `rconj_full` of `lfl`).
  - `Main/LoopInv.v`: `pstep`, `linv acc ht S` (S = ((st, h), ((ra, rc), rest c_p X_B Y_B mo)) with st under
    `sval`, the run under `step_run`, c_p / X_B / Y_B under `restv`), `step_ok n`, `loop_inv` (all 68 steps
    keep `linv` ⇒ the loop's result is `linv` of the fold over `ksteps`), `leaf_ok n` (what a shared step's
    leaf and δ constants give), `shared_step_ok` (the 62 shared steps keep `linv`).
  - Windows: `Functions/Words.v` (`DIGIT8_eval`, …); `Main/Windows.v` (`tleaf6`, `tab_ok6`, `ent`, `ent_val`,
    `wcall px pz q tbl`, `wcall_ok`: one window's value is `wval` = a(z) − z within `azb`); `Main/WinProd.v`
    (the 6 PRODs through `acheck`: `prod1_spec` … `prod67_spec`, `wprod`, `gd_a`, `gd_d`); `Main/WinStep.v`
    (each own body's WIN: `win1_ok`, `win8_ok`, `win18_ok` (additions, env `env_a` = ((X, zs), c_p)),
    `win63_ok`, `win65_ok`, `win67_ok` (doublings, `env_d` = (X, zs)); the input S must have rc = `rc_val e`
    and the rest's last part `encode 8 X`; their values `nth 0 (gd_a n (rhoN X zv cpv)) 0` /
    `nth 0 (gd_d 3 (rhoN X zv)) 0`, `rhoN` the windows' `wv tbl q X zv`); `Main/WinVal.v` (`zvals z` = z,
    z^2, z^4, .., z^10 as `zpow`; `ent_a`; `wval_reven`: `wval e (zvals z)` ≡ reven (`ent_a e`) − z;
    `wfold_gd`; `wprod_map`); `Main/WinSteps.v` (`body1` … `body67`: a run of an own body = its WIN's run, its
    δ constant `kNNNN`'s value d, its step function's run on ((((core, so), (ra, rc)), (λ, (f1, f2))), args),
    `sha_leaf`, and the run kept).
  - The own steps: 1 (`n11814`, 8 windows), 8 (`n15906`, 7), 18 (`n19996`, 7): additions, `STEP_A`, args
    ((X_B, Y_B), g_D); 63 (`n21780`), 65 (`n23478`): committing doublings, `STEP_DG`, args (g_D, d); 67
    (`n25176`): the last, `STEP_DGE`. Their δ constants: `k7162`, `k11835`, `k15925`, `k20085`, `k21783`,
    `k23481`. Windows' bytes and tables: `wins1` … `wins67` in `WinStep.v`.
  - Box 5's assembly, `Main/WinLoop.v` (1.5 s, closed): `run_zs` (rc = `rc_val e`, WIN's zs from the run),
    `wents tq X` (the entries the tables tq select at X's digits) and `wtq1` … `wtq67` (each own step's tables
    and byte paths, in `winsN`'s order, checked by `rhoN_map`); `own_leaf_a n wn kt` / `own_leaf_d` (the own
    step's leaf (λ, (f1, f2)) with `f12`, and it and δ's constants kt match under `stepa_val` / `stepdg_val` for
    every se, so, s, g_D); `own_a_gen`, `own_d_gen` (an own step keeps `linv`, its body and WIN lemmas as
    premises, D-A-20); `own_step_ok1`, `own_step_ok8`, `own_step_ok18`, `own_step_ok63`, `own_step_ok65`
    (premises: `mo = encode 8 X`, `nth n (vwin v) [] = map ent_a (wents wtqN X)`, `own_leaf_x n wlN kNNNN`);
    `linv_last` and `step67_ok`; `steps_ok` (every n < 67 keeps `linv`, given `leaf_ok` at the shared steps and
    the own steps' premises); `loop_last` (a run of the whole loop ends in `linv_last` of the fold over
    `ksteps`, with every step's `leaf_low`). `LoopInv.v` now has `loop_upto n` (the first n steps), `loop_inv`
    is its corollary at 68, `main_loop_fold`, `length_ksteps`.
  - Box 6, `Main/Values.v` (36 s, closed): `LINES` = `map lentry LINEXS` (each step's δ constant is `Const 11 x`,
    read by `lconst`/`kd_of` from the text; `lentry x` = the `fe2` of its 4 elements `lel x i`; `lines_low`:
    each element's second word ≤ `TOP`, by `vm_compute`); `efe` (an element's value), `wel` (two 256-bit
    words), `cleaf es` (a committed leaf of 14 elements), `leaf_typed`, `leaves_typed w` (D-A-22);
    `values_of P B C ac tau w X` (λ, f from the leaves; `vwin` = `win_of X`: `map ent_a (wents wtqN X)` at the
    own steps, [] elsewhere); `leaf_ok_all`, `own_a_ok`, `own_d_ok`, `main_steps_ok`, and `main_loop_ok`:
    `leaves_typed w` → the loop's start (`Take (Take Iden)` gives S0, `linv … (encode 8 X) acc0 ht0 S0`) → a run
    of `main_loop_last` that succeeds → `linv_last` of the fold over `ksteps` and every step's `leaf_low`.
- **A9 box 1, `Main/Setup.v` (34 s, closed, D-A-23):** `main_setup` (`Generated/MainSetup.v`, main's path
  2111121111 by `simpl2rocq.py --sub`; the loop's input is (its output, (r, z)), so S0 is its output's first
  part) = `Comp (Pair (Comp setup_topz Unit) (Comp (Pair (Comp setup_l1 setup_rest) setup_h) setup_rep)) (Drop
  Iden)` (`main_setup_shape`). Its input: (xs, (xpa, (r's word RW, z's word ZW))), xs the public input's word, xpa
  ((the 8 point elements −A, B, C at variables 3 .. 10), (a_c's 6 at 11 .. 16)). `setup_spec rho w xs xpa RW ZW
  s0`: if `matches rho xpa setup_raw` (words below 2^256), RW, ZW words, rho 0 = `wval ZW` (= fe2 ZW 0: `zf` is
  `PVar 0 * 1 + 0`), rho 1 = `wval RW`, rho 2 = fe2 (RW mod 2^128) 0, and the setup succeeds with s0, then s0 =
  (((start, h), run), END), h = `setup_h`'s value, and `matches rho (VPair start run) sr_out` (`sr_out`: the
  checker's bounds and field expressions, `Print sr_out`, about 68 KB printed).
- **A9 box 3, `Main/Start.v` (2.4 s, closed, D-A-24):** `setup_linv rho w X xpa RW ZW s0` (setup_spec's premises,
  the public input `encode 8 X`): S0 with `Take (Take Iden) (VPair s0 y) = S0` for any y, h = `setup_h`'s value,
  and for every `values` v with vP = (rho 3, rho 4) (−A), vB = ((rho 5, rho 6), (rho 7, rho 8)), vC = (rho 9, rho
  10), vac = rho 11 .. 16: `linv (rho 0) (rho 2) v (start_cp z v) (encode 8 X) ((start_s0 z v, []), (0, 0)) (Some
  h) S0` (`start_s0` = Relations' start, D = `start_cp` = a_c(z) + z). `loop_end rho tau w X x S` (h, `linv_last`
  of the fold, `leaf_low`); `setup_loop_ok`; `main_start_ok E X RW ZW tau w s0 y S` on `input_of E X RW ZW` with
  `rho_of E RW ZW` (`elems_ok E`: element words below 2^256). The run's last part (= xs) by `ptrack` (`setup_mo`).
- **A9 box 2, `Main/SetupChecks.v` (13 s, closed, D-A-25):** `setup_on_curve` (setup_spec's premises): `on_g1 (rho 3)
  (rho 4)` (−A), `on_g2 (rho 5, rho 6) (rho 7, rho 8)` (B), `on_g1 (rho 9) (rho 10)` (C); `main_on_curve` on
  `input_of E X RW ZW`. The IR now has `BZero`, `BUnder` and `afacts` (`afacts_sound`: result and facts of a
  run); `Setup.setup_rest_run` gives `setup_rest`'s run on an input matching `y1_in`. For A10's `eq_check` (a
  `zero_check` of a canon `lin`): `ir2rocq.py` does not record canon lins yet.
- **A9 box 4, `Main/SetupEnd.v` (30 s, closed, D-A-26):** `setup_rest` cut after its 5th let (`ttail`, `tsub`,
  `eval_ttail`; `ir_pre` = `btail 5 ir_setup_rest`, env `pre_out`); the rest is `Generated/IRSetupEnd.v`
  (`ir_setup_post`, `ir2rocq.py --sub` at `setup_post_path` 22222 with only τ's select opaque, `setup_post_opaque`
  1122211; AZ inlined); `bshp SELP` (a path-directed `sh2` on the IR, `eval_bshp`) runs it on (τ, y), checked on
  `post_in` (τ's 6 elements are variables 17 .. 22). τ = `tau_ent X` = `bleaf 7 CT (X / 2^248)` (the table is a
  depth-7 case tree with `Drop`s on bits 254 .. 248, `sel_eval`, `bok`), `tau_val X i` its values, `tau_vals X`.
  `end_vals rho` = [pe; po; r2^2; r; z^12; XE; YE] with pe = pn − pd, po = −pd − pn (`end_pn`, `end_pd`: Relations'
  `frob_even`, `frob_w`, `reven`), XE, YE = `phi` of `end_point B`; bounds `END_B` (each ≤ `KB`, `END_B_KB`).
  `setup_end_spec` (setup_spec's premises + rho 17 .. 22 = τ) and `main_end E X RW ZW w s0` (on `input_of`, with
  `rho_tau E X RW ZW` = `rho_of` below 17, τ above; `tau_of (rho_tau ..) = tau_vals X`): s0 = (((start, h), run),
  en) and `matches (end_val rho) en (els END_B 0)`. `Print Assumptions main_end`: closed.
- **A10 box 1, `Main/Horner.v` (0.5 s, closed, D-A-27):** `horner_loop z r2 v lines cp s0` (after the loop from
  se = so = 0, `hsum` of the steps' relations with their parities is (se, so) in F_p) and `combine_relations z r
  r2 v lines`: with cp = `start_cp z v`, the fold of `pstep` from ((`start_s0 z v`, []), (0, 0)) ending in s, se,
  so, `combine_rels` of `relations` at z ≡ so·r2 + R3 + r·((se·r2 + R1)·r2 + R2), R1 = x − φ(x of −ψ(B)), R2 =
  y − φ(y of −ψ(B)) (`end_point`), R3 = `last_relation v (rconj_full (lfl s)) (lD s)`.
- **A10 box 2, `Main/Final.v` (15 s), `Main/FinalMain.v` (15 s), closed (D-A-28):** `Generated/MainFinal.v`
  (`main_final`, main's path 2111121122 = `justfile` `main_final_path`; input ((S, END), (Q, (r, z)))) and
  `Generated/IRFinal.v` (`ir_final_id`, the identity check at `final_id_path` 11 with the Q(z) chain opaque,
  `final_id_opaque` 111; `ir2rocq.py --from Generated.MainFinal`). `main_final_shape`: `Comp (Pair ID_t (Pair
  n25889 n25891)) Unit`. `id_identity` (checker, `bshp QZP`, input aval `id_in`: st 0 .. 5, run 6 .. 23, c_p/X_B/Y_B
  24 .. 26, END 27 .. 33, Q(z) 34): `s_val` ≡ Q(z)·`mz_val`. `qz_chain` (induction over `qz_t`, the 19 `QCHUNK`
  calls, `QCHUNK_spec`/`qchunk_tighten`): Q(z) = `qzv`, every chunk's elements tight (`QU`). `final_hashes`: r =
  `sha_finalize h`, z = `sha_finalize` of `zctx RW Q`. `FinalMain.main_final_ok E X RW ZW w s1 en S Qe u`: setup
  on `input_of` gives (s1, en), the loop on ((s1, en), (RW, ZW)) gives S, `main_final` on ((S, en), (`q_value Qe`,
  (RW, ZW))) succeeds ⇒ `combine_rels` of `relations` at z (`main_values`, τ = `tau_vals X`) ≡ `peval (q_coefs
  Qe) z`·(z^12 − 2z^6 + 2) with z, r, r2 = `rho_of E RW ZW` 0, 1, 2; every Q element's second word ≤ `TOP`; r =
  SHA(h) of the transcript after the loop (from `setup_h`); z = SHA(r, Q); every step's `leaf_low`. Q is
  `q_value Qe` (19 balanced chunks of 8 elements, `qs_ok Qe`: words below 2^256), as BN254 assumed Q's words:
  A11 gets it from `wq`'s type.
- **A10 box 3, `Main/Range.v` (1.7 s, closed, D-A-29):** `Generated/MainRange.v` (`n25909`, justfile `main_range`;
  at main's path 21111212, run on main's input). `n25909_eq`: `n25909 = lt_const_t [false] r` (`Base.Params.r`,
  by `vm_compute`); `main_range E X RW ZW w u`: X < 2^256 and a run on `input_of E X RW ZW` that succeeds ⇒ X < r.
  `main_elems_low E X RW ZW w s0`: `elems_ok E` and the setup on `input_of` succeeds ⇒ `snd (E i) ≤ TOP` for
  i = 3 .. 16 (−A, B, C, a_c below 2^384). With `main_final_ok` (Q's) and `leaf_low` (the committed leaves'),
  every witness element is below 2^384. `lt_const_t`/`lt_const_spec` copied from BN254's `Arith/Blocks.v`.
- **A11 box 1 (padding) done (D-A-30):** `Generated/MainTop.v` (`main_top sighash`, `tools/top2rocq.py`,
  justfile `main_top_cuts`) and `Main/Impl.v` (`main_top_shape`: main_top = Comp w_in (Comp (Pair (Comp (Pair
  (Comp (Take Iden) main_check) (main_bind sighash)) Unit) main_pad) Unit); `pad_names`, `pad_indep`,
  `main_top_run`).
- **A11 box 2 (binding) done (D-A-31):** `Main/Impl.v`: `main_bind_spec sighash w X R e b`: X, e below 2^256 and
  `main_bind sighash` succeeding on (VPair (VPair (encode 8 X) R) (encode 8 e)) ⇒ X = `bound_x sighash e` =
  Z.land (sha256 ((sighash mod 2^256)·2^256 + e) 64) (Z.ones 253).
- **A11 box 3 (`main_impl`) done (D-A-32):** `Main/Impl.v`: `main_impl` ⇒ `impl_spec` (see D-A-32), and
  `main_values_shape`, `main_values_links`, `q_coefs_length` for R-B-02/03.
- **A11 box 4 done:** `CheckImpl.v` (53 entries, closed). Track A done.
- **Earlier plan for A11 (padding, binding, `main_impl`, `CheckImpl.v`):** main = `comp w_in (comp (pair (comp (pair CHECK
  unit) ...) PAD) unit)` at the top (paths from `main`: 211 the check part = `comp (pair (comp (pair main_setup
  (drop (drop iden))) (comp (pair (pair n25176 (take (drop iden))) (pair wq (drop iden))) main_final)) n25909)
  unit`-shaped: 2111121 = pair (comp (pair main_setup' ..) final') n25909; 212 = the padding: `comp wpsel (comp
  (pair .. wpad0 .. ) unit)`; read with the scratch tree printer idea in Log 2026-12-17). Read BN254's
  `Main/Impl.v` and its M5 box on `main_impl` first (it had the binding as a parameter, `main_with B`). Compose:
  `Start.main_start_ok` (loop), `SetupEnd.main_end`, `SetupChecks.main_on_curve`, `FinalMain.main_final_ok`,
  `Range.main_range`, `Range.main_elems_low`; the witness's types as assumptions (`leaves_typed w`, Q =
  `q_value Qe` with `qs_ok`, from `wq`), as BN254. R-B-02/R-B-03 (Requests) name what `main_impl` must also give.
- **Traps (2026-12-14, 16; more in the Log):** no `f_equal` on goals holding the tables' terms (D-A-20); split `matches` of pairs only by `matches_pair`,
  `matches_pair_inv`, `matches_pair_intro` (D-A-17: else 100 s at `Qed`); no `lia` on atoms like `c / modulus
  10` (it hung: state bounds over abstract words); no `Z.div` by 2^1024 in `vm_compute` (use shifts); a
  failing branch inside `repeat match` stops silently; after `destruct … eqn:E` in nested option matches,
  `cbn beta iota in H` before `discriminate H`; compile new files under `timeout` (`timeout 300 rocq compile
  -time -Q common/theories Common -Q bls12-381/theories BLS12381 <file>`, from `proofs/`); `just bls::prove`
  re-runs the generators (`gen-impl`), which keep unchanged files. The Python parse used to read the bodies'
  text (windows, paths, δ constants) was a throw-away script; `WinStep.v`'s and `WinSteps.v`'s generated
  parts show its output, and each piece is checked by `reflexivity` against the text.
- **Published for track B:** Pairing/Relations.v at c47f2f3
- **Waiting on:** nothing. Track A needs nothing from track B.

## Independence: no math from track B

Track A can run on its own, from start to `main_impl`, even if track B never runs.

- **It needs only** `Base/` (G0) and `../common/`. It uses Stdlib's `Z`, `ring` and `lia`, and never MathComp.
- **`Pairing/` is not pairing theory.** It is named after `groth/bls12_381/pairing.py`, the Python file it ports.
  `Relations.v` lists the equations the program checks, written as integer arithmetic mod p (or over any ring
  given by its operations). `Bounds.v` holds the generator's numeric bounds. `Bridge.v` says that each step of the
  program computes one step of those equations at z. BN254's three files import only `ZArith`, `List` and `Ring`.
- **"On the curve"** means here the integer equation y² ≡ x³ + 4 (mod p) (`Base.OnCurve`), not a group.
- **`main_impl` is a complete result by itself:** if `main` accepts, these equations hold at the point z, z and r
  are the SHA-256 challenges, and the ranges and binding hold. Why these equations imply e(A, B) = … is track B's
  question, and joining the two is J1–J3 in `roadmap.md`. BN254 is in the same state today: its implementation
  side is proven, while its M6b (the math) is still open.
- **The only link to track B goes out:** A publishes `Relations.v` at S1, and B reads it. A never imports B's
  files and never waits for B.

## Requests

To the coordinator or track B. Each one gets an ID (R-A-nn), a date and its status (open, answered, dropped).

- none

Received from track B (their text is in `roadmap-math.md`, **Requests**; recorded here 2026-12-16, D-A-21):

- R-B-02 (2026-12-16, answered 2026-12-17 by `Impl.main_values_shape`, `Impl.q_coefs_length`, D-A-32) **The witness's shape**, for
  `Degree.deg_S_prog` and `deg_SQM`: `sizes_ok v` (a_c, a_τ and every window's a with at most 6 coefficients,
  every committed f with at most 12), `length (vac v) = 6`, `map length (vwin v) = Degree.WIN_PLAN` (8, 7, 7,
  3, 3, 3 windows at steps 1, 8, 18, 63, 65, 67, none elsewhere), and Q's 152 coefficients
  (`pairing.q_words(158)`). Where A has it: the windows' counts and their 6 coefficients follow from box 6's
  `values_of` (`vwin` = `map ent_a (wents wtqN X)` at the own steps, `ent` has 6 elements; [] at the shared
  steps by `leaf_ok`); f's 12 from `f12`; a_c and τ from the setup (A9); Q's words from the final (A10).
- R-B-03 (2026-12-16, answered 2026-12-17 by `Impl.main_values_links` and `impl_spec`'s `LINES`, D-A-32; the links to the key are J1/J2's) **The values' links**, for
  `Sound.relations_sound` (`Sound.links vk c pf x v`): P = (A.x, −A.y) (the program's P is −A), `vB v` = B,
  `vC v` = C, `map (map a6) (vwin v)` = the key's table entries at x's digits and `a6 (vtau v)` = the top
  window's entry, and the relations' lines = `k_lines c`. Where A has it: P, B, C from the setup's reading of
  the proof (A9); the entries from the tables' text (`wents` at X's bytes, box 6), the lines from `LINES`
  (box 6, as δ's constants in each step's text). A states them on Z; that a table entry's coefficients are
  `psi6` of the key's entry, and the link to `kconst`, are J1's (A does not import B's files).

## What `main` is

These were measured on 2026-12-10 at simple-groth16 `a0290b7` (the pins are in `roadmap.md`, under **Target**).

- 8,252,008 bytes and 26,039 definitions, of which 19,702 are constants (`k…`). It has 80 witness nodes: `w_in`,
  the 68 leaves `wl0`..`wl67`, `wq` (Q), `wpsel`, and the 9 padding nodes `wpad0`..`wpad8`.
- **It has no named functions.** BN254's program had `BITS8`, `STEP_D`, …; this one has only `n…` definitions. The
  shared step bodies are shared definitions, one per `pairing.PairingCheck.fn_of(k)` = (kind, commit, takes g,
  is last). Find them by sharing, as BN254's `Main/Bodies.v` found its shared bodies.
- Jet uses: `scalar_multiply` 1967, `scalar_add` 1819, `fe_multiply` 1527, `fe_add` 1376, `scalar_negate` 206,
  `eq_256` 178, `and_1` 170, `is_zero_64` 160, `verify` 99, `or_1` 85, `fe_negate` 53, the SHA-256 context jets,
  `complement_1` 7, `lt_64` 4, `eq_64` 3, `sha_256_block` 2, and one use each of `sig_all_hash`, `sha_256_iv`,
  `scalar_is_zero`, `fe_is_zero`, `and_8`. **The model lacks these seven:** `scalar_negate`, `is_zero_64`,
  `fe_is_zero`, `scalar_is_zero`, `and_8`, `sha_256_iv`, `sig_all_hash`.
- **Field elements** (`groth/bls12_381/fp.py`) are two words in base ρ = p_s, in Montgomery form with R = ρ². A
  product is three columns, each a CRT pair (mod ρ and mod n_s). A full term is 5 word products (Y0 is split in
  128-bit halves); with small first words it is 4. The reduction is two Montgomery steps, one per column. A *fold*
  then replaces the top 4 bits of the first word with one of 16 constants (A_t, B_t). A zero check uses a reduction
  with `fold=False`. Witness elements have their second word below 2^128 (the element is below 2^384), checked
  with `is_zero_64`.
- **The loop** (`pairing.py`): 68 steps over |x| = 0xd201000000010000, 63 doublings and 5 additions, with no
  Frobenius additions. Its state is `CORE = (D, se, x, y)` plus `so`; after the last step it is
  `(fe, fo, se, x, y)`. The commit schedule is `COMMIT = schedule(DEG_CAP = 171)`. The windows are 8 bits
  (`window_plan`); a window's factor is a − w, with a the T2 form of a GT constant. The step bounds are `B_STATE`,
  `KB`, `GB`, `R2B`, `RAW`.
- **The end:** `END = (pe, po, r4, r, z12, XE, YE)`. The relations x − x(−ψ(B)) and y − y(−ψ(B)), and
  conj(P) − P for P = D·(π(a_c) + t)·(a_τ + w). They are combined as S = S_c + r·S_s by Horner in r2 (the low 128
  bits of the challenge). The check is S(z) = Q(z)·M(z), with M(z) = z¹² − 2z⁶ + 2.
- **Outside the check:** a_i < r (255 bits); the Merkle binding (`core.binding.root_check`, which uses
  `sig_all_hash`); the padding (`fflonk.verifier.Padding`).

## Reuse map

The BN254 sources are in `../groth16-bn254/theories/` and `../groth16-bn254/tools/`. Status is one of `todo`,
`copied`, `adapted` (it compiles) or `proven`.

| BLS file | Copy from (BN254) | What changes | Status |
| --- | --- | --- | --- |
| `Run/RunVerifier.v`, `tools/wit2rocq.py` (from `../common/tools/wit2rocq.py`) | `Run/RunVerifier.v` | the BLS fixture's two spends; `main_top` (BLS has no export, D-A-33); the witness by name (`w0.json`, D-A-34) | proven (runs) |
| `Pairing/Relations.v` | `Pairing/Relations.v` (from `ring_ops` on; the F_p2 helpers and constants are in `Base/Params.v`) | `pairing.relations` for BLS: D alone (no N), the ring ops `even`, `full`, `conj_full`, `conj_sub`, M-type lines times w³, additions D·(a_c + w)·l_B·l_C, window factors a − w, `last_relation`, `combine` with r2, `COMMIT` | proven |
| `Tests/RelationsTest.v`, `tools/rel2rocq.py` | same names | the BLS fixture's witness | proven |
| `Arith/Constants.v` | `Arith/Constants.v` | q (381 bits); ρ = p_s, n_s, R = ρ², C1 = −q⁻¹ mod ρ; `CRT_RANGE` = ρ·n_s; `FOLD` (A_t, B_t), t < 16 | proven |
| `Arith/Montgomery.v` | `Arith/Montgomery.v` | two Montgomery steps; both divisions exact; Z ≡ X·Y·R⁻¹ (mod q), with Z's bound; the fold keeps the residue | proven |
| `Arith/Blocks.v` | `Arith/Blocks.v` | rewritten after `fp.py`: two-word values, a term's 5 or 4 products, the columns, reduction, fold, `plus`/`minus`, `lin`, neg/sub with a multiple of q, the zero and equality checks, the 2^384 check | adapted (the zero/equality checks to come) |
| `Examples/FpMulCorrect.v` | `Examples/FpMulCorrect.v` | the pilot: one two-word product, generated by `tools/fp_mul.py` (D-A-07) | proven |
| `Tests/BlocksMain.v` | `Tests/BlocksExport.v`, and the justfile's `samples` list (nodes cut with `simpl2rocq.py --only`) | the blocks are `main`'s text, by conversion (whole functions, D-A-11) | proven |
| `Cert/IR.v`, `Cert/Decompile.v`, `Cert/Guards.v` | same names | `AWord` with two bounds (b0, b1); the block cases of `Blocks.v`; the 2^384 guard in place of `TOP2` | `IR.v` proven (with `BZero`, `BUnder`, `afacts`: D-A-25); `Decompile.v`, `Guards.v` replaced (`tools/ir2rocq.py`, `stepX_tighten`: D-A-11, D-A-13) |
| `Pairing/Bounds.v` | `Pairing/Bounds.v` | `B_STATE`, `KB`, `GB`, `R2B`, `RAW` (`pairing.folded`) | proven |
| `Functions/Eval.v`, `Functions/QChunk.v` | same names | `az_body` (a(z)) and `qchunk_body` | proven (written anew on `StepA.v`'s pattern, not copied: the bodies differ) |
| `Functions/StepD.v`, `Functions/StepA.v` | same names | the doubling and addition bodies (commit / takes g / last variants) | proven (`STEP_DG`, `STEP_DGE` in `StepDG.v`, D-A-15) |
| `Functions/Tighten.v` | (none: BN254's `Cert/Guards.v` did this in the checker) | the tactic `tighten`: a body's 2^384 checks give its input's tighter bounds (D-A-14) | proven |
| `Pairing/Bridge.v` | `Pairing/Bridge.v` | each body's spec is one `Relations.step` at z | proven (no `gfac`/`wmul`: D-A-16) |
| `Main/Steps.v`, `Main/Loop.v`, `Main/Bodies.v`, `tools/loop2rocq.py` | same names | 68 steps; kinds from `Base.Params.STEPS`; commits from `COMMIT` | proven |
| `Main/StepOk.v`, `Main/LoopInv.v`, `Main/Values.v` | same names | `step_ok` per body, `loop_inv`, `LINES`, `values_of`, `main_loop_ok` | `StepOk.v`, `LoopInv.v` proven (the shared bodies; `loop_upto`); `Values.v` proven (`main_loop_ok`) |
| `Main/Windows.v`, `Main/WinStep.v`, `Main/WinSteps.v`, `Main/WinLoop.v` | same names | factors a − w (no T6 compression, no κ); the window plan's steps | `Windows.v` adapted (`wcall_ok` proven); `WinProd.v` (new: PROD by the checker, D-A-18) proven; `WinStep.v` adapted (the 6 own bodies' g_D: `win1_ok` … `win67_ok`); `WinVal.v`, `WinSteps.v`, `WinLoop.v` proven (`steps_ok`, `loop_last`) |
| (none) | `Main/WindowsF.v`, `Main/WinStepF.v`, `Functions/T6.v` | not needed: no Frobenius additions, no T6 | – |
| `Functions/Words.v` | `Functions/Words.v` | `main` selects table entries by bits (8-bit digits); no `TOP2`; `BITS4`/`DIGIT4` added | proven |
| `Main/Setup.v`, `Main/SetupChecks.v`, `Main/SetupEnd.v`, `Main/Start.v` | same names | on-curve checks with `Base.OnCurve.on_g1`/`on_g2` (b = 4, b′ = 4ξ); powers of z, t(z), a_c, τ, the initial D; `END` | `Setup.v` proven (`setup_spec`, by `ir2rocq.py --sub`, D-A-23); `Start.v` proven (`main_start_ok`, D-A-24); `SetupChecks.v` proven (`main_on_curve`, D-A-25); `SetupEnd.v` proven (`main_end`, D-A-26) |
| `Main/Horner.v`, `Main/Final.v`, `Main/FinalMain.v`, `Main/Range.v` | same names | S = S_c + r·S_s; Q(z); M(z) = z¹² − 2z⁶ + 2; the end relations; the challenges; a_i < r | `Horner.v` proven (`horner_loop`, `combine_relations`); `Final.v`, `FinalMain.v` proven (`main_final_ok`, D-A-28); `Range.v` proven (`main_range`, `main_elems_low`, D-A-29) |
| `Main/Impl.v`, `tools/top2rocq.py` | `Main/Impl.v` | main's own text (`MainTop.v`, D-A-30); padding, binding, `main_impl` | proven (`main_impl`) |
| (none) | `Main/Export.v`, `tools/export.py` | not needed: no BLS export (D-G-08) | – |
| `CheckImpl.v` | `Check.v` | track A's theorems only | proven (53 entries closed) |

## Milestones

| # | Milestone | Level | Needs | Size (sessions) |
| --- | --- | --- | --- | --- |
| A1 | The missing jets; `main` translates | L0 | G0 | 1–2 |
| A2 | `main` runs in the model on the fixture | L0 test | A1 | 1 (the run may be long) |
| A3 | `Pairing/Relations.v` + differential test → **S1** | L3 spec | G0 | 1–2 |
| A4 | Two-word Montgomery + pilot | L1 | A1 | 2–3 |
| A5 | The two-word block library | L1 | A4 | 3–5 |
| A6 | The checker for two-word blocks (**gate**) | L1 | A5 | 2–3 |
| A7 | The loop's shape and shared bodies | L0 | A1 | 1–2 |
| A8 | Step specs, bridge, loop invariant, windows → `main_loop_ok` | L1→L3 | A3, A6, A7 | 3–5 |
| A9 | Setup: curve checks, start values, END | L1→L3 | A8 | 2–4 |
| A10 | Final: Horner, Q(z), the identity, the challenges, the ranges | L1→L3 | A9 | 2–4 |
| A11 | Padding, binding, `main_impl`, `CheckImpl.v` | L3 | A10 | 2–3 |

A3, A4 and A7 need only A1 (A3 needs only G0). Do A3 early so that track B is never kept waiting.

### A1: The missing jets; `main` translates (L0)

This milestone edits `../common/`, which A owns for this purpose only.

- [x] Add `scalar_negate`, `is_zero_64`, `fe_is_zero`, `scalar_is_zero`, `and_8` and `sha_256_iv` to
  `../common/theories/Simplicity/Jets.v` (their `jet_sem`, after Simplicity's spec and simplicity-sys 0.8's C), and
  to `../common/tools/simpl2rocq.py`'s table. Test the arithmetic ones by computation against Python, in a new
  file `../common/theories/Tests/JetTests.v` written by `gen_tests.py`.
  Done: `Jets.v` (constructors `ScalarNegate`, `ScalarIsZero`, `FeIsZero`, `IsZero64`, `And8`, `Sha256Iv`; lemmas
  `scalar_negate_word`, `scalar_is_zero_word`, `fe_is_zero_word`, `is_zero_64_word`, `and_8_words`,
  `sha_256_iv_unit`), `simpl2rocq.py`'s table, `gen_tests.py --jets` → `Tests/JetTests.v` (51 examples, the IV from
  the square roots of the first 8 primes), `just bls::jet-tests` (D-A-02).
- [x] `sig_all_hash`: decide how the model sees the transaction, for example as a field of the environment or as a
  section variable. **Log it as a decision**, since BN254's M7b needs the same jet. If BN254's session has already
  added it on `feat/rocq-proofs-bls`, merge that commit instead of writing a second one, and log that.
  Done: `jet_sig_all_hash` is translated as `Const 8 sighash` inside `Section Tx` with `Variable sighash : Z`
  (D-A-01). BN254's session has not added it.
- [x] Check that `just bls::translate` writes `Generated/Main.v` (move its output under `theories/Generated/`, in
  `gen-impl`), and that it compiles. Record the compile time. If the padding or the binding uses a construct
  the model lacks (`assertl`, `assertr`, hidden nodes), cut it out with `--sub`/`--only` as BN254 did, and log it.
  Done: `gen-impl` writes `Generated/Main.v` (26,039 definitions, none refused, nothing cut: `main` has no
  `assertl`, `assertr`, hidden nodes); it compiles in 147 s with 13.2 GB resident (14.1 GB peak), a 205 MB `.vo`,
  so only `prove-run` compiles it (D-A-03).
- [x] Record the sha256 of the translation of the shared step bodies, once A7 has found them (as BN254's
  `functions_sha256`).
  Done: `main` has named functions after all (D-A-10); `gen-impl` translates `BITS4, DIGIT4, AZ, STEP_A, STEP_D_,
  STEP_D, STEP_DG, STEP_DGE, QCHUNK, BITS8, DIGIT8` into `Generated/Functions.v` (3,830 definitions, 1.8 s) and stops
  unless their sha256 is `functions_sha256` (`1e5f1a90…`).

### A2: `main` runs in the model on the fixture (L0 test)

- [x] `gen-impl` writes the fixture's witness with `../../tools/groth16_snarkjs.py witness` (from
  `examples/multiplier_bls12381`'s `proof.json`, `public.json`, with `--leaves leaves.json` and the `--pad` that
  `tests/test_bls_example.py` uses), then translates it with `../common/tools/wit2rocq.py` into
  `Generated/Witness.v`.
  Done (2026-12-21): `gen-impl` writes `build/proofs/bls12-381/fixture.w0.json` (`pad := '134'`, the test's `PAD`;
  the tool: "the proof verifies; 134 blocks of padding, cost 147,136,929 mWU", 10 s) and `tools/wit2rocq.py`, a
  copy of `../common/tools/wit2rocq.py` that reads a witness by name (D-A-34), writes `Generated/Witness.v`: the 80
  values (`w_in`, `wl0`..`wl67`, `wq`, `wpsel`, `wpad0`..`wpad8`), `WITNESS` (name, value) and `SIGHASH`, the
  leaves' sighash (the harness's dummy, `9ef140b9…`). 812 kB, compiles in 2.5 s (0.66 GB).
- [x] `Run/RunVerifier.v` (copy): `main` accepts the fixture's witness, as the Bit Machine does. Run it by the
  `prove-run` recipe, not by `prove`. If the run takes more than about 60 minutes, stop it, log the time and the
  memory used, and leave this box as optional (a decision).
  Done (2026-12-21): `fixture_accepted : eval wit (main_top Witness.SIGHASH) VUnit = Some VUnit`, by
  `vm_compute`. The term run is `Generated/MainTop.main_top`, the one `main_impl` and `contract_sound` are stated
  about and whose CMR `Join/CmrMain.v` computes, not `Generated/Main.main` (D-A-33). The file's three runs take
  486 s and 2.66 GB peak (Log); `prove-run` compiles it after `Main.v`, it is not in `_CoqProject`.
- [x] The `_other_sighash` files are a second valid spend with another sighash (`tests/test_bls_example.py` runs
  both). `main` accepts it as well, with its own sighash.
  Done (2026-12-21): `gen-impl` writes `Generated/WitnessOther.v` the same way (sighash `43fde092…`);
  `other_accepted : eval wit_other (main_top WitnessOther.SIGHASH) VUnit = Some VUnit`, and, as the Bit Machine
  rejects it on the fixture's transaction, `other_rejected : eval wit_other (main_top Witness.SIGHASH) VUnit =
  None` (the binding).

### A3: `Pairing/Relations.v` and its differential test → S1 (L3 spec)

- [x] `Pairing/Relations.v` (copy from `ring_ops` on): `pairing.relations`, `last_relation`, `frob_w`,
  `frob_even`, `parities`, `combine` and `schedule`/`COMMIT`, over `ring_ops`, which gains `full` and `conj_full`.
  `num_ring z` is `pairing.NumRing`. It imports `Base.Params` (the F_p2 helpers, `XI`, `FROB*`, `FROB_W`, `STEPS`)
  and `Base.Zp`, and nothing else from BLS12381.
  Done: `values`, `ring_ops` (+ `rfull`, `rconj_full`), `end_point`, `step`, `xpow`, `frob_w`, `frob_even`,
  `last_relation`, `relations`, `combine_rels` (r and r2 given), `parities`, `num_ring`, `deg_ring`, `shape`,
  `schedule`, `COMMIT` (written out), `commit_schedule` (= `schedule 171`), `commit_shape` (104 relations, degree
  158), `commit_count` (33 committed). It imports only `Base.Params` (D-A-04). 0.9 s.
- [x] `tools/rel2rocq.py` (copy) and `Tests/RelationsTest.v`: on the fixture's witness, the relations at z and their
  combination S are the generator's.
  Done: `relations_fixture`, `relations_fixture_length`, `combine_fixture`, `steps_fixture`
  (`Generated/RelTest.v`: 8 s; `Tests/RelationsTest.v`: 30 s; `rel2rocq.py`: 5 s).
- [x] **Publish S1:** commit, then write `Published for track B: Pairing/Relations.v at <hash>` under **Resume
  here**. After that, changes to `Relations.v` only add to it. A change to an existing definition is a decision
  entry plus a request to track B.
  Done: published at `c47f2f3` (2026-12-10).

### A4: Two-word Montgomery and a pilot (L1)

- [x] `Arith/Constants.v` (copy): q (it must equal `Base.Params.p`, by reflexivity), C1, the CRT constants, `FOLD`
  (the 16 pairs (A_t, B_t), with A_t + B_t·ρ ≡ t·2^252 (mod q) by computation), and the word facts.
  Done: `q_eq`, `q_split` (q = Q0 + Q1 ρ), `C1_spec`, `C3_spec`, `R_inv_spec`, `fold_table_ok` (the 16 pairs: A_t <
  2^250, B_t <= FOLD1 < 2^132, A_t + B_t ρ ≡ t 2^252 mod q), `FOLD0_bounds` (< 2^253), `fold_room`, `ns_lt_ps`.
- [x] `Arith/Montgomery.v` (copy): the two-step reduction. Both divisions are exact; the result is
  Z ≡ X·Y·R⁻¹ (mod q); the bound on Z is the one fp.py's docstring gives. The fold keeps the residue, and after
  it the first word is below 2^253 and the second below 2^137.
  Done: `reduce2` (the jets' computation on the columns' residues, in `Fp._reduce`'s order), `reduce2_spec`
  (Z ρ² = c0 + 2^128 h + ρ c1 + ρ² c2 + ρ² z + (m + m2 ρ) q; both divisions exact through `step_exact`, `div_rho_exact`),
  `reduce2_words` (Z0 < ρ, Z = Z0 + Z1 ρ <= `red_zmax`), `reduce2_mod_q` (Z ≡ (…) R⁻¹ + z), `fold2_spec` (Z0' =
  Z0 mod 2^252 + A_t <= FOLD0, Z1' = Z1 + B_t <= Z1 + FOLD1, same residue). The hypotheses are `Fp._plan`'s
  bounds (`red_tmax`, `red_t2max` < n_s, `red_zmax` < ρ n_s). Z1' below 2^137 follows from the operands' bounds:
  A5's blocks state it (D-A-05). All closed, 0.5 s.
- [x] Pilot `Examples/FpMulCorrect.v`: cut the smallest product out of `main` (or generate one with fp.py), then
  prove that it accepts exactly the right words, as BN254's `fp_mul_correct` does.
  Done: `fp_mul_correct` (both directions, closed): the program of `tools/fp_mul.py` accepts exactly two elements
  below 2^384 with fe(a)·fe(b) = fe(E). Lemmas: `n86_eval`, `core_eval` (the reduction's stages compute
  `reduce2_lanes` on any lanes), `lanes_eval`, `zero_flag_spec`, `plan_bounds`, `body_input`, `n71_eval`;
  `fp_mul_accepts_w0`. 9.5 s.

### A5: The two-word block library (L1)

- [x] `Arith/Blocks.v`: values, then products (the column sums in CRT form, the split of Y0, the 4-product term for
  small first words, `reduce`, `fold`). Each lemma gives both words, their bounds, and the element mod q.
  Done: `Arith/Blocks.v` (the fixed parts: `core_eval`, `fin_eval`, `fold_eval`) and `Arith/Dot.v` (`dot_t`,
  `tree_eval`, `lane_eval`, `zl_eval`, `dot_spec`) (D-A-11).
- [x] Linear blocks: `lin`, `plus`/`minus` after a reduction, `neg`/`sub` with a multiple of q whose words exceed
  the operands', and the blocks that use `scalar_negate` (the negated columns).
  Done: `lin_t`, `lin_spec`, `lin_value` (`Fp._lin`'s word path, the only one `main` uses); subtracted products and
  values are part of `dot_spec`.
- [x] Checks: the zero check (on a reduction with `fold=False`), equality, the 2^384 check (`is_zero_64` on the top
  half of the second word), `lt_const` for a_i < r, `fe_is_zero` and `scalar_is_zero` where `main` uses them.
  Progress: the 2^384 check: `Blocks.topz_t`, `topz_eval`, `topz_ok` (any path to the word, 2026-12-14).
  Done in later boxes, ticked 2026-12-21 (D-A-35): the zero check is `BZero` (`Cert/IR.v`: `zero_flag`,
  `zero_check_sound`), used by the setup (`Main/Setup.v`, `Main/SetupChecks.v`: `main_on_curve`) and the final
  identity (`Main/FinalMain.v`: `main_final_ok`); equality is a zero check of the difference (`fp.py`'s
  `eq_check`); the 2^384 check is `Blocks.topz_ok` (`Main/Range.v`: `main_elems_low`); `lt_const` is
  `../common/theories/Cert/LtConst.v`'s `lt_const_spec` (`Main/Range.v`: `main_range`). BLS's `fp.py` has no
  `fe_is_zero`/`scalar_is_zero`: `main` does not use them.
- [x] `Tests/BlocksMain.v`, with a `samples` list in A's justfile section (as BN254's): definitions cut from `main`
  *are* the blocks, by conversion.
  Cover every block kind that `main` uses; list any kind that is left out.
  Done differently: whole functions, `compile ir_<F> = <F>` by conversion, the IR written by `tools/ir2rocq.py`
  (`ir_STEP_D__text`). Every `dot`/`lin` of a function is then `dot_t`/`lin_t` of its parameters.

### A6: The checker for two-word blocks (L1, gate)

- [x] `Cert/IR.v` (copy): `aval` with `AWord2 (b0 b1 : Z) (f : pexpr)`; one `blk` case, one `acheck` case and one
  soundness case per A5 block; `acheck_sound`.
  Done: `AElem b0 b1 f`, `BDot`, `BLin`, `BKonst`, `BAny`; `dcheck` recomputes `Fp._plan`'s conditions;
  `dcheck_sound`, `lcheck_sound`, `acheck_sound` (partial correctness: a block may fail), closed.
- [x] `Cert/Decompile.v` (copy): `decompile` for the new templates (do not let it grow; use `decompile_ck`), and
  `Cert/Guards.v` (the 2^384 guard, `guards_sound`).
  Replaced by `tools/ir2rocq.py` (D-A-11). The 2^384 checks are `BAny` in the IR; their meaning (the second words
  below 2^128) is taken where a body's input is checked (A8), with A5's check blocks.
- [x] **Gate:** a doubling body that does not commit must check by `vm_compute` in a few seconds. Record the time.
  If it is far slower, decide what to do (split the body, cache sub-results, or something else) and log the
  decision before A8.
  Passed: `acheck ir_STEP_D_` succeeds by `vm_compute` at once (D-A-12).

### A7: The loop's shape and its shared bodies (L0)

- [x] `tools/loop2rocq.py` (copy) and `Main/Loop.v`, `Main/Steps.v` (copy): the 68 steps rebuild the program's loop;
  step k is of kind `STEPS[k]` and commits as `COMMIT[k]`.
- [x] `Main/Bodies.v` (copy): the distinct bodies (one per `fn_of` value), and that each step uses its body. Write the
  number of distinct bodies here.
  Done: 3 shared bodies, `n7159` (D, no commit, `STEP_D_`, 31 steps), `n11830` (D, commit, `STEP_D`, 27 steps),
  `n11822` (A without windows, `STEP_A`, steps 4 and 51): `body_d_`, `body_dc`, `body_a`. 6 steps have their own
  body (computed arguments): 1, 8, 18 (additions with windows), 63, 65, 67 (committing doublings with window
  factors; 67 is the last): `main_loop_own`. `main_loop_term` (the list rebuilds `n25176`), `main_loop_kinds`.
- [x] `Pairing/Bounds.v` (copy): the generator's bounds.
  Done: `folded`, `KB`, `GB`, `R2B`, `UB`, `RAW`, `bD`..`bqz` as word pairs; `bounds_values` against the generator.

### A8: Step specs, bridge, loop invariant, windows → `main_loop_ok` (L1→L3)

- [x] `Functions/StepD.v`, `Functions/StepA.v` (copy): each body through `acheck` keeps `B_STATE`, and its words at
  z are one step of `Relations.step` (`ring` in `Base.Zp`).
  Done: `STEP_D__spec`, `STEP_D_spec` (`StepD.v`), `STEP_A_spec` (`StepA.v`), `STEP_DG_spec`, `STEP_DGE_spec`
  (`StepDG.v`), all closed; each from `STEP_X_ir`, `stepX_check`, `stepX_next`, `stepX_tighten`. The checks:
  `Functions/Tighten.v` (`tighten`, D-A-14). The specs are in F_q over the input's variables; that they are
  `Relations.step` is box 3 (`Bridge.v`), as in BN254 (D-A-15).
- [x] `Functions/Eval.v` (a(z)) and `Functions/QChunk.v` (Q's chunks), if `main` computes them in the loop's bodies.
  Done: `AZ_spec` (a(z) − z, `az_in` → `GB`; no checks), `QCHUNK_spec` (qz z^8 + q_0 + .. + q_7 z^7 → `bqz`; 8
  checks, `qchunk_tighten`), closed; 2.4 s and 3.6 s.
- [x] `Pairing/Bridge.v` and `Main/StepOk.v` (copy): each step keeps `linv`, and with it the transcript.
  Progress: `Bridge.v` done: `stepd_step`, `stepdc_step`, `stepa_step`, `stepdg_step`, `stepdge_step` (closed,
  6 s), with `run_any`, `run_commit`, `line_words`, `at_z`, `wfold`, `stepX_val`. `Main/StepOk.v` started:
  `sval`, `step_run`, `restv`, `run_keep`, `step_d_ok`, `step_dc_ok`, `step_a_ok` (closed, 1.1 s): the three
  shared bodies keep the state under `sval`, with the transcript's update and the tight leaf. The steps with
  their own bodies (windows) are box 5.
- [x] `Main/LoopInv.v` (copy): `loop_inv`, `shared_step_ok`.
  Done: `ksteps`, `tabs`, `tstep`, `leaf_low`, `pstep`, `linv`, `step_ok`, `loop_inv`, `leaf_ok`, `f12`,
  `pstep_one`, `pstep_two`, `shared_step_ok` (closed, 0.7 s).
- [x] Windows (copy `Main/Windows.v`, `WinStep.v`, `WinSteps.v`, `WinLoop.v`, simplified): the factor a − w of each
  window at its step; check whether τ and the tables are selected by bits (if so, copy `Functions/Words.v`).
  Done: the tables are selected by bits (`Functions/Words.v`, + `BITS4`/`DIGIT4`); `Main/Windows.v` (`wcall_ok`),
  `Main/WinProd.v` (the 6 PRODs through `acheck`), `Main/WinStep.v` (`win1_ok` … `win67_ok`), `Main/WinVal.v`
  (`wval_reven`, `wfold_gd`), `Main/WinSteps.v` (`body1` … `body67`), `Main/WinLoop.v` (`own_step_ok1` …
  `own_step_ok65`, `step67_ok`, `steps_ok`, `loop_last`), all closed; `LoopInv.loop_upto`.
- [x] `Main/Values.v` (copy): `LINES` (δ's fixed lines; the constants are checked against the key in J2),
  `values_of`, `main_loop_ok`.
  Done: `Main/Values.v` (`LINES`, `lines_low`, `values_of`, `leaves_typed`, `leaf_ok_all`, `own_a_ok`,
  `own_d_ok`, `main_steps_ok`, `main_loop_ok`), closed, 36 s.

### A9: Setup (L1→L3)

- [x] `Main/Setup.v` (copy): the setup is cut out of `main`, and the loop starts from it.
  Done: `Generated/MainSetup.v`, `Generated/IRSetup.v`, `IRSetup1.v` (`tools/ir2rocq.py --sub`), `Main/Setup.v`
  (`main_setup_shape`, `setup_split`, `l1_eval`, `setup_tighten`, `rest_check`, `setup_spec`), closed, 34 s.
- [x] `Main/SetupChecks.v` (copy, without the definitions that moved to `Base/OnCurve.v`): −A and C are on E
  (`Base.OnCurve.on_g1`, b = 4), and B is on E′ (`on_g2`, b′ = 4ξ).
  Done: `Cert/IR.v` (`BZero`, `BUnder`, `zero_flag`, `zero_check_sound`, `afacts`, `afacts_sound`, D-A-25),
  `tools/ir2rocq.py` (zero checks), `Setup.v` (`setup_rest_run`), `Main/SetupChecks.v` (13 s: `ck_facts`,
  `setup_checks_spec`, `setup_on_curve`, `main_on_curve`), closed.
- [x] `Main/Start.v` (copy): the start values at z (the powers of z, t(z), a_c and π(a_c), the initial D); then
  `main_start_ok`.
  Done: `Main/Start.v` (2.4 s): `ptrack`, `ptrack_ok` (D-A-24), `setup_mo`, `sr_st_ok`, `sr_run_ok`, `sr_rest_ok`,
  `setup_linv`, `loop_end`, `setup_loop_ok`, `input_of`, `rho_of`, `input_matches`, `main_start_ok`, closed.
- [x] `Main/SetupEnd.v` (copy): the `END` values (pe, po, r4, r, z12, XE, YE), and τ selected → `main_end`.
  Done: `Generated/IRSetupEnd.v` (justfile `setup_post_path`, `setup_post_opaque`), `Main/SetupEnd.v` (30 s):
  `eval_ttail`, `eval_bshp`, `pden_abstr`, `en_out_ok`, `sel_eval`, `tau_matches`, `setup_end_spec`, `main_end`, closed.

### A10: Final (L1→L3)

- [x] `Main/Horner.v` (copy): after the loop, `se` and `so` are the Horner sums of S_c and S_s in r2, so
  S = S_c + r·S_s.
  Done: `Main/Horner.v` (0.5 s): `pstep_fst`, `step_rels`, `hstep`, `hsum`, `hinv`, `horner_fold`, `horner_loop`,
  `combine_rels_hsum`, `combine_relations`, closed.
- [x] `Main/Final.v`, `Main/FinalMain.v` (copy): Q(z) from `wq`'s chunks; the zero check of S(z) − Q(z)·M(z); the
  end relations (x and y of −ψ(B), conj(P) − P); r and z recomputed with SHA-256 from the transcript →
  `main_final_identity`, `main_final_hashes`.
  Done: `Generated/MainFinal.v`, `Generated/IRFinal.v`; `Main/Final.v` (`id_identity`, `qz_chain`, `final_hashes`,
  `final_id_run`); `Main/FinalMain.v` (`q_value`, `chunk_w`, `chunk_u`, `qzv_peval`, `fin_matches`, `final_alg`,
  `end_vals_main`, `main_final_ok`: identity and hashes in one theorem), closed.
- [x] `Main/Range.v` (copy): a_i < r; and every witness element is below 2^384.
  Done: `Generated/MainRange.v`, `Main/Range.v` (`lt_const_spec`, `n25909_eq`, `main_range`, `elems_low_gen`,
  `main_elems_low`), closed. Q's elements: `main_final_ok`; the committed leaves': `leaf_low`.

### A11: Padding, binding, `main_impl` (L3)

- [x] Padding: the `wpad*`/`wpsel` part succeeds or fails independently of the check, and changes no value the
  check reads (read `fflonk.verifier.Padding` first).
  Done: `tools/top2rocq.py`, `Generated/MainTop.v` (`main_top`: main's own text, its setup, loop, final and range
  parts the constants proven about them, D-A-30); `Main/Impl.v`: `main_top_shape`, `wnames`, `eval_names`,
  `pad_names` (the padding reads only wpsel, wpad0 .. wpad8), `pad_indep` (nor main's input), `main_top_run`, closed.
- [x] The binding: `root_check` with `sig_all_hash` (from A1): the public input is the leaf bound to the
  transaction. Each witness node is used once in the tree unfolding (by computation), so the environment by name
  is sound.
  Done: `Main/Impl.v`: `bits_tac`, `encode8_tree`, `enc_low`, `mask_eval`, `words_mod`, `compress_mod`, `sha256_64`,
  `sha_block_words`, `sha_block_pad`, `bound_x`, `main_bind_spec` (X = SHA-256(sighash ‖ e) mod 2^253), closed.
  The "used once" check is not needed (D-A-30).
- [x] `Main/Impl.v` (copy): `main_impl`: acceptance implies the curve checks, a_i < r, the committed words below
  2^384, combine of the relations at z = Q(z)·M(z), r = SHA(transcript), z = SHA(r, Q), and the binding. Its
  assumptions on the witness's types are as in BN254 (`words_ok`, `leaves_typed`). State it with the names of
  `Base/` and `Pairing/Relations.v` only, so that J1 can compose it with B's theorems.
  Inputs from track B (D-A-21): `main_impl`'s facts about the values v should also give, or name the lemma
  that gives, R-B-02 (the witness's shape: `sizes_ok v`, `length (vac v) = 6`, `map length (vwin v) =
  Degree.WIN_PLAN`, Q's 152 coefficients) and R-B-03 (`Sound.links`: `vP v` = −A, `vB v` = B, `vC v` = C, the
  windows' a's = the key's table entries at x's digits and τ's = the top window's entry, the lines = `k_lines
  c`). Both stated on Z with `Base/` and `Relations.v` names; what needs B's types (a6, psi6, `kconst`) is J1's.
  Done: `Main/Impl.v` (2.2 s): `check_split`, `eval_take_iden`, `input_rz`, `inputs_ok`, `impl_spec`, `main_impl`
  (closed); for R-B-02/03: `WIN_COUNTS` (B's `WIN_PLAN`'s text), `f_of_length`, `win_of_length`,
  `main_values_shape`, `main_values_links`, `q_coefs_length` (D-A-32).
- [x] `CheckImpl.v` (copy `Check.v`'s pattern): `Print Assumptions` of the main theorems prints "Closed under the
  global context". Run `just bls::prove` from clean and record the time. **Track A done:** tell the coordinator
  in **Resume here**.
  Done: `CheckImpl.v`: 53 `Print Assumptions` (A3–A11, ending with `main_impl`), all "Closed under the global
  context" (the file takes 68 s). `just bls::clean && just bls::prove`: 103 files, green, 8 min 42 s wall (1533 s CPU, make -j), on 2026-12-17.

## Decisions

The decisions behind the split are D-G-01..D-G-09 in `roadmap.md`; the toolchain and G0's are D-G-10..D-G-13.

- D-A-01 (2026-12-10) **`sig_all_hash` is the constant word `Const 8 sighash`, in a section `Tx` with `Variable
  sighash : Z`.** Options: (a) a field of the environment (`Term.v`'s `env` and `eval` change); (b) a jet
  constructor carrying the hash, `SigAllHash (h : Z)`, written in a section; (c) the jet as the existing `Const`
  of a section variable. The jet's type is ONE -> TWO^256 and its value depends only on the transaction, so on
  its only input it is that word, and `Const 8 x` evaluates to it on `VUnit` (and fails otherwise, as an
  ill-typed input would). Tried (b) first: `common/theories/Cert/Lift.v`'s `jet_eq_dec` (`decide equality; apply
  Nat.eq_dec`) fails on a `Z` argument ("Unable to unify sumbool (@eq nat ..) with sumbool (@eq Z h h0)"), and
  `Lift.v` is not A's to edit; (a) changes `Term.v`, which every BN254 proof unfolds. Chose (c): only
  `simpl2rocq.py` changes. After the section, the definitions that use the jet (in `main`: `n25910` and the ones
  above it) take `sighash` as their first argument, so a theorem about `main sighash` holds for every
  transaction. `--outside` refuses to leave out a definition that reads it. BN254's M7b can use the same.
- D-A-02 (2026-12-10) **The six jets read their input as the C does, and are tested by `gen_tests.py --jets`.**
  Checked against rust-simplicity's `simplicity-sys` 0.9.0 C (`jets-secp256k1.c`, `jets.c`; the roadmap says
  0.8, the 0.9 sources are the ones on this machine, `../rust-simplicity`): `read_scalar` reduces mod n_s,
  `read_fe` mod p_s, so `scalar_is_zero a` is `a mod n_s = 0` and `fe_is_zero a` is `a mod p_s = 0`;
  `scalar_negate a` is `(−a) mod n_s`; `sha_256_iv` writes the 8 IV words, one 256-bit word (Sha256.v's `IV`);
  `and_8`, `is_zero_64` are the `AND_`/`IS_ZERO_` macros. `JetTests.v` is listed in A's `_CoqProject` block and
  rewritten by `just bls::jet-tests` (`../common/justfile` is not A's). `Sha256Tests.v` is unchanged by the new
  generator (checked by `cmp`). The generated BN254 modules are unchanged by the new translator (compared from
  line 2 on: line 1 holds the source path, which differs between worktrees).
- D-A-03 (2026-12-10) **`Generated/Main.v`, the whole of `main`, is written by `gen-impl` and compiled only by
  `prove-run`.** It compiles in 147 s and needs 13.2 GB resident (14.1 GB peak) for a 205 MB `.vo`: on this 24 GB
  machine, every `prove` from clean would pay it, and two tracks building at once could run out of memory. As in
  BN254 (`Verifier.v` only in `prove-run`), the proofs use parts cut with `--only`/`--sub`. `prove-run` compiles it
  with `rocq compile` (it is not in `_CoqProject`, because `prove` builds every `bls12-381/` line). A2 decides how
  `Run/RunVerifier.v`, which needs it, is listed.
- D-A-04 (2026-12-10) **The port of `pairing.relations`.** Only the check with B a variable point (`lines_b`, B
  fixed, serves fflonk: D-G-08). `values` has `vf` (the committed f, 12 coefficients, [] elsewhere) in place of
  BN254's `va`, and `vwin` as the a's of each step's factors. The state carries `lfl`, the last committed value,
  for `last_relation`'s conj(f). `combine_rels` takes the elements r and r2 (from_mont of the challenge's word and
  of its low 128 bits, `pairing.combine`); that they are made so from the word is A10's. `frob_w` starts from its
  first term, as the generator (BN254's from `k 0`). `COMMIT` is written out, and `commit_schedule` proves it is
  `schedule 171` over `deg_ring` (a port of `DegRing` and `_shape`). It imports `Base.Params` only (`Base.Zp` is
  not needed: the constants 2 and 3 replace BN254's `half3`).
- D-A-05 (2026-12-10) **`reduce2` is the jets' computation on integers, one function for every variant.** It
  takes the exact columns c0, h, c1, c2 and the added value z and reads only their residues (`x mod ρ`, `x mod
  n_s`), with `fadd`/`fmul`/`sadd`/`smul`/`sneg` for the jets, in the order of `Fp._reduce`'s stages a–e and
  `_finish`. A reduction without h (`has_h` false) or without z (`has_z` false) is `reduce2` with h = 0 or z = 0:
  A5 shows the shorter text computes the same words. The hypotheses are the generator's own bounds (`Fp._plan`:
  t_max, t2_max < n_s, z_max < ρ n_s), so A5 discharges them with the bounds `fp.py` computes. `fold2` selects
  (A_t, B_t) by t = Z0 / 2^252 (the program selects by the top 4 bits: A5). Rejected: one lemma per variant
  (BN254's `reduce` had one shape only). Note: n_s < ρ, so a word below ρ is not always below n_s.

- D-A-06 (2026-12-10) **`reduce2` is `reduce2_lanes` on the residues, and a generated reduction is proven equal to
  `reduce2_lanes` on any lane words.** First tried: evaluate the pilot's whole product (`n86`) symbolically on four
  witness words in one go (`cbn [eval]` and rewriting each jet). It stopped where b0 is read both whole and in
  halves (a `match encode 8 b0` that `cbn` cannot reduce, and no Ltac pattern for it), and once that was fixed
  the integer expressions grew by copying through each stage (61 s for the first Montgomery step, Z1 printed over
  thousands of lines), too large to compare with `reduce2`. Chose: split n86 into its stages (`parts`, by
  `match` on the generated term, so nothing is copied by hand), give the tree of products its own lemma (split b0,
  then join the halves with `join7`), and prove the reduction's stages over ten variables, `core_eval` (about
  4 s, `reflexivity` after the jets are rewritten). This is the trap "state lemmas for any input". `reduce2_lanes`
  takes the ten lane words; `reduce2` applies it to `x mod ρ`, `x mod n_s`, and `Montgomery.v`'s proofs are
  unchanged. A5's block lemmas will use the same split.
- D-A-07 (2026-12-10) **The pilot program is written by `tools/fp_mul.py`, a new track A tool, with `fp.py`'s own
  blocks.** Options: cut a product out of `main` (its products are inside the step bodies, with folds, sums and
  shared environments: hard to isolate), or generate one as BN254's `examples/fp_mul.py`. Chose to generate:
  `w_in` is two elements; `topz` (the 2^384 checks, as `PairingCheck.topz`) for both; then `fp.zero_check(fp.dot([(a,
  b)], minus=[E], fold=False))`, so the program uses the cut of b0 into halves (h), a subtracted constant (the z
  lanes and the offset OFF0), both Montgomery steps and the zero check. The fold is left to A5 (its own test).
  `gen-impl` writes `build/proofs/bls12-381/fp_mul.simpl` and `Generated/FpMul.v` (88 definitions, 77 jets).
- D-A-08 (2026-12-11) **Closed parts of a generated term are proven by `vm_compute`, not by `sym_eval`.** The z
  lanes of the pilot are constants only (E − E): `sym_eval` took 30 s on them (each jet rewritten on closed
  constants, with bound side goals); `vm_compute` on the whole goal takes under 1 s, as the term does not read
  its input. `sym_eval` stays for terms that read symbolic words. The pilot went from 39 s to 9.5 s.
- D-A-09 (2026-12-11) **`Generated/MainLoop.v` (the loop, 18,059 definitions) is in `prove`, with its constants.** Its
  7.1 MB are 16,640 constants, almost all the window tables (8-bit windows of a 255-bit input, 256 entries of
  six coefficients); the definitions themselves are 450 KB. It compiles in 122 s with 10.6 GB resident, once per
  clean build. Considered: a separate module for the constants (the same cost, only moved), or keeping the loop
  out of `prove` like `Main.v` (D-A-03; but A8's theorems need it). Chose to keep it; `prove` has no other large
  file, so `make -j` stays within 24 GB.
- D-A-10 (2026-12-11) **`main` has named functions; the roadmap's "It has no named functions" was wrong.** `main` defines
  `BITS4, DIGIT4, AZ, STEP_A, STEP_D_, STEP_D, STEP_DG, STEP_DGE, QCHUNK, BITS8, DIGIT8` and the padding's `PADW*,
  PAD0..PAD8`. So the BN254 plan holds as it was: the step functions are proven once each (A8), and their text is
  pinned by `functions_sha256` (A1's last box). The loop's module leaves them out (`--outside`).

- D-A-11 (2026-12-11) **A5/A6's design: blocks as text written from parameters, proven once for any operands; a
  function's IR written by a Python tool, checked by conversion.** A `dot` is a variable part (the operands' tree,
  the lanes, the z lanes: `Arith/Dot.v`, generic lemmas by induction as BN254's `crt_dot_spec`) and fixed parts
  that depend only on (h, z, fold) (`Generated/Cores.v`, proven once over variables in `Arith/Blocks.v`, as the
  pilot's `core_eval`). Considered: (a) a reflective abstract interpreter on Simplicity terms with polynomials
  mod ρ, n_s, q (no text to reproduce, but exact divisions and the fold's case tree need path-sensitive
  reasoning: a larger proof); (b) BN254's Rocq `decompile` (parsing the dot's tree, lanes and z lanes back into
  parameters is long and brittle). Chose the template approach with the parameters recorded by the generator
  itself (`tools/ir2rocq.py`, to come): the tool cannot make a wrong proof, because `compile ir = F` is checked by
  `reflexivity`. Traps met: `apply` of a lemma with a different shape (`0 <= ?x mod 2^128 < _` against a
  variable) made the unifier reduce a modulus for minutes (bounds now by goal shape, `bnd`); `rewrite <-
  !lemma` loops when the result matches again; `exact H` where H differs from the goal only by convertible
  witnesses unfolded `encode 8` (24 s; use `eexists` from H).

- D-A-12 (2026-12-11) **The A6 gate passes: `acheck` on `STEP_D_`'s IR succeeds by `vm_compute` at once.** The
  BN254 gate's question (is a checker fast enough on a doubling body?) is answered without splitting or caching:
  the IR is 6 KB, `compile ir_STEP_D_ = STEP_D_` checks in 0.2 s and `acheck` returns at once, with the new
  state's bounds equal to `Fp._plan`'s. So the A8 plan stays BN254's: one checker run per step function.

- D-A-13 (2026-12-14) **A body's 2^384 checks are a `stepX_tighten` lemma per function, not BN254's `guards`/`tighten`
  in the checker.** The checks are `BAny` at the head of the IR (D-A-11), so `acheck` assumes their result (λ's
  second words below 2^128, the `UB` bound) in `stepX_in`. `stepX_tighten`: if the body succeeds on `stepX_raw`
  (the same input, λ's words only below 2^256), the input matches `stepX_in`; its proof reads the checks' success
  from `IR.eval_first`/`eval_pair_some` and the bound from `Blocks.topz_ok` (the check's text is `topz_t P` for
  the path P to the word, by conversion). Considered: BN254's `guards` in the checker (a new IR case, the
  checker's soundness proof grows); here each body has one or two checks, at a fixed place, so the lemma is 15
  lines. The specs (`stepd_spec`) are in F_q over the input's variables, as BN254's; `Relations.step` comes in
  `Bridge.v`.
- D-A-14 (2026-12-14) **The checks are proven by one generic tactic, `tighten` (`Functions/Tighten.v`), which finds
  each check's word itself.** D-A-13's `stepd_tighten` named the path to each word by hand (`fun t => Take (Drop
  ..)`); the committing bodies have 14 checks and `QCHUNK` 8, so that does not scale. `tighten`: `checks_of` splits
  the run's checks into one hypothesis each (`eval_first`, `eval_comp_some`, `eval_pair_some`); `destr_matches`
  turns the raw input into a tree of `elem X0 X1` (`matches_pair_inv`); `topz_fact` unfolds a check term, evaluates
  its first selector on the input with `cbn [eval elem]` until it stops at `encode 8 Y`, and applies
  `Blocks.topz_ok2` with that Y; `rebuild` proves the tight input's `matches` element by element. Inputs are
  written once with the leaf's bound as a parameter (`stepdc_gen lb`), so raw and tight differ only there.
  Trap: `cbn [matches]` on a `matches` of a variable reduces every nested `APair` into raw `match`es, so the
  tactic uses the lemmas `matches_pair_inv`/`matches_pair_intro` instead; `cbv [fst snd]` turns `fst KB` into a
  `let`, so `fst`/`snd` are left to `cbn`.
- D-A-15 (2026-12-14) **`STEP_DG` and `STEP_DGE` are in their own file, `Functions/StepDG.v`; the specs stay in F_q
  over the input's variables.** BN254 had no doubling with a window factor (its factors came in additions and
  in Frobenius steps), so it has no file to copy. `StepD.v` already takes 35 s; the two bodies with 14 checks
  each take 53 s more and 3 GB, so a separate file keeps `make -j` parallel and each file's memory low.
  `stepdg_core` holds the values the two share (se', x', y', D^2 g_D l_B l_C); `fe_at`, `fo_at` are f's even
  and odd parts at z. As in BN254, the link to `Relations.step` (`num_ring z`, the lines from `LINES`) is
  `Pairing/Bridge.v`'s, not the body files'. `STEP_A` always commits (`COMMIT` commits every addition) and
  takes (xB, yB, g_D): one variant only.
- D-A-16 (2026-12-14) **The bridge takes a step's window product as a hypothesis, `wfold z wins D0 ≡ D0' · g_D`,
  instead of computing g_D inside the lemma (BN254's `gfac`, `wmul`, `wfold_start`).** In BLS12-381 the factors
  are a − w (one value each, `AZ`), not pairs (N, D) with an odd/even w rule, and the program multiplies them
  into g_D in the loop's text before the call (`win_factors`), at additions starting from cp. So the bridge
  states what the body needs (D·g_D, or D²·g_D at a doubling) and the loop's proof (box 4/5) shows that its g_D
  is `wfold`'s product (from `AZ_spec` and the products between the calls). `stepa_step` covers both the
  additions without windows (g_D = cp) and with them. Rejected: copying `gfac` (its N/D pairs and the odd count
  rule have no BLS counterpart).
- D-A-17 (2026-12-14) **A `matches` of a pair is split and built only through lemmas stated over abstract shapes
  (`Tighten.matches_pair`, `matches_pair_inv`, `matches_pair_intro`), never by `destruct`, `cbn [matches]` or
  `split` on it.** `Main/StepOk.v` took 147 s, all of it the kernel at `Qed` (`run_keep` 98 s, `step_d_ok` 49 s;
  every tactic was fast). Found by bisection in scratch files: each weakening alone checks in 0 s; neither the
  `Section`, nor `destruct run; try contradiction`, nor `wk`'s `reflexivity`/`lia` steps matter; splitting the
  hypothesis `matches rho (VPair ra rc) step_run` with `destruct` does. Its parts then have, for the kernel,
  types with the `matches` fixpoint unfolded, and their later uses against the constant `matches` make the
  kernel unfold and compare large terms. Through `matches_pair_inv`: 0.006 s. Tried before without effect:
  syntactic `reflexivity` goals in `wk`, `Z.le_refl` for `b <= b`.
- D-A-18 (2026-12-14) **A step's window product (PROD) goes through the checker, cut out of the step's body and of its
  IR by one `match`; the windows (selection and `AZ`) are proven by hand.** In BN254 the factors' products were
  in `fin`, also checked by `acheck`; here they sit inside each own body, between the windows' `AZ` calls and
  the step function's call. Options: (a) a checker case for calls with a known spec (`AZ` as a block): the
  checker and its soundness grow; (b) PROD by hand with `Dot.dot_spec` per product: 7 products a step, long;
  (c) `ir2rocq.py --loop` writes each own body's IR (`Generated/IRLoop.v`, its bodies only: the steps' text
  `comp (pair prev leaf) body` would inline the whole loop before them, 575 KB), and Rocq cuts PROD out of both
  by `match` (`prod_a`/`tprod_a`, `prod_d`/`tprod_d`) with `cbv delta [one name]`, so `compile` is checked on
  PROD only (0.5 s; on the whole body 69 s at `Qed`, the tables being normalized too). Chose (c). The window
  values enter PROD with `AZ`'s exact bound `azb` (`Eval.az_state` now keeps it; `GB` is too loose for the
  products' plan).
- D-A-19 (2026-12-14) **The last step (67) gets its own invariant, after `loop_inv` is cut at 67 steps.** Step 67
  (`STEP_DGE`) leaves the state (fe, fo, se, x, y), so `linv` (which reads (D, se, x, y)) cannot hold after
  it. Options: (a) one `linv` with a case for the last shape (every step lemma would carry it); (b) the fold
  over the first 67 steps with `linv` (`loop_inv`'s proof already shows each prefix), then step 67 alone into
  `linv_last`. Chose (b): BN254's end (`step86_ok`, `step87_ok`) is also proven apart. `StepOk.step_dgew_ok`
  states step 67's result under [fe; fo; se r2 + rel; x'; y'; so r2 + crel], with fe + fo ≡ D' and fe − fo ≡
  `rconj_full` of the last committed value, what `Relations.last_relation` reads.
- D-A-20 (2026-12-16) **The own steps' `step_ok` comes from two generic lemmas, `own_a_gen` and `own_d_gen`, that
  take the step's body lemma (`WinSteps.bodyN w`) and WIN lemma (`WinStep.winN_ok w`) as premises; each own
  step is one `exact`.** Options: (a) five copies of one proof, as `shared_step_ok`'s cases; (b) generic lemmas
  over the body, WIN, δ constant term, window count and `rhoN`. Chose (b): 30 lines a step less, and the
  generic proof sees `rhoN` as a variable. The windows' values enter as `nth n (vwin v) [] = map ent_a (wents
  wtqN X)`: `wtqN` lists each window's table and byte path, and `rhoN_map` checks it against `winsN` by unfolding
  only the lists (`cbv [map seq rhoN nth app wents wtqN fst snd wv]`, `tleaf6` stays folded). Trap found: in
  the concrete `step67_ok`, `f_equal` on `(D·D·P) mod p = (D·D·gdv) mod p` hung (killed at 500 s; it tries to
  close the subgoals by conversion, and gdv unfolds to the tables' `tleaf6`); `apply (f_equal (fun t => t mod
  p))` takes 0 s. In the generic lemmas `f_equal` was harmless (rhoF abstract). Also: `loop_inv` is now the
  corollary at 68 of `loop_upto n` (any n ≤ 68), which `loop_last` uses at 67 (D-A-19).
- D-A-21 (2026-12-16) **Track B's requests R-B-02 and R-B-03 are recorded as inputs to A11's `main_impl`, stated on
  Z with `Base/` and `Relations.v` names.** They were written in `roadmap-math.md` on 2026-12-16 and never
  recorded here. A cannot import B's files (`a6`, `psi6`, `Keys.Constants.kconst`, `WIN_PLAN`'s home
  `Algebra/Degree.v`), so `main_impl` will give: the values' shape (counts and lengths, as Z lists), P = −A, B,
  C as the witness's points, the windows' entries as the tables' words at x's digits, the lines as `LINES`;
  the steps from those to B's forms (`map length (vwin v) = WIN_PLAN` by computation, entries = `psi6` of the
  key's) are J1's. Asked by: the coordinating session's task for this session (2026-12-16).
- D-A-22 (2026-12-16) **`Values.v`: a leaf's type is a list of elements (`cleaf es`, 14 elements of two 256-bit
  words, `wel`), λ and f are their values `efe`; a line constant is the 2048-bit word of `Const 11 x`, read
  through `Windows.ent`'s first four elements.** BN254's leaves were trees of single words with 8 named
  existentials; here 28 words would make 28. `cleaf es` keeps the tree's shape (λ's pair, then `els`' balanced
  trees of 8 and 4 for f) and `cleaf_at` reads it under any valuation with `efe (nth i es VUnit)` at 23 + i
  (`stepdc_val`, `stepa_val`, `stepdg_val` alike). The own steps' δ constants are found in their bodies by one
  pattern (`kd_of`: the last argument of the step function, at additions and doublings), so `LCONSTS` covers
  all 68 steps as in BN254. `encode 11 x` is split by `Windows.encode_ent` (no new division lemma). The bound
  `UB` asks each constant element's second word ≤ 2^128 − 1: `lines_low` checks it on the 68 constants.
- D-A-23 (2026-12-16) **The setup goes through the checker on track A's IR (`ir2rocq.py --sub`), from after its first
  layer, with τ's `AZ` call, the collected checks and END kept `BAny`; the first layer and the input's 2^128
  bounds are proven by hand.** Options: (a) BN254's `decompile` and `sh2` (BLS has no `decompile`, D-A-11); (b)
  `ir2rocq.py` on the subterm. Chose (b): `ir2rocq.py --sub NAME DEF PATH OPAQUE,..` emits DEF's subterm at PATH
  with the OPAQUE paths as `BAny`; `compile ir = setup_rest` by `reflexivity` (0.3 s), and `acheck` succeeds at
  once. The first layer cannot be checked: its dots read (word, 0) pairs (`Fp.from_word`), which no aval
  describes (an `AWord` would change every lemma on `aval`), so `l1_eval` runs it and `acheck_sound` checks its
  one dot (`ndot`, a word times 1) on `AElem WORD_MAX 0`; that also gives z's exact bound (`zb0`, `zb1`): with
  `KB` the later dots' offsets fail (`nxpz2`'s negative term). The points' and a_c's second words must be below
  2^128 (`UB`), as `setup_topz` checks: `setup_tighten` with `Tighten`'s `topz_facts` and `rebuild`.

- D-A-24 (2026-12-16) **`Start.v`: the run's last part (the public input's word) is found by a path tracker over the
  IR, `ptrack`; the start is stated for the setup's rho (0 = z, 1 = r, 2 = r2, 3-4 = −A, 5-8 = B, 9-10 = C, 11-16
  = a_c) and any loop input (s0, y).** The checker's `sr_out` ends in `AAny` there: xs is one word, which no aval
  describes (D-A-23). Options: (a) an `AWord` aval (every lemma on `aval` changes); (b) evaluate `setup_rest`'s
  copy of xs by hand; (c) `ptrack b T`: which output parts are input parts, through `BPath`/`BPair`/`BComp`
  (others unknown), proven once (`ptrack_ok`, 20 lines), then `vm_compute` on `ir_setup_rest` gives the run's
  last part = the input at [true; false] (`rest_track_mo`). Chose (c): generic, and 0 s. `ptrack` does not depend
  on the curve: candidate for `common/` with `Cert/IR.v`. BN254's start had (N, D) = (c_m, c_p) and ψ(B) (`m1_ok`);
  here D = c_p = `start_cp` alone and no ψ(B). `main_start_ok` takes the 14 elements as `E : nat -> Z * Z`
  (`elems_ok`: words below 2^256) and the loop's input as `VPair s0 y` for any y: that the loop runs on (s0,
  (r, z)) is A11's, from `main`'s text. The ring goals are `_ mod p = _ mod p`: `change (eqp a b)` first.

- D-A-25 (2026-12-16) **The on-curve checks are read by the checker: `Cert/IR.v` gets `BZero d n` (`Fp.zero_check`),
  `BUnder p b` (b on the input's part at p) and `afacts` (acheck's result and the checked facts, one pass).**
  Options: (a) prove the 4 checks by hand from `dot_spec` and the flag; (b) as BN254, blocks in the IR and a facts
  function. Chose (b): A10's final checks will need it too. The text: a zero check is `comp (comp d flag)
  verify`, the flag an `or1` chain over candidates i = 0 .. d.hi // q of `and1 (eq256 lo (i q mod p_s)) (eq256 hi
  (i q / p_s))` (`zero_flag`, by conversion against the text); only soundness is proven (`zero_check_sound`: the
  flag set ⇒ fe2 X0 X1 = 0), so `afacts` asks only `zero_ok n` (the candidates' words are words). The setup's 4
  checks are evaluated where they are collected (`Drop^6 n4158` …): that path is no longer opaque, and
  `ir2rocq.py` emits `BUnder` only around a recorded zero check (IRFuncs/IRLoop unchanged). Abandoned: BN254's
  `cfacts` (it calls `acheck a` at each `BComp`): quadratic along the setup's chain of lets, `ck_facts` did not
  finish in 300 s; `afacts` takes 3.6 s. Trap found: `Definition x : T := Eval vm_compute in …` with the type
  annotation took 197 s (`ck_facts`) and 35 s (`rest_out`); without it 3.6 s and a few: drop the annotation.
  Also `setup_rest_run` (Setup.v) exposes `setup_rest`'s input (matching `y1_in`) for boxes 2 and 4.

- D-A-26 (2026-12-17) **`SetupEnd.v`: τ's `AZ` call and END are read by the checker on a second IR of the chain's
  tail, with only τ's select opaque, run on (τ, y) by an IR-level `sh2`; the END ring proofs name the shared
  parts.** Options for τ: (a) BN254's `sh2` on terms (it enters only a `Comp`'s left, and τ is read in the
  chain's 6th let, not at its end); (b) `tt` by hand from `Eval.AZ_spec` as `Windows.wcall_ok`, then END by hand
  (all 7 values' dots); (c) cut the chain after 5 lets (`ttail`/`tsub`, generic; the prefix's IR is `btail 5`
  of `ir_setup_rest`, so `Setup.v` and `IRSetup.v` stay unchanged), a new `ir2rocq.py --sub` file for the tail
  (AZ inlined, as `ir2rocq.py` does for any named block), and `bshp p b`: b with its part at path p read from
  the input's first part (other parts `BUnder [true]`), `eval_bshp` proven for any p and b (a mismatch falls
  back to `BUnder [true] b`, which is always sound). Chose (c): 30 lines of generic lemmas, and the checker
  does the 160-odd blocks. τ's table: a depth-7 `Case` tree with `Drop`s (not byte-aligned, as BN254's
  `btree`), read by `bleaf`/`bok` with `Windows.ent`'s leaves. Abandoned: one `ring` on pe and on po (143 s and
  163 s, `Qed` 249 s: a, t and tt are copied verbatim into each dot, about 1,150 nodes each). Now `abstr subs
  k0 e` names each part of e equal to one of subs as a variable k0 + i (`pden_abstr`, for any expressions),
  with one small `ring` per part (`t1_ok`, `tt_ok`, `a1_ok`) and one on the named form: the whole file 30 s.
  `abstr`/`pden_abstr`, `ttail`/`eval_ttail`, `bshp`/`eval_bshp` do not depend on the curve: candidates for
  `common/` (with `Cert/IR.v`).

- D-A-27 (2026-12-17) **`Horner.v`: `combine_relations` is stated on Start.v's `start_cp` and `start_s0`, with r
  and r2 as given numbers.** BN254's took (cm, cp) and its own s0; here `relations` starts from c_p alone, and
  `start_s0 z v` is convertible to its s0, so the lemma composes with `main_start_ok`'s `linv` and `loop_last`
  without a rewrite. r and r2 stay parameters, as `combine_rels` has them (that they are the challenge word's
  `from_mont` values is box 2's). `hsum` starts from `rk 0` (= `combine_rels`' start, so `combine_rels_hsum` is
  `reflexivity`). Otherwise BN254's proof unchanged (it compiled at the first try).

- D-A-28 (2026-12-17) **The final: the identity through the checker with Q(z) read from the input; Q(z) by an
  induction over the 19 `QCHUNK` calls; `main_final_ok` one theorem.** Options for Q(z): (a) BN254's `guardsp`
  (lift the `QCHUNK`s' 2^384 checks to the input; the IR has no guard blocks here: a new IR constructor, and
  track A rebuilds in ~3 min); (b) all of `ID_t` by the checker with Q at `UB` and the tightness proven
  separately (the same chain induction anyway); (c) the chain opaque in the IR (`final_id_opaque`), read from the
  input by `SetupEnd.bshp` (D-A-26), and the chain by induction (`qz_t`, checked against the text by
  `reflexivity`; each level `QCHUNK_spec`, `qchunk_tighten`). Chose (c): the checker sees 3 dots, a lin and the
  zero check (0.2 s, accepted at the first try), the chain gives Q(z) and Q's tightness. Q(z) = `peval` of the
  152 coefficients (`qzv_peval`). Q's value is `q_value Qe` (balanced as `els`), Q's words below 2^256
  (`qs_ok`), as BN254's `q_value Qw`. BN254 had `main_final_identity` and `main_final_hashes`; here one
  `main_final_ok` (the same hypotheses). `ir2rocq.py` gains `--from MODULE` (the `--sub` module's import).
  Traps found (each cost a hang at `Qed` or in the elaborator, none at the tactics): (1) `cbv` on `weaken_ok`
  goals unfolds the bounds and `Z.modulo` (use the restricted `cbv [weaken_ok els balanced ...]`); (2) `eq_refl`
  for `RF 27 = rsub ...` and the kernel's check of `change`/`reflexivity` reduce `rsub` through `Z.modulo` on a
  concrete z (`rho_of … 0`): state the step for any z (`final_alg`, `z_weak`, `end_list`) and spell END's values
  as the Horner side does (`end_vals_main`, by `rewrite`, not conversion); (3) `cbn [eval]` or `cbn [get_path]`
  on main's concrete input (Q = `q_value Qe`) makes the kernel expand Q's `encode`d words at `Qed` (> 280 s):
  use lemmas for any input (`final_id_run`, `eval_zz`, `get_path_q`). Bisecting with `Axiom todo` stubs in
  scratch copies, compiled in parallel, found each one.

- D-A-29 (2026-12-17) **`Range.v`: `lt_const_t`/`lt_const_spec` copied from BN254's `Arith/Blocks.v` into
  `Range.v`; "every witness element below 2^384" is three theorems, not one.** BLS's `Arith/Blocks.v` was
  rewritten after `fp.py` and lacks them; `Range.v` is their only user, so they live there (`and1_t`, `or1_t`
  from `Cert/IR.v`). They do not depend on the curve: candidate for `common/`. The 2^384 bounds come from three
  places in the program: the setup's topz checks (`main_elems_low`, from `Setup.setup_tighten`), the QCHUNKs'
  (`main_final_ok`), the steps' (`leaf_low`); A11's `main_impl` states them together. Proven at the first try.
- D-A-30 (2026-12-17) **`main_impl` is about `Generated/MainTop.main_top`, main's own text with its large parts
  named (`tools/top2rocq.py`), not a term written by hand.** Options: (a) BN254's `main_with B`, the glue written
  by hand from main's tree (unchecked until the whole `Main.v` compiles); (b) compile `Generated/Main.v` (2.5 min,
  14 GB, D-A-03) and convert: `MainSetup.n…` and `Main.n…` are different constants over a shared DAG, so the
  kernel's unfolding could blow up; (c) a generator that translates main's own line with simpl2rocq.py's `parse`
  (imported, not copied), the subterms at given paths replaced by the constants of the modules that have them
  (`MainSetup.main_setup` at 2111121111, `MainLoop.n25176` at 211112112111, `MainFinal.main_final` at 2111121122,
  `MainRange.n25909` at 21111212; the justfile builds the list from the same path variables as the `--sub` calls),
  and the rest (binding, padding, w_in, wq) translated in place. Chose (c): `top2rocq.py` refuses a module whose
  header does not name the same source sha256 and, for a `--sub` part, that path; its only new trusted step is
  the path walk, the same as `sub_source`'s. `MainTop.v` has 51 definitions (0.5 s). The padding (box 1) is then a
  lemma on the term: it reads only its witness nodes (`wnames`, `eval_names`, by `vm_compute`) and not its input
  (its first step is the witness wpsel), and its result is dropped. The box's "each witness node used once" is not
  needed for soundness: the theorem is for every environment by name, and a real run, whose witness values sit on
  DAG nodes, gives one (each name is one line of the text, one node; nodes merged by the encoder only force equal
  values). By: me.
- D-A-31 (2026-12-17) **The binding is stated with `Common.Simplicity.Sha256.sha256`, not as the program's two
  compressions.** `bound_x sighash e` = Z.land (sha256 ((sighash mod 2^256)·2^256 + e) 64) (Z.ones 253), i.e.
  `binding.bound_signal(sighash, [e])` (one sibling: the fixture's key binds x to the leaf pair). `sha256_64`
  unfolds the model's SHA-256 of 64 bytes into two `compress`es (the second on `PAD64`, the program's k25913),
  `compress_mod` drops the jets' mod 2^256 on the midstate (`words` reads only its low 256 bits). The masked
  compare (`and_8` with 0x1f on the top byte) is `mask_eval`, by testbit reasoning (`bits_tac`). sighash is
  taken mod 2^256 because `Const 8 sighash` is (D-A-01). Trap: in Ltac, `rewrite A by lia || rewrite B` parses as
  `by (lia || rewrite B)`: use `first [rewrite A by lia | …]`. By: me.
- D-A-32 (2026-12-17) **`main_impl`'s statement, and R-B-02/R-B-03 answered by named lemmas next to it.**
  `main_impl sighash E X RW ZW e Qe w u`: `inputs_ok` (elems_ok E; X, RW, ZW, e words), `leaves_typed w`,
  `qs_ok Qe`, w "w_in" = (input_of E X RW ZW, encode 8 e), w "wq" = `q_value Qe`, and `main_top sighash`
  succeeding ⇒ `impl_spec`: the three curve checks, X < r, −A/B/C/a_c's and Q's second words ≤ TOP, every
  `leaf_low`, the identity (`combine_rels` of `relations` at z ≡ Q(z)·(z^12 − 2z^6 + 2)), r = SHA of the
  transcript, z = SHA(r, Q), X = `bound_x sighash e`. As BN254, the witness's types are hypotheses (a typed
  Simplicity program's witness values have them). R-B-02: `main_values_shape` (|a_c| = |τ| = 6, every f ≤ 12,
  every window's a = 6, `map length (vwin v) = WIN_COUNTS`, which is `Degree.WIN_PLAN`'s text: J1 proves them
  equal by reflexivity) and `q_coefs_length` (152); R-B-03: `main_values_links` (P, B, C, a_c are rho 3 .. 16,
  i.e. the input's elements; vwin = `win_of X`, vtau = `tau_vals X`; the lines are `LINES` in `impl_spec`). That
  the elements are −A, B, C of the proof (φ of the words) and a table entry is the key's is J1's. Trap (D-A-28
  again): `cbn [eval] in H` with H about `Comp (Take Iden) main_check` on main's input hung `main_impl`'s Qed
  for > 10 min (the kernel evaluated the check); `eval_take_iden`, `input_rz` (stated for any input) fixed it.
  By: me.
- D-A-33 (2026-12-21) **A2 runs `Generated/MainTop.main_top`, not `Generated/Main.main`.** Options: (a) `main`,
  all of main's text in one module (`Main.v`: 13.2 GB, 174 s to compile, D-A-03); (b) `main_top`, main's text
  with the setup, the loop's last step, the final and the range named as the constants of `MainSetup`,
  `MainLoop`, `MainFinal`, `MainRange` (D-A-30), all compiled by `prove`. Chose (b): it is the term `main_impl`
  and `contract_sound` are stated about, and `Join/CmrMain.v` proves its CMR is the contract's (`cb74…8427`), so
  the run shows that the theorem's central hypothesis `eval w (main_top sighash) VUnit = Some u` holds for a real
  spend: the theorem is not vacuous, and the model of the deployed program agrees with the Bit Machine on it.
  With (a) the run would be about a term the theorems never mention (equal to `main_top` only by the
  translator's text). It also needs no `Main.vo`: the run peaks at 2.66 GB, not 13 GB. The answer to D-A-03's
  "A2 decides how `Run/RunVerifier.v` is listed": not in `_CoqProject` (486 s, too long for `prove`); `prove-run`
  compiles `Witness.v`, `WitnessOther.v` and it, after `Main.v` (kept: it checks that all of main's text
  compiles). Only `vm_compute` in an `Example`: `cbn`/`simpl` of a run on a concrete input does not finish
  (D-A-28). By: me (the coordinator's brief asked for the choice that says the most about the theorem).
- D-A-34 (2026-12-21) **The witness is translated by a copy, `tools/wit2rocq.py`, which reads it by name.**
  `../common/tools/wit2rocq.py` reads BN254's SimplicityHL witness (MAIN, HINTS, u256 tuples); BLS's `main` is
  a Simplicity program whose witness nodes are named, and `groth16_snarkjs.py witness` writes `x.w0.json`, the
  value of each name for `deploy spend`: `{"p": [a, b]}` pairs and `{"w": hex}` words of 16, 256 and 512 bits
  (`encode 4`, `8`, `9`). `../common/` is nobody's (CLAUDE.md), so the tool is copied ("copy a tool if you need
  it"); it also reads the sighash from the leaves file. The environment is `lookup WITNESS` in
  `Run/RunVerifier.v`. The padding is the test's `PAD`, 134 (as the tool measures it). `gen-impl` makes both
  witnesses (2 × 10 s of each `prove`, as the box asks). Candidate for `common/`: no (BLS's format only). By: me.
- D-A-35 (2026-12-21) **A5's "Checks" box is ticked as done by the later boxes, not by a block lemma of its
  own.** The checks were proven where `main` uses them (A9 `BZero`, A10 `Main/Range.v`, G5 `LtConst.v`), and
  `main_impl` is closed, so a separate A5 lemma per check would add nothing. The user, 2026-12-21: "Tick the
  box". By: the user.

## Log

- 2026-12-10: roadmap written by the coordinator. Not started.
- 2026-12-10: track A started after G0 (`6d8fe1d`), in the same session as the coordinator (D-G-13). `just bls::prove`
  in the fresh worktree, without BN254's generated files: 17 s, `bls12-381: built 3 files`.
- 2026-12-10: A1 boxes 1–3 and A3 boxes 1–2 done (one session). `Main.v` translation 0.2 s, compile 147 s, 13.2 GB.
  `Relations.v` 0.9 s, `RelTest.v` 8 s, `RelationsTest.v` 30 s, `JetTests.v` 0.4 s. Trap: a jet constructor with a
  `Z` argument breaks `Lift.v`'s `jet_eq_dec` (D-A-01). A4's Extra High effort: the user switched to it on
  2026-12-10.
- 2026-12-10: A4 boxes 1–2 done: `Arith/Constants.v` 0.2 s, `Arith/Montgomery.v` 0.5 s, all closed. `just bls::prove`
  from clean 61 s (8 files). Traps: `rewrite A by lia || rewrite B` parses `lia || rewrite B` as A's side tactic
  (parenthesize); nested `fadd`s need flattening innermost first (`flat_adds`); `&&` in an Ltac pattern needs
  `andb`.
- 2026-12-10: A4 pilot started. `tools/fp_mul.py` → `Generated/FpMul.v` (88 definitions). `FpMulCorrect.v` so far:
  `n86_parts`, `tree_eval`, `core_eval` (compiles in about 4 s). One-shot symbolic evaluation abandoned (D-A-06).
  `just bls::prove`: 10 files.
- 2026-12-10: moved to the one branch `feat/rocq-proofs-bls` (D-G-14): track A's branch merged at `e1c909a`.
- 2026-12-11: A4 done: the pilot `fp_mul_correct` (both directions, closed under the global context, 9.5 s). Sessions for
  A4: 1 (estimate 2–3). Traps: `Ltac` names that equal constants (`E1`) cannot be intro patterns; `injection H as
  <-` substitutes the wrong way when H is `Some v = Some (input ..)` (use `subst`); `Z.div_unique_pos` states `q' = a
  / b`; `ltac:(lia)` arguments are elaborated before later evars are known (give the values).
- 2026-12-11: A7 done (and A1's last box): `Main/Steps.v`, `Main/Loop.v`, `Main/Bodies.v`, `Pairing/Bounds.v`,
  `tools/loop2rocq.py`; `Generated/Functions.v` 1.8 s, `Generated/MainLoop.v` 122 s and 10.6 GB (D-A-09). `just
  bls::prove` 132 s, 17 files. Sessions for A7: under 1.

- 2026-12-11: A5 in progress: `Generated/Cores.v` (185 definitions), `Arith/Blocks.v` 7 s, `Arith/Dot.v` 25 s (its
  `dot_spec` Qed 23 s: a kernel conversion to find later). `dot_t` equals the pilot's product by `reflexivity`.
- 2026-12-11: A6 done (gate passed, D-A-12); A5 done but its checks box. `Cert/IR.v` 1 s (`acheck_sound`,
  `dcheck_sound`, `lcheck_sound`, closed). `tools/ir2rocq.py`: 131 dots and 36 lins recorded in `main`, 4 s.
  Sessions so far for A5 + A6: about 1.
- 2026-12-14: A8 started: `Functions/StepD.v` for `STEP_D_` (`STEP_D__spec`, closed, 11 s, 0.7 GB), `Cert/IR.v`
  (`cert_sound`, `weaken_ok`, `matches_weaken`, `els`, `eval_first`), `Arith/Blocks.v` (`topz_eval`, `topz_ok`).
  `just bls::prove` 25 s incremental, 24 files. Traps: in `destruct v as [..[..]..]; cbn [matches] in Hm`, the
  wrong shapes leave `False` inside a conjunction, which `contradiction` misses (destruct one level at a time);
  `apply (lemma .. _ ..)` refuses a hole that a later hypothesis fixes (`refine (lemma .. E1)`); in zsh an
  unquoted `$FLAGS` is not split into words.
- 2026-12-14: A8: `STEP_D` done (`STEP_D_spec`, closed) with the generic `tighten` (D-A-14); `StepD.v` 35 s,
  1.6 GB (both bodies); `just bls::prove` 49 s incremental, 25 files. Traps: `cbn` does not unfold a plain definition such as `fz_at` (`unfold` it first, or
  `ring` sees an atom: "not a valid ring equation"). Session ended at the user's request (stop near 70% of the
  limit).
- 2026-12-14: A8 box 1 done: `STEP_A_spec` (`StepA.v` 26 s, 1.8 GB), `STEP_DG_spec`, `STEP_DGE_spec` (`StepDG.v` 53 s,
  3.0 GB), all closed, each at the first try with `tighten`. `just bls::prove` 27 files, 66 s incremental.
  Sessions for A8 box 1: under 1.
- 2026-12-14: A8 box 2 done: `AZ_spec` (`Eval.v` 2.4 s), `QCHUNK_spec` (`QChunk.v` 3.6 s), closed, at the first try.
  `just bls::prove` 29 files.
- 2026-12-14: A8 box 3, first half: `Pairing/Bridge.v` (5 lemmas, closed, 6 s, 0.7 GB). `just bls::prove` 30 files.
  Trap: rewrite the step's hypotheses (`nth i (vf v) [] = [..]`) only after unfolding the valuation too, or
  the spec's side keeps `nth i (vf v) []` and `ring` fails. The user extended the session to 18:20.
- 2026-12-14: A8 box 3, second half started: `Main/StepOk.v` (`run_keep`, `step_d_ok`, closed) compiles in 147 s,
  2.2 GB: the kernel at `Qed` (`run_keep` 98 s, `step_d_ok` 49 s); two fixes tried without effect (Resume
  here). `just bls::prove` 31 files. Session ended 18:12 (the user's window: 18:20).
- 2026-12-14: `StepOk.v`'s slow `Qed` found and fixed (D-A-17): 147 s → under 0.1 s. The bisection took about 10
  minutes in scratch files (each slow variant 100 s). `just bls::prove` 31 files.
- 2026-12-14: A8 box 3 done: `step_dc_ok`, `step_a_ok` (`StepOk.v` 1.1 s, all `Qed` under 0.02 s), at the first try
  but an argument count. `just bls::prove` 31 files. Sessions for A8 boxes 1–3: about 1.5.
- 2026-12-14: A8 box 4 done: `Main/LoopInv.v` (0.7 s), at the first try. `just bls::prove` 32 files.
- 2026-12-14: A8 box 5 started: `Functions/Words.v`, `Main/Windows.v` (`wcall_ok`). Traps: `lia` hung for minutes
  on goals whose atoms were `fst (eword (c1 / modulus 10 / modulus 9))` (ran > 10 min, stopped): state the
  bounds in a lemma over abstract words (`elem_matches`, `ent_range`) and `set` the entry first; a final
  `reflexivity` between `nth 0 (az_spec …) 0 mod q` and `wval … mod q` (equal by one delta) hung too: `unfold
  wval` first. Always compile new files under `timeout` while they are being written. `tab_ok6` on one table
  (256 entries) took 40 s + 38 s at `Qed` with `Z.div` by 2^1024 (the VM's long division); with `Z.shiftr`
  and `Z.land` (`eword`, `ent`): 0.3 s + 0.09 s. A window's text is `wcall q tbl` by `reflexivity` (0 s).
- 2026-12-14: A8 box 5: `Main/WinProd.v` (6 PRODs through `acheck`, closed, 25 s), `ir2rocq.py --loop`
  (`Generated/IRLoop.v`, 108 KB), `wcall` over any env, `Eval.azb`. `just bls::prove` 36 files.
- 2026-12-14: A8 box 5: `Main/WinStep.v` (`win1_ok`, 18 s). Trap: a `repeat match … => … end` whose branch fails
  (here it named `zv` after `destruct zv` had replaced it) stops silently; test the branch once alone. After a
  `destruct … eqn:E` in a nested option `match`, `cbn beta iota in H` before `discriminate H`.
- 2026-12-14: A8 box 5: `win8_ok`, `win18_ok`, `win63_ok`, `win65_ok`, `win67_ok` (generated from the text by a
  Python parse, at the first try); `WinStep.v` 56 s. `just bls::prove` 37 files.
- 2026-12-14: A8 box 5: `Main/WinVal.v` (`wval_reven`, `wfold_gd`, 0.1 s). Trap: no `fold_left_map` in Stdlib 9.0.
- 2026-12-14: A8 box 5: `Main/WinSteps.v` (the 6 own bodies' decompositions, generated, at the first try, 0.1 s).
  `just bls::prove` 39 files.
- 2026-12-14: A8 box 5: `step_aw_ok`, `step_dgw_ok` (`StepOk.v`), at the first try. `just bls::prove` 39 files.
- 2026-12-14: A8 box 5: `step_dgew_ok` (`StepOk.v`, 0.4 s). Session ended at 19:27 at the user's request, at a
  clean point: box 5's ingredients are all proven; its assembly (`Main/WinLoop.v`) is next (Resume here).
  This session: A8 boxes 1–4 done and box 5's parts, 23 commits from `3f2943a`.
- 2026-12-16: A8 box 5 done: `Main/WinLoop.v` (1.5 s; slowest `Qed` 0.5 s), `LoopInv.loop_upto`; `steps_ok`,
  `loop_last`, `loop_inv` closed under the global context. `just bls::prove` 84 files, 25 s. Trap: `f_equal` on a
  goal with the tables' terms hung (D-A-20); compile under `timeout` found it. R-B-02 and R-B-03 recorded
  (D-A-21). Sessions for box 5's assembly: under 1 (about 1 hour).
- 2026-12-16: A8 box 6 done: `Main/Values.v` (36 s: `leaf_ok_all` 20 s in tactics, its `destruct (nth n COMMIT
  false) eqn:` alone 9 s; `lconsts_shape` 4 s), `main_loop_ok` closed. A8 done. `just bls::prove` 85 files.
  Traps: `rewrite (Hr _ ltac:(lia))` runs `lia` before the `_` is known (name the index by `match goal`); in
  `cleaf_at`, a `match goal` pattern naming the lemma's argument `es` failed ("reference es not found"): use `_`; `apply` cannot infer an
  argument absent from the conclusion (`bt` in `own_a_ok`): `eapply`. Sessions for A8: about 2.
- 2026-12-16: A9 box 1 done: `Main/Setup.v` (34 s, `setup_spec` closed), `Generated/MainSetup.v` (3,229 definitions,
  530 KB, 3.5 s), `IRSetup.v` (32 dots, 3 sums), `IRSetup1.v`; `tools/ir2rocq.py --sub`; justfile `gen-impl` +3
  lines. `just bls::prove` 89 files, 36 s. A tracer over `acheck` (scratch: the first failing block's path)
  found the bound problem in minutes. Trap: after `apply eval_pair_some in He`, `He` is gone (no `clear He`).
- 2026-12-16: A9 box 3 done: `Main/Start.v` (2.4 s; the three ring lemmas 0.7 s each), `main_start_ok` closed, at
  the second try but import names. `just bls::prove` 90 files, 36 s. Trap: `Hl _ eq_refl …` cannot infer the
  values record from `vP ?v = …` (give `values_of …` explicitly).
- 2026-12-16: A9 box 2 done: `Cert/IR.v` (`BZero`, `BUnder`, `afacts_sound`, closed, at the first try),
  `Main/SetupChecks.v` (13 s), `Setup.v` 39 s → 18 s (no annotation on `rest_out`). A change to `IR.v` rebuilds
  track A in about 3 min (`just bls::prove` 2:58). `just bls::prove` 91 files, 69 s after `Setup.v` changes.
  Traps: `cfacts` quadratic (D-A-25); a `-time` log piped through `awk` is cut by buffering (write it to a file).
- 2026-12-17: A9 box 4 done: `Main/SetupEnd.v` (30 s; `post_check` 5.5 s, `post_out` 5.5 s, `ir_post_ok` 3 s),
  `Generated/IRSetupEnd.v` (25 KB, 0.5 s), `main_end` closed. A9 done (4 boxes, about 3 sessions). `just bls::prove`
  93 files, 41 s. Traps: `rewrite !ext_lt by lia` stops at the first instance whose side goal fails (rewrite
  the named variables first); one `ring` on a dot that copies big operands verbatim is slow (D-A-26: name them
  with `abstr`); `apply` of a leaf lemma whose x is not in the goal needs x given.
- 2026-12-17: A10 box 1 done: `Main/Horner.v` (0.5 s), `horner_loop`, `combine_relations` closed, at the first try
  (BN254's file with r2 given, c_p alone and the G2 check against `end_point`).
- 2026-12-17: A10 box 2 done: `Main/Final.v` (15 s; `id_ir_ok` 5 s by `reflexivity`, `id_fact` 2.5 s),
  `Main/FinalMain.v` (15 s), `Generated/MainFinal.v` (83 KB, 0.5 s), `Generated/IRFinal.v` (16 KB, 0.2 s);
  `main_final_ok` closed. `just bls::prove` 98 files, 48 s. Traps: three kernel-side hangs at `Qed` (D-A-28),
  found by bisecting with stubbed copies.
- 2026-12-17: A10 box 3 done: `Main/Range.v` (1.7 s), `Generated/MainRange.v` (18 definitions), `main_range` and
  `main_elems_low` closed at the first try. **A10 done** (3 boxes, about 1.5 sessions). `just bls::prove` 100
  files, 47 s.
- 2026-12-17: A11 box 1 done: `tools/top2rocq.py`, `Generated/MainTop.v` (0.5 s), `Main/Impl.v` (`main_top_shape`
  by reflexivity, `pad_names`, `pad_indep`, `main_top_run`; under 1 s). `just bls::prove` 102 files, 48 s.
- 2026-12-17: A11 box 2 done: the binding in `Main/Impl.v` (`main_bind_spec`, 2 s for the file), at the first
  design; one Ltac precedence trap (D-A-31).
- 2026-12-17: A11 box 3 done: `main_impl` in `Main/Impl.v` (file 2.2 s), closed. One hang at Qed (D-A-32, the
  D-A-28 trap), found with `-time` (the tactics ran, the Qed did not end).
- 2026-12-17: A11 box 4 done: `CheckImpl.v` (68 s), 53 entries closed. **A11 done** (4 boxes, 1 session).
  **Track A done.** From clean: 103 files, green, 8 min 42 s wall (1533 s CPU, make -j), on 2026-12-17.
- 2026-12-21: A2 done (1 session; D-A-33, D-A-34). Baseline `just bls::prove`: 127 files, up to date, 45 s. The
  witnesses: `groth16_snarkjs.py witness` 10 s each ("the proof verifies; 134 blocks of padding, cost 147,136,929
  mWU", both), `Witness.v`/`WitnessOther.v` 812 kB, 2.5 s and 0.66 GB each. `Run/RunVerifier.v` alone (`rocq
  compile`, `/usr/bin/time -l`, RSS sampled every 20 s): green, 486 s wall (484 s user), 2.66 GB max resident,
  2.64 GB peak footprint; RSS flat at 2.3 to 2.7 GB the whole run. Its three `Example`s, each by `vm_compute` then
  the kernel's check at `Qed`: the fixture accepted, the other spend accepted, the other spend rejected on the
  fixture's sighash. Then `just bls::prove-run` end to end: green, 706 s wall (700 s user), 12.5 GB max resident
  (`Main.v`'s, about 150 s); its steps: `prove` 60 s (`gen-impl` now also makes the witnesses), `Main.v` about
  150 s, the witnesses 5 s, `RunVerifier.v` about 505 s at 2.4 to 2.7 GB. The 60-minute and 40 GB limits were not
  approached.
- 2026-12-21: A5's Checks box ticked (D-A-35); `roadmap-impl.md` has no open box.

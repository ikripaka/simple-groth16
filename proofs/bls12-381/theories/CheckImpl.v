(** * Track A's results, and what they rest on

    Copied from groth16-bn254/theories/Check.v (pattern only).  What changed: track A's theorems (A1-A11), the
    program's, not track B's (CheckMath.v).  [just bls::prove] builds this file and prints, for each theorem, the
    axioms it depends on.  "Closed under the global context" means none: the theorem follows from the
    definitions alone, the model of [Common.Simplicity] (labelled axiom 1 of roadmap.md: [Term.v], the jets in
    [Jets.v] and [Sha256.v], tested in [Common.Tests]) and the program's text as simpl2rocq.py and top2rocq.py
    translate it (A11, D-A-30). *)

From BLS12381 Require Arith.Montgomery Examples.FpMulCorrect Cert.IR Functions.Words Functions.Eval
  Functions.QChunk Functions.StepD Functions.StepA Functions.StepDG Pairing.Bridge Tests.RelationsTest
  Main.Loop Main.StepOk Main.LoopInv Main.Windows Main.WinProd Main.WinStep Main.WinLoop Main.Values Main.Setup
  Main.Start Main.SetupChecks Main.SetupEnd Main.Horner Main.Final Main.FinalMain Main.Range Main.Impl.

Goal True. Proof. idtac "A4 reduce2_spec, reduce2_mod_q, fold2_spec: the two-word Montgomery reduction is exact, Z = X Y R^-1 mod q, and the fold keeps the residue". Abort.
Print Assumptions Montgomery.reduce2_spec.
Print Assumptions Montgomery.reduce2_mod_q.
Print Assumptions Montgomery.fold2_spec.
Goal True. Proof. idtac "A4 fp_mul_correct (pilot): one two-word product accepts exactly the right witnesses". Abort.
Print Assumptions FpMulCorrect.fp_mul_correct.
Goal True. Proof. idtac "A6 acheck_sound, afacts_sound: the two-word block checker is sound, for every input, and a checked run satisfies its zero checks". Abort.
Print Assumptions IR.acheck_sound.
Print Assumptions IR.afacts_sound.
Goal True. Proof. idtac "A7 DIGIT8_eval, eval_select8: a byte becomes its value, and the case tree reaches the table entry". Abort.
Print Assumptions Words.DIGIT8_eval.
Print Assumptions Words.eval_select8.
Goal True. Proof. idtac "A5-A6 AZ_spec, QCHUNK_spec, STEP_D__spec, STEP_D_spec, STEP_A_spec, STEP_DG_spec, STEP_DGE_spec: main's functions compute their spec at z, within bounds". Abort.
Print Assumptions Eval.AZ_spec.
Print Assumptions QChunk.QCHUNK_spec.
Print Assumptions StepD.STEP_D__spec.
Print Assumptions StepD.STEP_D_spec.
Print Assumptions StepA.STEP_A_spec.
Print Assumptions StepDG.STEP_DG_spec.
Print Assumptions StepDG.STEP_DGE_spec.
Goal True. Proof. idtac "A3 relations_fixture, combine_fixture: the port of pairing.relations gives the generator's relations and S on the fixture". Abort.
Print Assumptions RelationsTest.relations_fixture.
Print Assumptions RelationsTest.combine_fixture.
Goal True. Proof. idtac "A8 stepd_step .. stepdge_step: each step function's spec is one step of Relations' loop at z". Abort.
Print Assumptions Bridge.stepd_step.
Print Assumptions Bridge.stepdc_step.
Print Assumptions Bridge.stepa_step.
Print Assumptions Bridge.stepdg_step.
Print Assumptions Bridge.stepdge_step.
Goal True. Proof. idtac "A7 main_loop_term, main_loop_kinds, main_loop_own: main's loop is its 68 steps, of kind STEPS[k], committing as COMMIT[k]; the own steps are 1, 8, 18, 63, 65, 67". Abort.
Print Assumptions Loop.main_loop_term.
Print Assumptions Loop.main_loop_kinds.
Print Assumptions Loop.main_loop_own.
Goal True. Proof. idtac "A8 step_d_ok, step_dc_ok, step_a_ok, loop_inv, shared_step_ok: the shared bodies keep the loop invariant, and the loop's run ends in the fold". Abort.
Print Assumptions StepOk.step_d_ok.
Print Assumptions StepOk.step_dc_ok.
Print Assumptions StepOk.step_a_ok.
Print Assumptions LoopInv.loop_inv.
Print Assumptions LoopInv.shared_step_ok.
Goal True. Proof. idtac "A8 wcall_ok, prod1_spec, win1_ok, steps_ok, loop_last: one window's value, the windows' products, the own steps, all 68 steps keep the invariant". Abort.
Print Assumptions Windows.wcall_ok.
Print Assumptions WinProd.prod1_spec.
Print Assumptions WinStep.win1_ok.
Print Assumptions WinLoop.steps_ok.
Print Assumptions WinLoop.loop_last.
Goal True. Proof. idtac "A8 main_loop_ok: a run of main's loop from the start state ends in Relations' fold over the 68 steps, every committed leaf below 2^384". Abort.
Print Assumptions Values.main_loop_ok.
Goal True. Proof. idtac "A9 setup_spec, main_start_ok, main_on_curve, main_end: the setup's outputs, the loop's start from main's input, -A, B, C on their curves, the END values with tau selected". Abort.
Print Assumptions Setup.setup_spec.
Print Assumptions Start.main_start_ok.
Print Assumptions SetupChecks.main_on_curve.
Print Assumptions SetupEnd.main_end.
Goal True. Proof. idtac "A10 horner_loop, combine_relations, main_final_ok: the Horner sums, combine of the relations at z = Q(z) M(z), r and z the SHA-256 challenges". Abort.
Print Assumptions Horner.horner_loop.
Print Assumptions Horner.combine_relations.
Print Assumptions FinalMain.main_final_ok.
Goal True. Proof. idtac "A10 main_range, main_elems_low: the public input below r; -A, B, C, a_c below 2^384". Abort.
Print Assumptions Range.main_range.
Print Assumptions Range.main_elems_low.
Goal True. Proof. idtac "A11 main_top_shape, pad_names, pad_indep: main's own text is check, binding and padding; the padding reads only its witness nodes, not the input". Abort.
Print Assumptions Impl.main_top_shape.
Print Assumptions Impl.pad_names.
Print Assumptions Impl.pad_indep.
Goal True. Proof. idtac "A11 main_bind_spec: the public input is SHA-256(sighash || e) mod 2^253, the transaction's binding". Abort.
Print Assumptions Impl.main_bind_spec.
Goal True. Proof. idtac "A11 main_values_shape, main_values_links, q_coefs_length: the values' sizes and links for track B (R-B-02, R-B-03)". Abort.
Print Assumptions Impl.main_values_shape.
Print Assumptions Impl.main_values_links.
Print Assumptions Impl.q_coefs_length.
Goal True. Proof. idtac "A11 main_impl: if main accepts, the curve checks, X < r, the 2^384 bounds, combine of the relations at z = Q(z) M(z), r = SHA(transcript), z = SHA(r, Q), and X bound to the transaction". Abort.
Print Assumptions Impl.main_impl.

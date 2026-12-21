(** * The results, and what they rest on

    [just prove] builds this file, which needs every proof below, and prints for each theorem
    the axioms it depends on.  "Closed under the global context" means none: the theorem
    follows from the definitions alone (the model of [Simplicity/], whose jets are the
    level-0 assumptions, see [README.md]). *)

From BN254 Require Import Arith.Montgomery Examples.FpMulCorrect.
From Common Require Import Tests.Sha256Tests.
From BN254 Require Import Functions.Words Functions.Eval Arith.Blocks Tests.BlocksExport Cert.IR.
From Common Require Import Cert.Lift.
From BN254 Require Import Functions.StepD Functions.QChunk Functions.T6 Functions.StepA Tests.RelationsTest Pairing.Bridge Main.Loop Main.Bodies Main.StepOk Main.LoopInv Main.WinLoop Main.Values Main.Horner Main.Setup Main.Start Main.SetupChecks Main.SetupEnd Cert.Guards Main.Final Main.FinalMain Main.Range Main.Impl Main.Export Math.BN254.
From Common Require Import Math.Prime.
From BN254 Require Import Math.Primes.
From BN254 Require Math.Fields Math.Flat Math.Fp2 Math.Curves Math.Constants Math.Lines Math.Frobenius.
From Common Require Math.Affine Math.GroupLaw Math.PointGroup Math.GroupModel.
From BN254 Require Math.GroupOrders.
From BN254 Require Tests.CrossCheck.
From BN254 Require Algebra.Counts Algebra.Param Algebra.RootCount Algebra.Torus Algebra.T6 Algebra.Residue Algebra.Steps Algebra.Link Algebra.LinkND.

Goal True. Proof. idtac "reduce_exact (level 1): the CRT-Montgomery reduction is exact below CRT_MAX". Abort.
Print Assumptions reduce_exact.

Goal True. Proof. idtac "reduce_mod_p (level 1): in F_p, the reduction is S R^-1". Abort.
Print Assumptions reduce_mod_p.

Goal True. Proof. idtac "fp_mul_correct (pilot): fp_mul.simpl accepts exactly the right witnesses". Abort.
Print Assumptions fp_mul_correct.

Goal True. Proof. idtac "BITS8_eval, DIGIT8_eval (level 0): a byte becomes its bits, and its value as a nested sum". Abort.
Print Assumptions BITS8_eval.
Print Assumptions DIGIT8_eval.

Goal True. Proof. idtac "eval_select (level 0): the case tree on DIGIT8 reaches the table entry of the byte". Abort.
Print Assumptions eval_select.

Goal True. Proof. idtac "TOP2_correct (level 0): TOP2 accepts six words exactly when each is below 2^254". Abort.
Print Assumptions TOP2_correct.
Goal True. Proof. idtac "acheck_sound (level 1): the block IR's checker is sound, for every input". Abort.
Print Assumptions acheck_sound.
Goal True. Proof. idtac "cfacts_sound (level 1): a run of a checked term that succeeds satisfies every equation its eq-checks (BEq) test". Abort.
Print Assumptions cfacts_sound.
Goal True. Proof. idtac "EVAL_spec (level 1): EVAL returns a word within EVAL_HI whose field element is a(t), by Horner". Abort.
Print Assumptions EVAL_spec.
Goal True. Proof. idtac "guards_sound (level 1): a run that succeeds has passed its top-2-bit checks". Abort.
Print Assumptions guards_sound.
Goal True. Proof. idtac "STEP_D__spec (level 1): STEP_D_ gives the next loop state, within the loop's bounds, as the doubling step in F_p". Abort.
Print Assumptions STEP_D__spec.
Goal True. Proof. idtac "QCHUNK_spec (level 1): if QCHUNK succeeds, Q's 8 words are below 2^254 and it gives the next Horner sum, within its bound". Abort.
Print Assumptions QCHUNK_spec.
Goal True. Proof. idtac "T6_spec (level 1): T6 gives (sigma + B2, sigma - B2) at z, within its bounds". Abort.
Print Assumptions T6_spec.
Goal True. Proof. idtac "STEP_D_spec (level 1): if STEP_D succeeds, a is below 2^254 and it gives the next committed loop state, within the loop's bounds, as the doubling step in F_p". Abort.
Print Assumptions STEP_D_spec.
Goal True. Proof. idtac "STEP_A_spec (level 1): if STEP_A succeeds, a is below 2^254 and it gives the next committed loop state, within the loop's bounds, as the addition step in F_p". Abort.
Print Assumptions STEP_A_spec.
Goal True. Proof. idtac "relations_fixture, combine_fixture (spec): the port of pairing.relations gives the generator's 128 relations and S on the fixture". Abort.
Print Assumptions relations_fixture.
Print Assumptions combine_fixture.
Goal True. Proof. idtac "stepd_step, stepdc_step, stepa_step (spec): on the loop's values at z, each step function's spec is one step of relations' loop, its relations added to se and so". Abort.
Print Assumptions stepd_step.
Print Assumptions stepdc_step.
Print Assumptions stepa_step.
Goal True. Proof. idtac "main_loop_term, main_loop_kinds (main): main's loop is its 88 steps in order, step k of kind STEPS[k], committing as COMMIT[k]". Abort.
Print Assumptions main_loop_term.
Print Assumptions main_loop_kinds.
Goal True. Proof. idtac "body_d_, body_dc, body_am, body_ap (main): a shared step body that succeeds is its step function on its part of the state, the transcript absorbing the leaf, and the rest kept". Abort.
Print Assumptions body_d_.
Print Assumptions body_dc.
Print Assumptions body_am.
Print Assumptions body_ap.
Goal True. Proof. idtac "step_d_ok, step_dc_ok, step_ap_ok, step_am_ok (main): a shared step of main's loop that succeeds takes a state matching Relations' state at z (and se, so) to one matching the next, the committed words below 2^254; n1501_neg: n1501 is -Y_B". Abort.
Print Assumptions step_d_ok.
Print Assumptions step_dc_ok.
Print Assumptions step_ap_ok.
Print Assumptions step_am_ok.
Print Assumptions n1501_neg.
Goal True. Proof. idtac "loop_inv, shared_step_ok (main): if each step keeps the invariant, a run of main's loop that succeeds ends in Relations' state at z with se, so its Horner sums; the 81 shared steps keep it, given their leaf and constants (leaf_ok)". Abort.
Print Assumptions loop_inv.
Print Assumptions shared_step_ok.
Goal True. Proof. idtac "win_step_ok, step39_ok .. step76_ok (main): the 5 addition steps with windows keep the invariant, given their leaf, constants and windows at X (wleaf_ok)". Abort.
Print Assumptions win_step_ok.
Print Assumptions step39_ok.
Print Assumptions step46_ok.
Print Assumptions step52_ok.
Print Assumptions step67_ok.
Print Assumptions step76_ok.
Goal True. Proof. idtac "win_step_okF, step86_ok, step87_ok (main): the Frobenius steps F1, F2 keep the invariant, given their leaf, constants, windows and, for F1, m1 = psi(B) (m1_ok); steps_ok: so do all 88 steps". Abort.
Print Assumptions win_step_okF.
Print Assumptions step86_ok.
Print Assumptions step87_ok.
Print Assumptions steps_ok.
Goal True. Proof. idtac "leaf_ok_all, wleaf_gen, main_steps_ok, main_loop_ok (main): with the witness's values (values_of) and the program's line constants (LINES), the leaves and constants give the step lemmas' premises, if each leaf has its declared type (leaves_typed); so a run of the loop that succeeds ends in Relations' state". Abort.
Print Assumptions leaf_ok_all.
Print Assumptions wleaf_gen.
Print Assumptions main_steps_ok.
Print Assumptions main_loop_ok.
Goal True. Proof. idtac "horner_loop, combine_relations (main): the loop's sums se and so are combine_rels' even and odd sums over the steps' relations, so combine_rels of relations is so r^2 + R3 + r z ((se r^2 + R1) r^2 + R2)". Abort.
Print Assumptions horner_loop.
Print Assumptions combine_relations.
Goal True. Proof. idtac "setup_start (main): a run of main's setup (main_setup, the part of main before the loop) that succeeds checks a_c by TOP2 and starts the loop on ((st, h), run), from its core's ((st, run), end) and n1488's transcript h". Abort.
Print Assumptions setup_start.
Goal True. Proof. idtac "setup_sr_ok, setup_sr_spec (main): setup's core without its checks and END values (setup_sr) gives its (st, run), and the checker (with lin_const, BLin) gives them as bounds and field expressions in the input's words". Abort.
Print Assumptions setup_sr_ok.
Print Assumptions setup_sr_spec.
Goal True. Proof. idtac "setup_linv, setup_loop_ok (main): setup's (st, run) are the loop's start at z (N = c_m, D = c_p, B, se = so = 0, m1 = psi(B), X the public input), so a run of setup then the loop that succeeds ends in Relations' state after the 88 steps (linv)". Abort.
Print Assumptions setup_linv.
Print Assumptions setup_loop_ok.
Goal True. Proof. idtac "input_matches, main_start_ok (main): main's input from 17 256-bit words (the points and a_c in Montgomery form, as Prover.seal writes them) matches the checker's input, a_c by TOP2; so a run of setup then the loop on them that succeeds ends in loop_end". Abort.
Print Assumptions input_matches.
Print Assumptions main_start_ok.
Goal True. Proof. idtac "setup_on_curve, main_on_curve (main): a run of setup that succeeds has -A, C on E (y^2 = x^3 + 3) and B on E' (y^2 = x^3 + 3/xi)". Abort.
Print Assumptions setup_on_curve.
Print Assumptions main_on_curve.
Goal True. Proof. idtac "eval_sh2, tsel_eval, setup_end_spec (main): tau's select taken out of setup's END part (tau = entry (X0 / 2^248) mod 64 of the table, X0 the public input word); with tau's words as variables 17-22 the checker reads the END values". Abort.
Print Assumptions eval_sh2.
Print Assumptions tsel_eval.
Print Assumptions setup_end_spec.
Goal True. Proof. idtac "en_out_ok, setup_end_ok, main_end (main): setup's END values in F_p: pn, -pd (last_relation's factors), r^4, z r, z^12, z^14, z^16". Abort.
Print Assumptions en_out_ok.
Print Assumptions setup_end_ok.
Print Assumptions main_end.
Goal True. Proof. idtac "guardsp_sound, cfacts_guarded, noread_sound: a check's guards through argument packs, and an input part it never reads". Abort.
Print Assumptions guardsp_sound.
Print Assumptions cfacts_guarded.
Print Assumptions noread_sound.
Goal True. Proof. idtac "id_identity (main): a run of final's identity check that succeeds has S(z) = Q'(z^2) z M(z) in its input's variables". Abort.
Print Assumptions id_identity.
Print Assumptions id_tight_ok.
Goal True. Proof. idtac "env_matches, final_s, final_qz, main_final_identity (main): on main's input, combine_rels of the relations at z = Q'(z^2) z (z^12 - 18 z^6 + 82) in F_p". Abort.
Print Assumptions inst_bound.
Print Assumptions env_matches.
Print Assumptions final_s.
Print Assumptions final_qz.
Print Assumptions main_final_identity.
Goal True. Proof. idtac "main_final_hashes (main): r = SHA(h), h the transcript after the loop, and z = SHA(r, Q)". Abort.
Print Assumptions main_final_hashes.
Goal True. Proof. idtac "n10965_eq, main_range (main): main's range check is lt_const_check of the public input word against r; a run that succeeds has W 0 < r". Abort.
Print Assumptions n10965_eq.
Print Assumptions main_range.
Goal True. Proof. idtac "main_impl (main, the binding B as a parameter until M7b): a run of comp w_in (comp (pair M B) unit) that succeeds has -A, C on E and B on E', the public input below r, the committed words below 2^254 (a_c, the loop's committed leaves, Q), combine_rels at z = Q'(z^2) z M(z) in F_p, r = SHA(transcript), z = SHA(r, Q)". Abort.
Print Assumptions main_impl.
Goal True. Proof. idtac "lift_ok, wfree_eval: a term read through (v, H), its witness nodes as projections of H, computes what it did on v; a term with no witness nodes does not depend on the env". Abort.
Print Assumptions lift_ok.
Print Assumptions wfree_eval.
Goal True. Proof. idtac "export_lift, export_main (export): the export is main's check with its 89 witness nodes read from the hints, so on (m, H) it computes main's check on m with the witness henv H (any env)". Abort.
Print Assumptions export_lift.
Print Assumptions export_main.
Goal True. Proof. idtac "export_impl (export): a run of the export on main's words and hints (L, Q) that succeeds has what main_impl states (impl_spec), with the witness henv (L, Q)". Abort.
Print Assumptions export_impl.
Goal True. Proof. idtac "p_of_x, r_of_x, r_trace, FR_eq (M6a): p and r are BN254's polynomials at x, r = p + 1 - t with t = 6x^2 + 1, and the range check's FR is r". Abort.
Print Assumptions p_of_x.
Print Assumptions r_of_x.
Print Assumptions r_trace.
Print Assumptions FR_eq.
Goal True. Proof. idtac "ate_naf_ok, steps_count (M6a): ATE_NAF is a non-adjacent form of 6x + 2 (top digit 1), and the loop has 65 doublings, 8 + 13 additions of +-Q and 2 Frobenius additions". Abort.
Print Assumptions ate_naf_ok.
Print Assumptions steps_count.
Goal True. Proof. idtac "fermat, pocklington, check_cert_ok (M6a): Fermat's little theorem, Pocklington's criterion, and the certificate checker is sound". Abort.
Print Assumptions fermat.
Print Assumptions pocklington.
Print Assumptions check_cert_ok.
Goal True. Proof. idtac "p_prime, r_prime (M6a): p and r are prime (69 Pocklington certificates)". Abort.
Print Assumptions p_prime.
Print Assumptions r_prime.
Goal True. Proof. idtac "Fields (M6a): BN254's tower in MathComp: F_p2 = F_p[u]/(u^2+1), F_p6 = F_p2[v]/(v^3-xi), F_p12 = F_p6[w]/(w^2-v), each modulus monic irreducible (-1 not a square, xi = 9+u not a cube, v not a square), and their sizes". Abort.
Print Assumptions Math.Fields.pn_prime.
Print Assumptions Math.Fields.neg1_not_square.
Print Assumptions Math.Fields.h2_mi.
Print Assumptions Math.Fields.xi2_not_cube.
Print Assumptions Math.Fields.h6_mi.
Print Assumptions Math.Fields.v6_not_square.
Print Assumptions Math.Fields.h12_mi.
Print Assumptions Math.Fields.card_F2.
Print Assumptions Math.Fields.card_F6.
Print Assumptions Math.Fields.card_F12.
Goal True. Proof. idtac "Flat (M6a): F_p[w]/(w^12 - 18w^6 + 82) is F_p12: M(w) = 0, evaluation at w is a ring morphism and a bijection, with inverse poly.from_tower, and phi maps F_p2 as the tower does". Abort.
Print Assumptions Math.Flat.M_root.
Print Assumptions Math.Flat.to_flatD.
Print Assumptions Math.Flat.to_flatM.
Print Assumptions Math.Flat.to_flat1.
Print Assumptions Math.Flat.to_flatX.
Print Assumptions Math.Flat.from_towerK.
Print Assumptions Math.Flat.to_flat_bij.
Print Assumptions Math.Flat.to_flatK.
Print Assumptions Math.Flat.to_flat_phi.
Goal True. Proof. idtac "Fp2 (M6a): curve.py's add2, mul2, sqr2, norm2 on field values (fp.py's blocks per component; normalize keeps the value) are F_p2's +, *, squaring and identity". Abort.
Print Assumptions Math.Fp2.normalize_spec.
Print Assumptions Math.Fp2.mul2_leaves0.
Print Assumptions Math.Fp2.mul2_leaves1.
Print Assumptions Math.Fp2.sqr2_leaves0.
Print Assumptions Math.Fp2.sqr2_leaves1.
Print Assumptions Math.Fp2.mul2_f2mul.
Print Assumptions Math.Fp2.sqr2_f2mul.
Print Assumptions Math.Fp2.psi2_add2.
Print Assumptions Math.Fp2.psi2_mul2.
Print Assumptions Math.Fp2.psi2_sqr2.
Print Assumptions Math.Fp2.psi2_norm2.
Goal True. Proof. idtac "Curves (M6a): on_g1/on_g2 mean on E: y^2 = x^3 + 3 and on E': y^2 = x^3 + 3/xi; the untwist (x w^2, y w^3) maps E'(F_p2) into E(F_p12) and keeps the affine addition and doubling formulas". Abort.
Print Assumptions Math.Curves.on_g1_E.
Print Assumptions Math.Curves.on_g2_E'.
Print Assumptions Math.Curves.b2_xi.
Print Assumptions Math.Curves.b2_div.
Print Assumptions Math.Affine.scale_add.
Print Assumptions Math.Affine.scale_dbl.
Print Assumptions Math.Affine.fmap2_add.
Print Assumptions Math.Affine.fmap2_dbl.
Print Assumptions Math.Curves.w6_xi.
Print Assumptions Math.Curves.untwist_on.
Print Assumptions Math.Curves.untwist_add.
Print Assumptions Math.Curves.untwist_dbl.
Goal True. Proof. idtac "Constants (M6a): THREE_HALVES is 3/2 in F_p, KAPPA is 1/(3 xi) in F_p2, OMEGA = xi^((p^2-1)/3) is a nontrivial cube root of 1 in F_p". Abort.
Print Assumptions Math.Constants.half3_val.
Print Assumptions Math.Constants.half3_F.
Print Assumptions Math.Constants.kappa_mul.
Print Assumptions Math.Constants.kappa_F.
Print Assumptions Math.Constants.R3_omega.
Print Assumptions Math.Constants.omega_frob.
Print Assumptions Math.Constants.omega_cube.
Print Assumptions Math.Constants.omega_neq1.
Goal True. Proof. idtac "Lines (M6a): the slope equations pick the chord and tangent slopes; the line at P in E(F_p) through the untwisted T with the untwisted slope is yP - lambda xP w + (lambda xT - yT) w^3".  Abort.
Print Assumptions Math.Affine.line_at_chord.
Print Assumptions Math.Affine.slope_add_iff.
Print Assumptions Math.Affine.slope_dbl_iff.
Print Assumptions Math.Affine.line_scale.
Print Assumptions Math.Lines.untwist_add_l.
Print Assumptions Math.Lines.untwist_dbl_l.
Print Assumptions Math.Lines.line_untwist.
Print Assumptions Math.Lines.line_chord.
Print Assumptions Math.Lines.line_tangent.
Goal True. Proof. idtac "Frobenius (M6a): pi^n(w) = t_n (FROB_W) for n = 1..3 and pi^n(a) = a(t_n); psi = g2_frobenius keeps E' and the formulas (untwist . psi = pi . untwist); psi^2 (x, y) = (omega x, -y); psi^3 by FROB3". Abort.
Print Assumptions Math.Frobenius.iter_Fr.
Print Assumptions Math.Frobenius.Fr_E.
Print Assumptions Math.Frobenius.psi2_conj.
Print Assumptions Math.Frobenius.Fr_w.
Print Assumptions Math.Frobenius.iter_Fr_w.
Print Assumptions Math.Frobenius.frob_w1.
Print Assumptions Math.Frobenius.frob_w2.
Print Assumptions Math.Frobenius.frob_w3.
Print Assumptions Math.Frobenius.frob_w6.
Print Assumptions Math.Frobenius.iter_Fr_hm.
Print Assumptions Math.Frobenius.frob_tw.
Print Assumptions Math.Frobenius.psi_g2.
Print Assumptions Math.Frobenius.untwist_psi.
Print Assumptions Math.Frobenius.psi_on.
Print Assumptions Math.Frobenius.psi_add.
Print Assumptions Math.Frobenius.psi_dbl.
Print Assumptions Math.Frobenius.psi_psi.
Print Assumptions Math.Frobenius.psi3.
Goal True. Proof. idtac "Group law (M6a): on y^2 = x^3 + b (2, 3, b nonzero), the chord-tangent addition is an abelian group law: identity, inverses, closure, commutativity, cancellation and associativity (the eight chord/tangent identities)". Abort.
Print Assumptions Math.GroupLaw.add0p.
Print Assumptions Math.GroupLaw.addp0.
Print Assumptions Math.GroupLaw.addN.
Print Assumptions Math.GroupLaw.oc_add.
Print Assumptions Math.GroupLaw.addC.
Print Assumptions Math.GroupLaw.neg_add.
Print Assumptions Math.GroupLaw.cancel.
Print Assumptions Math.GroupLaw.addNK.
Print Assumptions Math.GroupLaw.addI.
Print Assumptions Math.GroupLaw.idA1.
Print Assumptions Math.GroupLaw.idA2.
Print Assumptions Math.GroupLaw.idA3.
Print Assumptions Math.GroupLaw.idA4.
Print Assumptions Math.GroupLaw.idA5.
Print Assumptions Math.GroupLaw.idA6.
Print Assumptions Math.GroupLaw.idA7.
Print Assumptions Math.GroupLaw.idA8.
Print Assumptions Math.GroupLaw.addA.
Goal True. Proof. idtac "Group orders (M6a), from Hasse's bound (labelled axiom, trusted base item 2): #E(F_p) = r; #E'(F_p2) = r (2p - r), cyclic with a generator checked by computation; psi(Q) = [mu] Q on the l-torsion for each (l, mu) of PSI_EIGEN". Abort.
Print Assumptions Math.PointGroup.order_eq.
Print Assumptions Math.PointGroup.order_dvd_card.
Print Assumptions Math.PointGroup.gen_all.
Print Assumptions Math.PointGroup.prime_torsion.
Print Assumptions Math.PointGroup.bmul_mulp.
Print Assumptions Math.CofactorPrimes.cofactor_primes.
Print Assumptions Math.GroupModel.mo_tbm.
Print Assumptions Math.GroupCerts.G1_cert.
Print Assumptions Math.GroupOrders.psio_add.
Print Assumptions Math.GroupOrders.card_E.
Print Assumptions Math.GroupOrders.card_E'.
Print Assumptions Math.GroupOrders.cyclic_E'.
Print Assumptions Math.GroupOrders.psi_eigen.
Goal True. Proof. idtac "Cross-check (M6a): the Rocq definitions (constants, F_p2, the curve checks, the chord-tangent law and [k]B, psi and the loop's added points, a step's line and the Frobenius in the flat form at z) give bn254.py's results on random points". Abort.
Print Assumptions Tests.CrossCheck.cross_consts.
Print Assumptions Tests.CrossCheck.cross_on_curve.
Print Assumptions Tests.CrossCheck.cross_g2_law.
Print Assumptions Tests.CrossCheck.cross_mul.
Print Assumptions Tests.CrossCheck.cross_psi.
Print Assumptions Tests.CrossCheck.cross_lines.
Print Assumptions Tests.CrossCheck.cross_frob.
Goal True. Proof. idtac "M6b's facts by computation: r | LAMBDA, 27 | h, 3 does not divide p^6 + 1, gcd(LAMBDA/r, (p^6+1)/r) = 1; the twist's order r(2p - r) is odd; no addition of the loop meets T = Q (additions_avoid_q, frob_avoid), and the loop reaches 6x + 2". Abort.
Print Assumptions Algebra.Counts.r_dvd_lambda.
Print Assumptions Algebra.Counts.h_27.
Print Assumptions Algebra.Counts.p6_not3.
Print Assumptions Algebra.Counts.lambda_coprime.
Print Assumptions Algebra.Counts.twist_odd.
Print Assumptions Algebra.Counts.additions_avoid_q.
Print Assumptions Algebra.Counts.frob_avoid.
Print Assumptions Algebra.Counts.kend_ate.
Print Assumptions Algebra.Counts.end_avoid.
Print Assumptions Algebra.Counts.kadds_pos.
Goal True. Proof. idtac "Parametricity (M6b): a map that carries a ring's operations carries the relations and their combination; so the program's numbers at z are the polynomial relations evaluated at z, and the relations read in F_p12 are the polynomials at w". Abort.
Print Assumptions Algebra.Param.relations_hom.
Print Assumptions Algebra.Param.combine_hom.
Print Assumptions Algebra.Param.eval_hom.
Print Assumptions Algebra.Param.num_hom.
Print Assumptions Algebra.Param.relations_at_z.
Print Assumptions Algebra.Param.combine_at_z.
Goal True. Proof. idtac "Root counting (M6b): if the program's S(z) = Q(z) M(z), then M divides every relation, or r is a root of a nonzero P_k (at most size(M)(max c + 1) such r), or z is a root of the nonzero S - Q M". Abort.
Print Assumptions Algebra.RootCount.root_countE.
Print Assumptions Algebra.RootCount.bad_rE_card.
Print Assumptions Algebra.RootCount.cexps_uniq.
Print Assumptions Algebra.RootCount.combine_poly.
Print Assumptions Algebra.RootCount.dvd_Xn.
Print Assumptions Algebra.RootCount.root_count_gen.
Print Assumptions Algebra.RootCount.root_count_prog.
Goal True. Proof. idtac "The torus (M6b): conj = pi^6 is w -> -w and fixes F_p6; T2 = {f : conj(f) f = 1} is a group; E(f) = conj(f)/f is in T2; c(a) = (a + w)/(a - w) is in T2, E(a + w) = c(a)^-1, and every g in T2 other than 1 is some c(a)". Abort.
Print Assumptions Algebra.Torus.conj_hm.
Print Assumptions Algebra.Torus.conj_fix.
Print Assumptions Algebra.Torus.aw_neq0.
Print Assumptions Algebra.Torus.T2_exp.
Print Assumptions Algebra.Torus.easy_T2.
Print Assumptions Algebra.Torus.cw_T2.
Print Assumptions Algebra.Torus.easy_aw.
Print Assumptions Algebra.Torus.compress.
Goal True. Proof. idtac "The window factors (M6b): read in F_p12, sigma(b) is odd in w; g = (sigma + b2)/(sigma - b2) is in T2 and is (s + 1)/(s - 1) for s = b0 w + b1 w^3 + b2 w^5 with b0 b2 - b1^2 = kappa; a step's window product on D is the conjugate of N's". Abort.
Print Assumptions Algebra.T6.sigma12.
Print Assumptions Algebra.T6.sig_conj.
Print Assumptions Algebra.T6.fac_neq0.
Print Assumptions Algebra.T6.gfac_T2.
Print Assumptions Algebra.T6.easy_fac.
Print Assumptions Algebra.T6.b0_kappa.
Print Assumptions Algebra.T6.gfac_s.
Print Assumptions Algebra.T6.wfold12.
Print Assumptions Algebra.T6.conj_wN.
Print Assumptions Algebra.T6.wN_neq0.
Goal True. Proof. idtac "The residue witness (M6b): for f <> 0 in F_p12, f^h = 1 iff E(f) = c^Lambda for some c in T2, Lambda = 6x + 2 + p - p^2 + p^3; c^Lambda = c^(6x+2) pi(c) pi^2(c)^-1 pi^3(c); what conj fixes and c^Lambda vanish under h". Abort.
Print Assumptions Algebra.Residue.residue.
Print Assumptions Algebra.Residue.final_easy.
Print Assumptions Algebra.Residue.GT_T2.
Print Assumptions Algebra.Residue.lambda_split.
Print Assumptions Algebra.Residue.lambda_split_inv.
Print Assumptions Algebra.Residue.fixed_h.
Print Assumptions Algebra.Residue.lambda_h.
Print Assumptions Algebra.Residue.final_conj.
Goal True. Proof. idtac "The loop's steps (M6b): a slope relation is the group law (y <> 0 at a doubling, T <> Q at an addition, from #E' = r(2p - r) odd, gcd(k -+ 1, #E') = 1 and psi's eigenvalues on each prime component); the run of STEPS ends at [6x+2]B + psi(B) - psi^2(B); if that is -psi^3(B), [r] B = O". Abort.
Print Assumptions Algebra.Steps.step_dbl.
Print Assumptions Algebra.Steps.step_add.
Print Assumptions Algebra.Steps.no_2tors.
Print Assumptions Algebra.Steps.f1_neq.
Print Assumptions Algebra.Steps.f2_neq.
Print Assumptions Algebra.Steps.end_g2.
Print Assumptions Algebra.Steps.loop86.
Print Assumptions Algebra.Steps.steps_run.
Print Assumptions Algebra.Steps.steps_g2.
Goal True. Proof. idtac "The links, points (M6b): if M divides every relation, they are 0 in F_p12; their slope relations are a run of B's group law over STEPS, which ends at -psi^3(B); so B is in G2 and every step is the group law". Abort.
Print Assumptions Algebra.Link.rels12_zero.
Print Assumptions Algebra.Link.qpt12.
Print Assumptions Algebra.Link.step12.
Print Assumptions Algebra.Link.run12.
Print Assumptions Algebra.Link.link_points.
Print Assumptions Algebra.Link.link_g2.
Print Assumptions Algebra.Link.link_good.
Goal True. Proof. idtac "The links, N and D (M6b): if every relation is 0 in F_p12 and the run's factors are not, D = conj N along the run, D is the run of the step factors (windows, B's line at P, delta's at C) times a conj-fixed u, and X = run * pi(cp) pi^2(cm) pi^3(cp) (a_tau + w) is fixed by conj". Abort.
Print Assumptions Algebra.LinkND.frob_even12.
Print Assumptions Algebra.LinkND.step12D.
Print Assumptions Algebra.LinkND.run12D.
Print Assumptions Algebra.LinkND.last12.
Print Assumptions Algebra.LinkND.link_nd.

Goal True. Proof. idtac "Blocks (level 1): each F_p block of fp.py and curve.py: its word, bound and value in F_p". Abort.
Print Assumptions mul_spec.
Print Assumptions sqr_spec.
Print Assumptions mul_const_spec.
Print Assumptions reduce_dot_spec.
Print Assumptions lin_const_spec.
Print Assumptions add_spec.
Print Assumptions neg_spec.
Print Assumptions sub_spec.
Print Assumptions assert_eq_const_spec.
Print Assumptions zero_check_spec.
Print Assumptions eq_check_spec.
Print Assumptions lt_const_spec.

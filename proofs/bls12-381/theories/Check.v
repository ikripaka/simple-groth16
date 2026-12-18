(** * The BLS12-381 results, and what they rest on (J3)

    Copied from groth16-bn254/theories/Check.v (pattern only).  What changed: the end theorem [main_sound]
    (Join/Sound.v), after track A's report ([CheckImpl.v]) and track B's ([CheckMath.v]), which this file requires.
    [just bls::prove] builds it and prints, for each theorem, the axioms it depends on.  The only one allowed is
    labelled axiom 2 of roadmap.md, [Common.Math.Hasse.hasse]; bilinearity (labelled axiom 3) is the hypothesis
    [bilinear_l] of [main_sound], not an axiom (D-B-18).  The model of Simplicity (axiom 1) is definitions, so it
    does not show here.  "Closed under the global context" means none.  For the fixture's key, [main_sound]'s
    hypotheses on the key are computations: [Join/Fixture.v] (out of [prove], `just bls::check-join`). *)

From BLS12381 Require CheckImpl CheckMath.
From BLS12381 Require Import Join.Consts Join.Impl2Math Join.Sound.

Goal True. Proof. idtac "J2 prog_links: main's window and tau tables, read in F_p6, are the key's constants c, for every X". Abort.
Print Assumptions prog_links.

Goal True. Proof. idtac "J1 eq_at_z, challenges, curves_of: main_impl's facts on Z read in F_p (r, r2, z = cR phi(word))". Abort.
Print Assumptions eq_at_z.
Print Assumptions challenges.
Print Assumptions curves_of.

Goal True. Proof. idtac "J1 main_sound: main accepts => X bound, r and z hashed, and verify accepts (A, B, C) for X, or a bad (r, r2), or a bad z". Abort.
Check main_sound.
Print Assumptions main_sound.

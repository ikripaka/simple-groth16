(** * Track B's results, and what they rest on

    Copied from groth16-bn254/theories/Check.v (pattern only).  What changed: track B's theorems (B1-B9), not
    the program's.  [just bls::prove] builds this file and prints, for each theorem, the axioms it depends on.
    The only one allowed is labelled axiom 2 of roadmap.md, [Common.Math.Hasse.hasse]; bilinearity (axiom 3) is
    a hypothesis of [Sound.relations_sound] and [Constants.keys_sound], not an axiom (D-B-18).  "Closed under
    the global context" means none.  The fixture runs ([Spec/RunFixture.v], [Keys/RunKeys.v]) are out of
    [prove] (20 min each): [just bls::run-spec], [just bls::check-keys]. *)

From BLS12381 Require Math.Primes Math.CofactorPrimes Math.Flat Math.Curves Math.Frobenius Math.Lines Math.G2
  Math.GroupOrders.
From BLS12381 Require Algebra.Torus Algebra.Residue Algebra.Steps Algebra.MillerSpec Algebra.PairNeg Algebra.Core
  Algebra.Param Algebra.RootCount Algebra.RootCount2 Algebra.RootProg Algebra.Degree Algebra.Link
  Algebra.LinkMiller Algebra.Sound Algebra.BadCount.
From BLS12381 Require Spec.Equation Spec.ZMorph Keys.Lines Keys.Windows Keys.Constants Keys.Bilinear.

Goal True. Proof. idtac "B1 p_prime, r_prime: p and r are prime (Pocklington certificates)". Abort.
Print Assumptions Primes.p_prime.
Print Assumptions Primes.r_prime.

Goal True. Proof. idtac "B5 psi_on, psi_add, psi_dbl: psi maps E' to E' and is a group map". Abort.
Print Assumptions Frobenius.psi_on.
Print Assumptions Frobenius.psi_add.
Print Assumptions Frobenius.psi_dbl.

Goal True. Proof. idtac "B6 card_E, g2_member: the group orders, and psi(Q) = [x]Q gives Q in G2". Abort.
Print Assumptions GroupOrders.card_E.
Print Assumptions G2.g2_member.

Goal True. Proof. idtac "B7 residue: the residue witness gives f^h = 1 from conj(X) = X". Abort.
Print Assumptions Residue.residue.

Goal True. Proof. idtac "B8 steps_g2: a valid run of B that ends at -psi(B) gives [r]B = O". Abort.
Print Assumptions Steps.steps_g2.

Goal True. Proof. idtac "B8 miller_link: the program's product of scaled lines is the spec's Miller value". Abort.
Print Assumptions MillerSpec.miller_link.

Goal True. Proof. idtac "B8 core_sound: on F_p12 values, the runs, the end and conj(X) = X give the pairing equation". Abort.
Print Assumptions Core.core_sound.

Goal True. Proof. idtac "B8 root_count_prog: S(z) = Q(z) M(z) gives M | every relation, or (r, r2) bad, or z a root". Abort.
Print Assumptions RootProg.root_count_prog.

Goal True. Proof. idtac "B8 deg_SQM: size (S - Q M) <= max(159, size Q + 12)". Abort.
Print Assumptions Degree.deg_SQM.

Goal True. Proof. idtac "B8 bad_words, bad_z_words: how many hash words give a bad (r, r2) or a bad z". Abort.
Print Assumptions BadCount.bad_words.
Print Assumptions BadCount.bad_z_words.

Goal True. Proof. idtac "B8 link_points, link_miller: Relations' relations read in F_p12". Abort.
Print Assumptions Link.link_points.
Print Assumptions LinkMiller.link_miller.

Goal True. Proof. idtac "B8 relations_sound, relations_verify: the relations give [r]B = O and the Groth16 equation". Abort.
Print Assumptions Sound.relations_sound.
Print Assumptions Sound.relations_verify.

Goal True. Proof. idtac "B9 verify_equation, verify_Z: Groth16 Verify is the pairing equation; the Z tower computes it". Abort.
Print Assumptions Equation.verify_equation.
Print Assumptions ZMorph.verify_Z.

Goal True. Proof. idtac "B9 keys_sound, delta_sound, keys_sound_bilinear: the key checker's constants are the key's". Abort.
Print Assumptions Constants.keys_sound.
Print Assumptions Constants.delta_sound.
Print Assumptions Bilinear.keys_sound_bilinear.

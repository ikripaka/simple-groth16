(** * [contract_sound]: a spend of the contract's CMR (J4d)

    New (no BN254 counterpart, D-G-24).  The chain checks a spend against the CMR the contract commits to
    ([CmrMain.contract_cmr], main's): the spend carries a program P ([MerkleRoot.rterm]) with that CMR, maybe
    pruned, with a value per witness node, and runs it on the transaction (whose hash sig_all_hash gives: [sh]).
    [contract_sound]: if P runs ([reval]), then [main_sound]'s conclusion holds for the witness values P gives,
    read by name ([spend_env]), or P and main's commitment hold a collision of the CMR's node hash, which
    [Prune.coll] finds by walking both (labelled axiom 4 is that nobody can produce one; D-G-26).

    The composition of [Prune.spend_sound] (with [CmrMain]'s three computations: sig_all_hash's path, each
    witness name once, the CMR) and [Sound.main_sound].  Hypotheses: [main_sound]'s, the witness's types
    stated on [spend_env] (the chain type-checks each value against main's types); any [ox] (what disconnect
    and the jets the model leaves out compute) and any [ocmr] (those jets' CMRs). *)

From Stdlib Require Import ZArith List String.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.MerkleRoot Simplicity.Prune.
From BLS12381 Require Import Base.Params Math.Fields Spec.BLS12381 Spec.Groth16 Spec.Instance Spec.Bilinear.
From BLS12381 Require Import Keys.Windows Keys.Constants Keys.Bilinear Join.Consts Join.Impl2Math Join.Sound
  Join.CmrMain.
From BLS12381 Require Main.Start Main.Values Main.FinalMain Main.Impl Generated.MainTop.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.

(** The witness values a spend's program gives, by name. *)
Definition spend_env (P : rterm) (sh : Z) : env := wenv P (Generated.MainTop.main_top sh).

(** A spend's program with the contract's CMR that runs on the transaction runs main, with its values. *)
Lemma contract_runs ox ocmr sh P u :
  cmr ocmr P = contract_cmr -> reval ox sh P VUnit = Some u ->
  eval (spend_env P sh) (Generated.MainTop.main_top sh) VUnit = Some u \/
  collision ocmr P (main_commit sh).
Proof.
  move=> Hm Hr.
  have Hm' : cmr ocmr P = cmr ocmr (main_commit sh) by rewrite Hm main_cmr.
  exact: (spend_sound ox ocmr sh sig_path _ P VUnit u (main_sig_at sh) (main_names_once sh) Hm' Hr).
Qed.

Section Contract.
Hypothesis Bl : bilinear_l.
Variables (vk : vkey) (c : kconst) (ic0 ic1 : g1Z).
Hypothesis Hic : vk_ic vk = [:: ic0; ic1].
Hypotheses (Hk : keys_ok vk c) (Hpts : chk_points vk) (Hc : prog_consts c).

Theorem contract_sound ox ocmr sighash (P : rterm) u E X RW ZW e Qe :
  cmr ocmr P = contract_cmr -> reval ox sighash P VUnit = Some u ->
  Main.Impl.inputs_ok E X RW ZW e -> Main.Values.leaves_typed (spend_env P sighash) ->
  Main.FinalMain.qs_ok Qe ->
  spend_env P sighash "w_in"%string = Some (VPair (Main.Start.input_of E X RW ZW) (encode 8 e)) ->
  spend_env P sighash "wq"%string = Some (Main.FinalMain.q_value Qe) ->
  (X = Main.Impl.bound_x sighash e /\ fs_ok E X RW ZW Qe (spend_env P sighash) /\
   (verify tower_mc vk (proof_of E RW ZW) [:: X] \/ bad_r c E X RW ZW (spend_env P sighash) \/
    bad_z c E X RW ZW Qe (spend_env P sighash)))
  \/ collision ocmr P (main_commit sighash).
Proof.
  move=> Hm Hr Hin Ht HQ Hw Hq.
  case: (contract_runs Hm Hr) => [Hrun | Hcol]; last by right.
  left. exact: (main_sound Bl Hic Hk Hpts Hc Hin Ht HQ Hw Hq Hrun).
Qed.
End Contract.

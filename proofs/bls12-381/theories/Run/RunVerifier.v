(** * The verifier, run inside the model (A2)

    Copied from groth16-bn254/theories/Run/RunVerifier.v (commit a0290b7).  Changed: the program is
    [Generated/MainTop.main_top], the witness is a value per witness node by name, and the cases are the two
    spends that tests/test_bls_example.py gives the Bit Machine.

    [main_top sighash] is main's own text with four parts named (D-A-30): the term [Impl.main_impl] and
    [Contract.contract_sound] are stated about, and whose CMR [Join/CmrMain.v] computes (the contract's).  So
    these runs show that the theorem's central hypothesis, [eval w (main_top sighash) VUnit = Some u], holds
    for a real spend (D-A-33).  [Generated/Witness.v] is the fixture's witness (examples/multiplier_bls12381,
    the proof for the harness's dummy sighash, 134 blocks of padding), [Generated/WitnessOther.v] the witness
    of the proof for another sighash ([_other_sighash]); [tools/wit2rocq.py] writes both.

    These are runs, not proofs about every input: they check the level-0 model (the semantics, the jets,
    SHA-256 and the translation) against rust-simplicity's Bit Machine on the real program.  [just
    bls::prove-run] checks this file; it is not in [prove] (roadmap-impl.md, Log, for its time and memory).
    Evaluate only by [vm_compute]: [cbn]/[simpl] of a run on a concrete input does not finish. *)

From Stdlib Require Import ZArith String List Bool.
From Common Require Import Simplicity.Value Simplicity.Term.
From BLS12381 Require Import Generated.MainTop.
Require BLS12381.Generated.Witness BLS12381.Generated.WitnessOther.
Import ListNotations.

(** The witness as the model's environment: each name's value. *)
Fixpoint lookup (l : list (string * value)) (n : string) : option value :=
  match l with
  | [] => None
  | (m, v) :: l => if String.eqb n m then Some v else lookup l n
  end.

Definition wit := lookup Witness.WITNESS.
Definition wit_other := lookup WitnessOther.WITNESS.

(** The fixture's witness is accepted on its transaction, as the Bit Machine accepts it. *)
Example fixture_accepted : eval wit (main_top Witness.SIGHASH) VUnit = Some VUnit.
Proof. vm_compute. reflexivity. Qed.

(** The second spend, a valid proof for another sighash, is accepted on its own transaction. *)
Example other_accepted : eval wit_other (main_top WitnessOther.SIGHASH) VUnit = Some VUnit.
Proof. vm_compute. reflexivity. Qed.

(** And rejected on the fixture's transaction, as the Bit Machine rejects it there (the binding). *)
Example other_rejected : eval wit_other (main_top Witness.SIGHASH) VUnit = None.
Proof. vm_compute. reflexivity. Qed.

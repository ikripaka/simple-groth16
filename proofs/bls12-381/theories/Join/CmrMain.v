(** * main's commitment: its sig_all_hash node, its witness names, its CMR (J4c)

    New (no BN254 counterpart: BN254's M7b was not started, D-G-24).  Three computations on
    [Generated.MainTop.main_top], main's own text, each for any transaction hash [sh] (D-A-28: the
    program is never run on an input here, only walked):

    - [main_sig_at]: main's one [sig_all_hash] node (main.simpl's [comp unit jet_sig_all_hash], which the
      model writes [Comp Unit (Const 8 sighash)]) is at [sig_path];
    - [main_names_once]: each of main's 80 witness names occurs once in its tree (D-A-30's check, D-G-28),
      so the values a spend gives per occurrence are values per name;
    - [main_cmr]: the CMR of main as the contract commits to it ([main_commit]) is [contract_cmr], the
      one rust-simplicity 0.9.0 computes from main.simpl (roadmap.md, Target).  The kernel evaluates it
      once ([vm_cast_no_check]), in about 3 minutes. *)

From Stdlib Require Import ZArith List String.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Common Require Import Simplicity.MerkleRoot Simplicity.Prune.
From BLS12381 Require Generated.MainTop.
Import ListNotations.

(** The path to main's sig_all_hash node (written from main.simpl's tree by a script; checked by
    [main_sig_at]). *)
Definition sig_path : list bool :=
  [true; false; false; false; true; false; false; false; false; false; true; false; true].

(** main as the contract commits to it: unpruned, its sig_all_hash node the jet. *)
Definition main_commit (sh : Z) : rterm := commit sig_path (Generated.MainTop.main_top sh).

(** The contract's CMR: `deploy compile` of main.simpl (rust-simplicity 0.9.0). *)
Definition contract_cmr : hash :=
  hash_of_Z 0xcb740253000c3fa067160a4f494058949370567c5938548751b5c0c2cafd8427%Z.

Lemma main_sig_at sh : at_path sig_path (Generated.MainTop.main_top sh) = Some (Const 8 sh).
Proof. vm_compute. reflexivity. Qed.

Lemma main_names_once sh : NoDup (tnames (Generated.MainTop.main_top sh)).
Proof. apply nodupb_ok. vm_compute. reflexivity. Qed.

Lemma main_cmr ocmr sh : cmr ocmr (main_commit sh) = contract_cmr.
Proof. vm_cast_no_check (eq_refl contract_cmr). Qed.

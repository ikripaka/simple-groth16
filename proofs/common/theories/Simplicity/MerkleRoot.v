(** * Commitment Merkle roots (CMRs) of Simplicity programs

    Adapted from BlockstreamResearch/simplicity [Coq/Simplicity/MerkleRoot.v] (commit a5ce00c, MIT licence,
    Copyright (c) 2018 Blockstream): its tags ([tag], [commitmentTag], the "Simplicity\x1fCommitment\x1f..."
    prefixes) and its commitment algebra (iden, comp, unit, injl, injr, case, pair, take, drop; assertl and
    assertr hash as case, the pruned branch given by its CMR; fail; witness).  What changed: that file's
    hashes are VST's SHA-256 on [hash256] records; here a hash is eight 32-bit words in Rocq's primitive
    63-bit integers ([hash], [compress]), so that the CMR of a whole program can be computed by [vm_compute]
    (about 33 us per compression, against 3.6 ms for [Sha256.compress] on [Z]).  [compress] is checked against
    [Sha256.compress] below, and every tag below against the constant rust-simplicity hard-codes.  Its type
    roots and identity roots are left out, except the two type roots a word constant's CMR needs.  Added from
    rust-simplicity (simplicity-lang 0.9.0, CC0: [src/merkle/cmr.rs], [src/merkle/tmr.rs],
    [src/jet/init/elements.rs]), which is what the contract's CMR is computed with: disconnect, the CMR of a
    word constant (the identity root of its scribe, wrapped as a jet), and the CMRs of the jets [Jets.v]
    models and of [sig_all_hash], copied as constants (a jet's CMR comes from its specification, which is not
    in the model).

    The programs here are those a spend carries ([rterm]): every kind of Simplicity node, the pruned branches
    of [assertl], [assertr] given by their CMR, and each witness node with its value.  A node's CMR is the hash
    [nh] of its [header]: its kind and its children's CMRs (or its word, or its jet).  The jets [Jets.v] does
    not model are [RXJet i], with CMR [ocmr i] for any table [ocmr]. *)

From Stdlib Require Import ZArith List String Ascii Uint63.
From Common Require Import Simplicity.Value Simplicity.Jets.
From Common Require Sha256.
Import ListNotations.

(** ** SHA-256's compression on primitive integers *)

Record hash := H8 { w0 : int; w1 : int; w2 : int; w3 : int; w4 : int; w5 : int; w6 : int; w7 : int }.

Module C.
Local Open Scope uint63_scope.
Definition m32 : int := 4294967295.
Definition add (a b : int) : int := PrimInt63.land (a + b) m32.
Definition rotr (x n : int) : int :=
  PrimInt63.lor (PrimInt63.lsr x n) (PrimInt63.land (PrimInt63.lsl x (32 - n)) m32).
Definition ch e f g := PrimInt63.lxor (PrimInt63.land e f) (PrimInt63.land (PrimInt63.lxor e m32) g).
Definition maj a b c :=
  PrimInt63.lxor (PrimInt63.lxor (PrimInt63.land a b) (PrimInt63.land a c)) (PrimInt63.land b c).
Definition bs0 a := PrimInt63.lxor (PrimInt63.lxor (rotr a 2) (rotr a 13)) (rotr a 22).
Definition bs1 e := PrimInt63.lxor (PrimInt63.lxor (rotr e 6) (rotr e 11)) (rotr e 25).
Definition ss0 x := PrimInt63.lxor (PrimInt63.lxor (rotr x 7) (rotr x 18)) (PrimInt63.lsr x 3).
Definition ss1 x := PrimInt63.lxor (PrimInt63.lxor (rotr x 17) (rotr x 19)) (PrimInt63.lsr x 10).
Definition K : list int := Eval vm_compute in map Uint63.of_Z Sha256.K.

Definition round (s : hash) (k w : int) : hash :=
  let t1 := add (add (add (add (w7 s) (bs1 (w4 s))) (ch (w4 s) (w5 s) (w6 s))) k) w in
  let t2 := add (bs0 (w0 s)) (maj (w0 s) (w1 s) (w2 s)) in
  H8 (add t1 t2) (w0 s) (w1 s) (w2 s) (add (w3 s) t1) (w4 s) (w5 s) (w6 s).

(** The 64 rounds; the message schedule is the window of its last 16 words. *)
Fixpoint rounds (ks : list int) (s : hash) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : int)
  : hash :=
  match ks with
  | [] => s
  | k :: ks' =>
      let x16 := add (add (add (ss1 x14) x9) (ss0 x1)) x0 in
      rounds ks' (round s k x0) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
  end.

Definition compress (iv l r : hash) : hash :=
  let s := rounds K iv (w0 l) (w1 l) (w2 l) (w3 l) (w4 l) (w5 l) (w6 l) (w7 l)
                        (w0 r) (w1 r) (w2 r) (w3 r) (w4 r) (w5 r) (w6 r) (w7 r) in
  H8 (add (w0 iv) (w0 s)) (add (w1 iv) (w1 s)) (add (w2 iv) (w2 s)) (add (w3 iv) (w3 s))
     (add (w4 iv) (w4 s)) (add (w5 iv) (w5 s)) (add (w6 iv) (w6 s)) (add (w7 iv) (w7 s)).
End C.

(** [compress iv l r]: one SHA-256 compression of the 512-bit block l ‖ r into the midstate iv. *)
Definition compress := C.compress.

(** Hashes as 256-bit numbers (big-endian words, as the bytes of a midstate). *)
Definition hash_of_Z (x : Z) : hash :=
  let w i := Uint63.of_Z (Z.land (Z.shiftr x (32 * (7 - i))) (2 ^ 32 - 1)) in
  H8 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7).
Definition Z_of_hash (h : hash) : Z :=
  Sha256.unwords (map Uint63.to_Z [w0 h; w1 h; w2 h; w3 h; w4 h; w5 h; w6 h; w7 h]).

Definition zero_hash : hash := H8 0 0 0 0 0 0 0 0.

(** [compress] is [Sha256.compress] (two vectors; the tags below test it further). *)
Example compress_test1 :
  Z_of_hash (compress (hash_of_Z Sha256.IV) zero_hash zero_hash)
  = Sha256.compress Sha256.IV 0.
Proof. vm_compute. reflexivity. Qed.
Example compress_test2 :
  let l := 0x0123456789abcdeffedcba98765432100f1e2d3c4b5a69788796a5b4c3d2e1f0%Z in
  let r := 0xdeadbeefcafebabe0011223344556677fffffffffffffffff0f0f0f0a5a5a5a5%Z in
  let iv := 0x9b05688c1f83d9ab5be0cd196a09e667bb67ae853c6ef372a54ff53a510e527f%Z in
  Z_of_hash (compress (hash_of_Z iv) (hash_of_Z l) (hash_of_Z r))
  = Sha256.compress iv (l * 2 ^ 256 + r).
Proof. vm_compute. reflexivity. Qed.

(** ** Tags *)

(** The bytes of a string as a big-endian number. *)
Definition string_Z (s : string) : Z :=
  fold_left (fun acc c => acc * 256 + Z.of_nat (nat_of_ascii c))%Z (list_ascii_of_string s) 0%Z.

(** BIP-340's tagged midstate: SHA-256's state after the block SHA256(t) ‖ SHA256(t) (rust-simplicity's
    [bip340_iv], upstream's [tag]).  The parts of a tag are joined by the byte 0x1f, as upstream's [tag]. *)
Definition tag (ws : list string) : hash :=
  let s := concat (String (ascii_of_nat 31) EmptyString) ws in
  let d := hash_of_Z (Sha256.sha256 (string_Z s) (Z.of_nat (String.length s))) in
  compress (hash_of_Z Sha256.IV) d d.

Definition commitmentTag (t : string) := tag ["Simplicity"; "Commitment"; t]%string.
Definition typeTag (t : string) := tag ["Simplicity"; "Type"; t]%string.

Definition iden_iv := Eval vm_compute in commitmentTag "iden".
Definition comp_iv := Eval vm_compute in commitmentTag "comp".
Definition unit_iv := Eval vm_compute in commitmentTag "unit".
Definition injl_iv := Eval vm_compute in commitmentTag "injl".
Definition injr_iv := Eval vm_compute in commitmentTag "injr".
Definition case_iv := Eval vm_compute in commitmentTag "case".
Definition pair_iv := Eval vm_compute in commitmentTag "pair".
Definition take_iv := Eval vm_compute in commitmentTag "take".
Definition drop_iv := Eval vm_compute in commitmentTag "drop".
Definition disconnect_iv := Eval vm_compute in commitmentTag "disconnect".
Definition witness_iv := Eval vm_compute in commitmentTag "witness".
Definition fail_iv := Eval vm_compute in commitmentTag "fail".
(** A word constant's CMR: rust-simplicity's [CONST_WORD_IV] and the jets' tag. *)
Definition identity_iv := Eval vm_compute in tag ["Simplicity"; "Identity"]%string.
Definition jet_iv := Eval vm_compute in tag ["Simplicity"; "Jet"]%string.
Definition tunit_iv := Eval vm_compute in typeTag "unit".
Definition tsum_iv := Eval vm_compute in typeTag "sum".
Definition tprod_iv := Eval vm_compute in typeTag "prod".

(** The tags are rust-simplicity's ([merkle/cmr.rs], [merkle/tmr.rs]). *)
Example tags_rust :
  map Z_of_hash [unit_iv; iden_iv; injl_iv; injr_iv; take_iv; drop_iv; comp_iv; case_iv; pair_iv;
                 disconnect_iv; witness_iv; fail_iv; identity_iv]
  = [0xc40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7;
     0x541a1a69bd4bcbda7f34310e3078f726443122fbcc1cb5360c7864ec0d323ac0;
     0x54e91d18d8f81f6d2986bb58479a54eb630e9523b69ee8532980d05558194f15;
     0xd70ffdce97777b4dfe31fd9ff5d017a6305d7ec60df3b1bf6d25e81633ded4bf;
     0x505fc081b5ba2acd095067c3dfb8ea126fa15d55cb211e6aed34e8d1e37af0fa;
     0x8a308d38a113a260b4c7145abdc5224deb701379590e0c8c38860bab1271a8a8;
     0x57ec23a2a4778e0158a6217aea3ef7428ba0909273b973fa1432a927843e927a;
     0x295e2a6dc8c5ce59e4edcfe9b4d8f764133aa5514bd3ee8b4b75ec8f4deb08be;
     0x7d5e6dac15b1428a0d260c9429dbe8896593f31f708627ee75b27eeefdd05005;
     0x35338b5b81740c6d67dc1ea3c831e4c0afd86409bc04d0dd4324b7d9d583f4eb;
     0xa0fc8debd6796917c86b77aded82e6c61649889ae8f2ed65b57b41aa9d90e375;
     0x2283c1819e692f9685fe954076c5167c03bde7ccdaab005e5536122e18f7237a;
     0x0c5bc1cec8f141850e333e28ea01c05ac642eb30b49e692c56b122bb6949c5cd]%Z.
Proof. vm_compute. reflexivity. Qed.

(** ** Node hashes *)

Definition hash1 (iv c : hash) : hash := compress iv zero_hash c.
Definition hash2 (iv a b : hash) : hash := compress iv a b.

(** Type roots: unit, TWO = 1 + 1, and TWO^(2^n) (rust-simplicity's [Tmr::TWO_TWO_N]). *)
Definition tmr_two : hash := hash2 tsum_iv tunit_iv tunit_iv.
Fixpoint tmr_word (n : nat) : hash :=
  match n with O => tmr_two | S n' => let t := tmr_word n' in hash2 tprod_iv t t end.
Example tmr_rust : Z_of_hash (tmr_word 0)
  = 0x885a22de3edb3f40db0609c24023303fec6787be4d4921e45ee9d983acb5d89d%Z.
Proof. vm_compute. reflexivity. Qed.

(** The CMRs of the bits, injl unit and injr unit. *)
Definition bit_cmr (b : bool) : hash := hash1 (if b then injr_iv else injl_iv) unit_iv.

(** One level of the scribe's pairs: adjacent CMRs, the left one first. *)
Fixpoint pair_up (l : list hash) : list hash :=
  match l with
  | a :: b :: r => hash2 pair_iv a b :: pair_up r
  | _ => l
  end.
Fixpoint pair_levels (n : nat) (l : list hash) : list hash :=
  match n with O => l | S n' => pair_levels n' (pair_up l) end.

(** The CMRs of the 256 bytes' scribes, in a tree read by the byte's bits, the most significant first. *)
Inductive btree := BLeaf (h : hash) | BNode (l r : btree).
Fixpoint btree_build (d : nat) (acc : list bool) : btree :=
  match d with
  | O => BLeaf (hd zero_hash (pair_levels 3 (map bit_cmr (rev acc))))
  | S d' => BNode (btree_build d' (false :: acc)) (btree_build d' (true :: acc))
  end.
Definition byte_tree : btree := Eval vm_compute in btree_build 8 [].
Fixpoint btree_get (t : btree) (bs : list bool) : hash :=
  match t, bs with
  | BLeaf h, _ => h
  | BNode l r, b :: bs' => btree_get (if b then r else l) bs'
  | BNode l _, [] => btree_get l []
  end.

(** The bits of x, the least significant first, n of them. *)
Fixpoint pos_bits (p : positive) : list bool :=
  match p with xH => [true] | xO q => false :: pos_bits q | xI q => true :: pos_bits q end.
Definition z_bits (x : Z) : list bool := match x with Zpos p => pos_bits p | _ => [] end.
Fixpoint take_pad (n : nat) (l : list bool) : list bool :=
  match n, l with
  | O, _ => []
  | S n', [] => false :: take_pad n' []
  | S n', b :: l' => b :: take_pad n' l'
  end.
(** The bytes of a list of bits (the least significant first), each most significant bit first. *)
Fixpoint bytes_msb (l : list bool) (acc : list (list bool)) : list (list bool) :=
  match l with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l' => bytes_msb l' ([b7; b6; b5; b4; b3; b2; b1; b0] :: acc)
  | _ => acc
  end.

(** The scribe's CMR of the word x of 2^k bits (x mod 2^(2^k)). *)
Definition scribe_cmr (k : nat) (x : Z) : hash :=
  let bs := take_pad (Nat.pow 2 k) (z_bits (Z.land x (Z.ones (Z.of_nat (Nat.pow 2 k))))) in
  if Nat.ltb k 3 then hd zero_hash (pair_levels k (rev (map bit_cmr bs)))
  else hd zero_hash (pair_levels (k - 3) (map (btree_get byte_tree) (bytes_msb bs []))).

(** A word constant's CMR (rust-simplicity's [Cmr::const_word]): the identity root of its scribe, then the
    jets' tag with its weight 2^k. *)
Definition word_cmr (k : nat) (x : Z) : hash :=
  let ihr1 := hash1 identity_iv (scribe_cmr k x) in
  let ihr2 := hash2 ihr1 tunit_iv (tmr_word k) in
  hash2 jet_iv (hash_of_Z (Z.of_nat (Nat.pow 2 k))) ihr2.

(** The jets' CMRs, copied from rust-simplicity's [jet/init/elements.rs]; [None] for a jet Elements does not
    have ([sha_256_ctx_8_add_(2^n)] exists for n <= 9). *)
Definition jet_cmr_Z (j : jet) : option Z :=
  match j with
  | FeAdd => Some 0xb0593e187ee7333c47a05467df66d5820a6f5bef914a4b76e5d163314b5ef20e
  | FeMultiply => Some 0x5669929b5f31fa3d02c5839dd06354cd171635f3a0727f322abfc994ba6290de
  | FeNegate => Some 0x3b0d7b5c2e6c3aeb5e00085b9d30585aff054e325a998361113bfd2328c008f6
  | FeSquare => Some 0x5a6e7b2eac73f4e44dfa28fb86bb117b65606f2874d565c9799c63e0fe692b1a
  | ScalarAdd => Some 0x34baa40b2e0aa8cb7e97c73e3ed3b365a15b7c3f7661fb19715ec605c1149d11
  | ScalarMultiply => Some 0xb2bcc390d637b9e03fbfc42fff71d22e7200f69329cef7169e68a8c71a7f0a4b
  | ScalarSquare => Some 0x49f734a2659ca0ab7c9e67fcfc3c0d72af0f917c9edcb9929d177a0f0de89d59
  | Eq64 => Some 0xd6a666b4e0f9f575508dbf3b31ceea68393c7db2e98bc592fdd26fae837a0b87
  | Eq256 => Some 0x778d1506c735d2776b950facefc159b678dec03828cf0273eeea64a9da98c12c
  | Lt64 => Some 0x47d67e52b27ba78edd075aa270ded007a7a9a68499344f2862f5069049a0cefe
  | And1 => Some 0xb773cefa418957fea7dfb49c6c43b3dbfa35fa3d80de8cfd4d70c08d945f5fba
  | Or1 => Some 0x9bf59174410a809d3da2b58c7e0d05c55cec38bdaa5fcac382a311770ee0eb38
  | Complement1 => Some 0xed74eeb83a00c713cc14f33efe553383cd0411cc3020fd89279316675d910e66
  | Verify => Some 0x343e6dc16b3f52e83e3b4ccc99b8c6f96a074fe399327af364bc285e299745a2
  | Sha256Ctx8Init => Some 0xa53c7679e3ae0347d4d79126a7c7e49ac0dec90cdf935799cddb58da8f4496e4
  | Sha256Ctx8Add 0 => Some 0x37066c67ad95249d4ba6e18144ca0a415d9c832aa6b60628e97c967eb1793383
  | Sha256Ctx8Add 1 => Some 0x8bae3e7e1ed4dcba6e645aa14341bbae0dbb3ae21bb63dc030ca0e447a857ec2
  | Sha256Ctx8Add 2 => Some 0xd7d745614b37a7e07dce22f64e7b1edfe23beda851f1e76f1a6b028fcc5e9fc0
  | Sha256Ctx8Add 3 => Some 0x9c988330799a680bfe73d7caa3689fe4e483da4ee6d818587927c7f43392def7
  | Sha256Ctx8Add 4 => Some 0x8299252040cb39e326a248d5c788f9516d15a2ff4145bb64ad6577ae1a3ef727
  | Sha256Ctx8Add 5 => Some 0x39239a43a84bac6f2969bfa95bfe6a04fcba8092895939f12a1ce0e26321ec10
  | Sha256Ctx8Add 6 => Some 0xfdc434ce83dbdce0782aa36d418def7f99af8293afb29e839fe4948f6234f77f
  | Sha256Ctx8Add 7 => Some 0x2dcf484c257f67940ca375ba98e83ce0e2a71e16da5051d1bb19fb5f346f154f
  | Sha256Ctx8Add 8 => Some 0x44b717e1970999b66b693d8c9d1d3b0605c2b7a6213e6ba56c69af8d7fae1686
  | Sha256Ctx8Add 9 => Some 0xbe368032d86ebcf213ca45ba6ecab54cb1f2661d403da05906300bc51137aab5
  | Sha256Ctx8Add _ => None
  | Sha256Ctx8Finalize => Some 0xcbba1f1d8a97ab4d1fa9686e7aeef066fb5bf290716eae10e70b619996c59594
  | Sha256Block => Some 0x0c97a008ade87bb1e0ac06b7d0313023362858ef90ec14ec9cb95f0da964e008
  | ScalarNegate => Some 0x0705acdfb86640000e3d3bad509a14a78c171f61edc08423b042b94748439cf8
  | ScalarIsZero => Some 0xf75eda06ce6af09fae37db4e6225e6a8ac86a23637627d626409190ff3b39d90
  | FeIsZero => Some 0x28ff41699a881aafb7a976c0c576353f7fe54463b6aa754cf2c6329af2650e3b
  | IsZero64 => Some 0x18e8e1776ba080ccd3e1d60cb753414536bf70df185f72c9e070796f4c63cc71
  | And8 => Some 0xac828b724c5f5340b51e76e7b6e8b23aeab7533fd8c091ae2a515530ae7ab200
  | Sha256Iv => Some 0x7389f0025305dce828d4a1fe83743046a367c923f18abf365e391e5b04af1a47
  end%Z.

Definition jet_cmr (j : jet) : hash :=
  match jet_cmr_Z j with Some x => hash_of_Z x | None => zero_hash end.

(** [sig_all_hash] (ONE -> TWO^256): it reads the transaction, so [Jets.v] has no constructor for it. *)
Definition sig_all_hash_cmr : hash :=
  hash_of_Z 0x6ac53d3f93b8caf3ea8534ae612abd32325d2b0fec17de36af0f71aa978f7cde%Z.

(** ** Programs as a spend carries them *)

Inductive rterm : Type :=
| RIden
| RUnit
| RInjL (t : rterm)
| RInjR (t : rterm)
| RTake (t : rterm)
| RDrop (t : rterm)
| RComp (s t : rterm)
| RCase (s t : rterm)
| RPair (s t : rterm)
| RAssertL (s : rterm) (h : hash)  (* case s t with t pruned: h is t's CMR *)
| RAssertR (h : hash) (t : rterm)  (* case s t with s pruned: h is s's CMR *)
| RFail (e1 e2 : hash)             (* fail, with its 512 bits of entropy *)
| RDisconnect (s t : rterm)        (* t is not committed to *)
| RWitness (v : value)
| RJet (j : jet)
| RSig                             (* the jet sig_all_hash *)
| RXJet (i : N)                    (* a jet Jets.v does not model *)
| RWord (k : nat) (x : Z).         (* the word x of 2^k bits *)

(** What a node's CMR hashes: its kind and its children's CMRs.  assertl, assertr and case have the same
    header, which is why pruning keeps the CMR. *)
Inductive header : Type :=
| HIden | HUnit | HInjL (c : hash) | HInjR (c : hash) | HTake (c : hash) | HDrop (c : hash)
| HComp (a b : hash) | HCase (a b : hash) | HPair (a b : hash) | HFail (e1 e2 : hash)
| HDisconnect (a : hash) | HWitness | HJet (j : jet) | HSig | HXJet (i : N) | HWord (k : nat) (x : Z).

Section Cmr.
(** The CMRs of the jets Jets.v does not model: any table. *)
Variable ocmr : N -> hash.

Definition nh (h : header) : hash :=
  match h with
  | HIden => iden_iv
  | HUnit => unit_iv
  | HInjL c => hash1 injl_iv c
  | HInjR c => hash1 injr_iv c
  | HTake c => hash1 take_iv c
  | HDrop c => hash1 drop_iv c
  | HComp a b => hash2 comp_iv a b
  | HCase a b => hash2 case_iv a b
  | HPair a b => hash2 pair_iv a b
  | HFail e1 e2 => hash2 fail_iv e1 e2
  | HDisconnect a => hash1 disconnect_iv a
  | HWitness => witness_iv
  | HJet j => jet_cmr j
  | HSig => sig_all_hash_cmr
  | HXJet i => ocmr i
  | HWord k x => word_cmr k x
  end.

Fixpoint cmr (t : rterm) : hash :=
  match t with
  | RIden => iden_iv
  | RUnit => unit_iv
  | RInjL s => hash1 injl_iv (cmr s)
  | RInjR s => hash1 injr_iv (cmr s)
  | RTake s => hash1 take_iv (cmr s)
  | RDrop s => hash1 drop_iv (cmr s)
  | RComp s u => hash2 comp_iv (cmr s) (cmr u)
  | RCase s u => hash2 case_iv (cmr s) (cmr u)
  | RPair s u => hash2 pair_iv (cmr s) (cmr u)
  | RAssertL s h => hash2 case_iv (cmr s) h
  | RAssertR h u => hash2 case_iv h (cmr u)
  | RFail e1 e2 => hash2 fail_iv e1 e2
  | RDisconnect s _ => hash1 disconnect_iv (cmr s)
  | RWitness _ => witness_iv
  | RJet j => jet_cmr j
  | RSig => sig_all_hash_cmr
  | RXJet i => ocmr i
  | RWord k x => word_cmr k x
  end.

Definition header_of (t : rterm) : header :=
  match t with
  | RIden => HIden
  | RUnit => HUnit
  | RInjL s => HInjL (cmr s)
  | RInjR s => HInjR (cmr s)
  | RTake s => HTake (cmr s)
  | RDrop s => HDrop (cmr s)
  | RComp s u => HComp (cmr s) (cmr u)
  | RCase s u => HCase (cmr s) (cmr u)
  | RPair s u => HPair (cmr s) (cmr u)
  | RAssertL s h => HCase (cmr s) h
  | RAssertR h u => HCase h (cmr u)
  | RFail e1 e2 => HFail e1 e2
  | RDisconnect s _ => HDisconnect (cmr s)
  | RWitness _ => HWitness
  | RJet j => HJet j
  | RSig => HSig
  | RXJet i => HXJet i
  | RWord k x => HWord k x
  end.

Lemma cmr_header t : cmr t = nh (header_of t).
Proof. destruct t; reflexivity. Qed.
End Cmr.

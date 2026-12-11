module

public import Silmaril.Formats.Mtc.Defs
import Silmaril.Proofs.Formats.Mtc.Tree
import Silmaril.Proofs.Formats.Mtc.Inclusion
import Silmaril.Proofs.Formats.Mtc.Consistency
import Silmaril.Proofs.Formats.Mtc.Encoding

/-!
# Merkle Tree Certificates: theorems

Every theorem holds for any `H : HashFn`. Soundness theorems conclude that the claim holds or
that `H` has a collision (`HashCollision H`): accepting a false claim exhibits two different
inputs with the same hash.

* Domain separation: the empty, leaf and node inputs are pairwise distinct and injective; the
  §5.4.1 cosignature input is injective in the cosigner ID, log ID, range and hash, and distinct
  from every tree-hash input.
* Geometry: `Subtree.isFull_iff`; `subtree_split` gives a full left child and a valid right one.
* `MTH` is collision resistant relative to `H` (`mth_eq_or_collision`).
* Inclusion proofs (§4.2): `verifyInclusion_complete`, `verifyInclusion_sound`; out-of-range
  indices and proofs of any other length are rejected.
* Containment (`verifySubtree`): `verifySubtree_complete` for full subtrees and subtrees ending
  with the containing one, `verifySubtree_sound`, and composition:
  `verifyInclusion_compose` (a leaf proof into a subtree, extended by a containment proof, is a
  leaf proof into the larger subtree) and `verifySubtree_trans`.
* Subtree consistency (§4.3) and tree-head consistency (RFC 9162 §2.1.4):
  `verifySubtreeConsistency_complete`, `verifySubtreeConsistency_sound`,
  `verifyConsistency_complete`, `verifyConsistency_sound` and `verifyConsistency_prefix`.
* Bytes: digests round-trip through STORELD's little-endian `BitVec 256`; `decodeHashes` inverts
  `encodeHashes` and rejects a trailing partial hash.
-/

public section

set_option autoImplicit false

namespace Silmaril.Formats.Mtc

/-! ## Domain separation -/

theorem emptyInput_ne_leafInput (entry : Bytes) : emptyInput ≠ leafInput entry :=
  Proofs.Formats.Mtc.emptyInput_ne_leafInput entry

theorem emptyInput_ne_nodeInput (left right : Digest) : emptyInput ≠ nodeInput left right :=
  Proofs.Formats.Mtc.emptyInput_ne_nodeInput left right

theorem leafInput_ne_nodeInput (entry : Bytes) (left right : Digest) :
    leafInput entry ≠ nodeInput left right :=
  Proofs.Formats.Mtc.leafInput_ne_nodeInput entry left right

theorem leafInput_inj {a b : Bytes} : leafInput a = leafInput b ↔ a = b :=
  Proofs.Formats.Mtc.leafInput_inj

theorem nodeInput_inj {left right left' right' : Digest} :
    nodeInput left right = nodeInput left' right' ↔ left = left' ∧ right = right' :=
  Proofs.Formats.Mtc.nodeInput_inj

theorem signatureInput_inj {cosigner cosigner' : Bytes} {subtree subtree' : SignedSubtree}
    (ok : TrustAnchorIdOk cosigner) (ok' : TrustAnchorIdOk cosigner')
    (fits : subtree.Encodable) (fits' : subtree'.Encodable)
    (same : signatureInput cosigner subtree = signatureInput cosigner' subtree') :
    cosigner = cosigner' ∧ subtree = subtree' :=
  Proofs.Formats.Mtc.signatureInput_inj ok ok' fits fits' same

theorem signatureInput_ne_emptyInput (cosigner : Bytes) (subtree : SignedSubtree) :
    signatureInput cosigner subtree ≠ emptyInput :=
  Proofs.Formats.Mtc.signatureInput_ne_emptyInput cosigner subtree

theorem signatureInput_ne_leafInput (cosigner : Bytes) (subtree : SignedSubtree) (entry : Bytes) :
    signatureInput cosigner subtree ≠ leafInput entry :=
  Proofs.Formats.Mtc.signatureInput_ne_leafInput cosigner subtree entry

theorem signatureInput_ne_nodeInput (cosigner : Bytes) (subtree : SignedSubtree)
    (left right : Digest) : signatureInput cosigner subtree ≠ nodeInput left right :=
  Proofs.Formats.Mtc.signatureInput_ne_nodeInput cosigner subtree left right

/-! ## Subtree geometry -/

theorem Subtree.isFull_iff (sub : Subtree) :
    sub.IsFull ↔ ∃ level, sub.size = 2 ^ level ∧ 2 ^ level ∣ sub.start :=
  Proofs.Formats.Mtc.isFull_iff sub

/-- Every tree head `[0, n)` with `n > 0` is a subtree. -/
theorem Subtree.valid_zero {stop : Nat} (pos : 0 < stop) : (⟨0, stop⟩ : Subtree).Valid :=
  Proofs.Formats.Mtc.valid_zero pos

theorem splitPoint_spec {n : Nat} (two : 2 ≤ n) : splitPoint n < n ∧ n ≤ 2 * splitPoint n :=
  Proofs.Formats.Mtc.splitPoint_spec two

/-- The children of a subtree are adjacent, cover it, and are both nonempty and smaller. -/
theorem Subtree.split_spec {sub : Subtree} (two : 2 ≤ sub.size) :
    sub.split.1.start = sub.start ∧ sub.split.1.stop = sub.split.2.start ∧
      sub.split.2.stop = sub.stop ∧ 0 < sub.split.1.size ∧ sub.split.1.size < sub.size ∧
      0 < sub.split.2.size ∧ sub.split.2.size < sub.size :=
  Proofs.Formats.Mtc.split_spec two

theorem Subtree.split_left_isFull {sub : Subtree} (valid : sub.Valid) (two : 2 ≤ sub.size) :
    sub.split.1.IsFull :=
  Proofs.Formats.Mtc.split_left_isFull valid two

theorem Subtree.split_right_valid {sub : Subtree} (valid : sub.Valid) (two : 2 ≤ sub.size) :
    sub.split.2.Valid :=
  Proofs.Formats.Mtc.split_right_valid valid two

/-! ## Merkle Tree Hash -/

theorem mth_nil (H : HashFn) : mth H [] = hashEmpty H := rfl

theorem mth_singleton (H : HashFn) (entry : Bytes) : mth H [entry] = hashLeaf H entry := rfl

theorem mth_split (H : HashFn) {entries : List Bytes} (two : 2 ≤ entries.length) :
    mth H entries = hashNode H (mth H (entries.take (splitPoint entries.length)))
      (mth H (entries.drop (splitPoint entries.length))) :=
  Proofs.Formats.Mtc.mth_split H two

theorem subtreeHash_split (H : HashFn) {entries : List Bytes} {sub : Subtree}
    (two : 2 ≤ sub.size) (fits : sub.stop ≤ entries.length) :
    subtreeHash H entries sub =
      hashNode H (subtreeHash H entries sub.split.1) (subtreeHash H entries sub.split.2) :=
  Proofs.Formats.Mtc.subtreeHash_split H two fits

/-- Two entry lists with the same Merkle Tree Hash are equal, unless `H` has a collision. -/
theorem mth_eq_or_collision {H : HashFn} {xs ys : List Bytes} (same : mth H xs = mth H ys) :
    xs = ys ∨ HashCollision H :=
  Proofs.Formats.Mtc.mth_eq_or_collision H (xs.length + ys.length) xs ys (by omega) (by omega) same

/-! ## Inclusion proofs (§4.2) -/

theorem verifyInclusion_complete (H : HashFn) {entries : List Bytes} {sub : Subtree}
    {index : Nat} {entry : Bytes} (valid : sub.Valid) (contains : sub.Contains index)
    (fits : sub.stop ≤ entries.length) (found : entries[index]? = some entry) :
    verifyInclusion H sub index entry (inclusionProof H entries sub index) =
      some (subtreeHash H entries sub) :=
  Proofs.Formats.Mtc.verifyInclusion_complete H valid contains fits found

/-- A proof that evaluates to the subtree hash of `entries` proves the entry at `index`, unless
`H` has a collision. -/
theorem verifyInclusion_sound {H : HashFn} {entries : List Bytes} {sub : Subtree} {index : Nat}
    {entry : Bytes} {proof : List Digest}
    (accepted : verifyInclusion H sub index entry proof = some (subtreeHash H entries sub))
    (fits : sub.stop ≤ entries.length) : entries[index]? = some entry ∨ HashCollision H :=
  Proofs.Formats.Mtc.verifyInclusion_sound accepted fits

theorem verifyInclusion_eq_none_of_not_valid {H : HashFn} {sub : Subtree} {index : Nat}
    {entry : Bytes} {proof : List Digest} (invalid : ¬ sub.Valid) :
    verifyInclusion H sub index entry proof = none := by
  simp [verifyInclusion, invalid]

theorem verifyInclusion_eq_none_of_not_contains {H : HashFn} {sub : Subtree} {index : Nat}
    {entry : Bytes} {proof : List Digest} (outside : ¬ sub.Contains index) :
    verifyInclusion H sub index entry proof = none := by
  simp [verifyInclusion, outside]

/-- All accepted proofs for one position have the same length. -/
theorem verifyInclusion_length {H : HashFn} {sub : Subtree} {index : Nat} {entry entry' : Bytes}
    {proof proof' : List Digest} {root root' : Digest}
    (accepted : verifyInclusion H sub index entry proof = some root)
    (accepted' : verifyInclusion H sub index entry' proof' = some root') :
    proof.length = proof'.length :=
  Proofs.Formats.Mtc.verifyInclusion_length accepted accepted'

theorem verifyInclusion_eq_none_of_length_ne {H : HashFn} {sub : Subtree} {index : Nat}
    {entry entry' : Bytes} {proof proof' : List Digest} {root : Digest}
    (accepted : verifyInclusion H sub index entry proof = some root)
    (length : proof'.length ≠ proof.length) : verifyInclusion H sub index entry' proof' = none :=
  Proofs.Formats.Mtc.verifyInclusion_eq_none_of_length_ne accepted length

theorem verifyInclusion_append_eq_none {H : HashFn} {sub : Subtree} {index : Nat} {entry : Bytes}
    {proof extra : List Digest} {root : Digest}
    (accepted : verifyInclusion H sub index entry proof = some root) (nonempty : extra ≠ []) :
    verifyInclusion H sub index entry (proof ++ extra) = none :=
  Proofs.Formats.Mtc.verifyInclusion_append_eq_none accepted nonempty

/-! ## Subtree containment and coalescing -/

/-- An honest containment proof verifies for a full subtree, or one ending with `outer`. -/
theorem verifySubtree_complete (H : HashFn) {entries : List Bytes} {inner outer : Subtree}
    (validIn : inner.Valid) (validOut : outer.Valid) (within : inner.Within outer)
    (shape : inner.IsFull ∨ inner.stop = outer.stop) (fits : outer.stop ≤ entries.length) :
    verifySubtree H inner outer (subtreeHash H entries inner) (subtreeProof H entries inner outer) =
      some (subtreeHash H entries outer) :=
  Proofs.Formats.Mtc.verifySubtree_complete H validIn validOut within shape fits

theorem verifySubtree_sound {H : HashFn} {entries : List Bytes} {inner outer : Subtree}
    {innerRoot : Digest} {proof : List Digest}
    (accepted : verifySubtree H inner outer innerRoot proof = some (subtreeHash H entries outer))
    (fits : outer.stop ≤ entries.length) :
    innerRoot = subtreeHash H entries inner ∨ HashCollision H :=
  Proofs.Formats.Mtc.verifySubtree_sound accepted fits

/-- Coalescing preserves leaf proofs: a leaf proof into `inner`, extended by a containment proof
of `inner` in `outer`, verifies against `outer` with the same root. -/
theorem verifyInclusion_compose {H : HashFn} {inner outer : Subtree} {index : Nat}
    {entry : Bytes} {leafProof coalesceProof : List Digest} {innerRoot outerRoot : Digest}
    (leaf : verifyInclusion H inner index entry leafProof = some innerRoot)
    (coalesce : verifySubtree H inner outer innerRoot coalesceProof = some outerRoot) :
    verifyInclusion H outer index entry (composeInclusion leafProof coalesceProof) =
      some outerRoot :=
  Proofs.Formats.Mtc.verifyInclusion_compose leaf coalesce

theorem verifySubtree_trans {H : HashFn} {inner middle outer : Subtree}
    {proof proof' : List Digest} {innerRoot middleRoot outerRoot : Digest}
    (below : verifySubtree H inner middle innerRoot proof = some middleRoot)
    (above : verifySubtree H middle outer middleRoot proof' = some outerRoot) :
    verifySubtree H inner outer innerRoot (proof ++ proof') = some outerRoot :=
  Proofs.Formats.Mtc.verifySubtree_trans below above

/-! ## Consistency proofs (§4.3) -/

theorem verifySubtreeConsistency_complete (H : HashFn) {entries : List Bytes} {sub : Subtree}
    {n : Nat} (valid : sub.Valid) (le : sub.stop ≤ n) (fits : n ≤ entries.length) :
    verifySubtreeConsistency H sub n (subtreeHash H entries sub) (mth H (entries.take n))
      (subtreeConsistencyProof H entries sub n) = true :=
  Proofs.Formats.Mtc.verifySubtreeConsistency_complete H valid le fits

theorem verifySubtreeConsistency_sound {H : HashFn} {entries : List Bytes} {sub : Subtree}
    {n : Nat} {nodeHash : Digest} {proof : List Digest}
    (accepted : verifySubtreeConsistency H sub n nodeHash (mth H (entries.take n)) proof = true)
    (fits : n ≤ entries.length) : nodeHash = subtreeHash H entries sub ∨ HashCollision H :=
  Proofs.Formats.Mtc.verifySubtreeConsistency_sound accepted fits

theorem verifyConsistency_complete (H : HashFn) {entries : List Bytes} {n1 n2 : Nat}
    (le : n1 ≤ n2) (fits : n2 ≤ entries.length) :
    verifyConsistency H n1 n2 (mth H (entries.take n1)) (mth H (entries.take n2))
      (consistencyProof H entries n1 n2) = true :=
  Proofs.Formats.Mtc.verifyConsistency_complete H le fits

theorem verifyConsistency_sound {H : HashFn} {entries : List Bytes} {n1 n2 : Nat}
    {oldRoot : Digest} {proof : List Digest}
    (accepted : verifyConsistency H n1 n2 oldRoot (mth H (entries.take n2)) proof = true)
    (fits : n2 ≤ entries.length) : oldRoot = mth H (entries.take n1) ∨ HashCollision H :=
  Proofs.Formats.Mtc.verifyConsistency_sound accepted fits

/-- Append-only: a consistency proof between the tree heads of two logs shows the older log is a
prefix of the newer, unless `H` has a collision. -/
theorem verifyConsistency_prefix {H : HashFn} {old new : List Bytes} {proof : List Digest}
    (accepted : verifyConsistency H old.length new.length (mth H old) (mth H new) proof = true) :
    old <+: new ∨ HashCollision H :=
  Proofs.Formats.Mtc.verifyConsistency_prefix accepted

/-! ## Bytes -/

theorem sha256Hash_toList (msg : Bytes) :
    (sha256Hash msg).toList = Silmaril.Crypto.SHA256.digest msg := rfl

theorem Digest.ofBitVecLE_toBitVecLE (digest : Digest) :
    Digest.ofBitVecLE digest.toBitVecLE = digest :=
  Proofs.Formats.Mtc.ofBitVecLE_toBitVecLE digest

theorem Digest.toBitVecLE_ofBitVecLE (value : BitVec 256) :
    (Digest.ofBitVecLE value).toBitVecLE = value :=
  Proofs.Formats.Mtc.toBitVecLE_ofBitVecLE value

theorem decodeHashes_encodeHashes (hashes : List Digest) :
    decodeHashes (encodeHashes hashes) = some hashes :=
  Proofs.Formats.Mtc.decodeHashes_encodeHashes hashes

theorem encodeHashes_of_decodeHashes {bytes : Bytes} {hashes : List Digest}
    (decoded : decodeHashes bytes = some hashes) : encodeHashes hashes = bytes :=
  Proofs.Formats.Mtc.encodeHashes_of_decodeHashes decoded

end Silmaril.Formats.Mtc

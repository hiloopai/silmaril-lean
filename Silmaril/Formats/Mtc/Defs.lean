module

public import Silmaril.Crypto.SHA256

/-!
# Merkle Tree Certificates: subtrees, inclusion and consistency proofs

The shared Merkle-tree core of `draft-davidben-tls-merkle-tree-certs-06`
(<https://www.ietf.org/archive/id/draft-davidben-tls-merkle-tree-certs-06.html>), §4 and §5.4.1.
The draft builds on the Merkle Tree of RFC 9162 §2.1, so the tree hashes are RFC 9162's:

* `MTH({}) = HASH()`, `MTH({d}) = HASH(0x00 || d)` and, for `n > 1` with `k` the largest power
  of two smaller than `n`, `MTH(D_n) = HASH(0x01 || MTH(D[0:k]) || MTH(D[k:n]))`
  (`emptyInput`, `leafInput`, `nodeInput`, `mth`).
* A subtree `[start, end)` (§4.1) has `start < end` and `start` a multiple of the smallest power
  of two `≥ end - start` (`Subtree.Valid`); its hash is `MTH(D[start:end])` (`subtreeHash`).
* A subtree inclusion proof (§4.2) is the RFC 9162 `PATH(index - start, D[start:end])`
  (`inclusionProof`, verified by `verifyInclusion`).
* A subtree consistency proof (§4.3) is `SUBTREE_PROOF(start, end, D_n)` (`subtreeConsistencyProof`,
  verified by `verifySubtreeConsistency`); with `start = 0` it is the RFC 9162 consistency proof
  between tree heads (`consistencyProof`, `verifyConsistency`).

Draft-06 tree hashes carry no log ID, index or range: those are bound by the cosignature input
`MTCSubtreeSignatureInput` of §5.4.1 (`signatureInput`), whose label starts with `m`, so it is
distinct from every tree-hash input.

The hash is a parameter, `HashFn` (`Bytes → Digest`, with 32-byte digests); `sha256Hash` is the
SHA-256 instance the draft recommends (§5.1). Every proof list is in the draft's order, deepest
sibling first. The verifiers walk the tree from the root down, so they read proofs reversed;
`climb` and `reconstruct` are recursive readings of the bit-level loops of RFC 9162 §2.1.3.2 and
draft §4.3.2. Their agreement with those loops is tested, not proved:
`scripts/mtc/reference.py selftest` compares accept/reject decisions on honest, truncated,
extended, mutated and misplaced proofs for every subtree of trees up to 33 entries. Recursions
over a window of entries take the window length as fuel, so the kernel can evaluate them.
-/

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Formats.Mtc

abbrev Bytes := List UInt8

/-- A hash value, `opaque HashValue[HASH_SIZE]` with SHA-256's `HASH_SIZE = 32` (§5.1). -/
abbrev Digest := Vector UInt8 32

/-- The log's hash function `HASH` (§5.1). -/
abbrev HashFn := Bytes → Digest

/-- Two different inputs with the same hash. Soundness theorems conclude "the claim holds, or
here is a collision"; they assume nothing about `H`. -/
def HashCollision (H : HashFn) : Prop := ∃ a b : Bytes, a ≠ b ∧ H a = H b

/-! ## Domain-separated hash inputs (RFC 9162 §2.1.1) -/

/-- The input hashed for the empty tree: the empty string. -/
def emptyInput : Bytes := []

/-- The input hashed for an entry: `0x00 || d`. -/
def leafInput (entry : Bytes) : Bytes := 0x00 :: entry

/-- The input hashed for an interior node: `0x01 || left || right`. -/
def nodeInput (left right : Digest) : Bytes := 0x01 :: (left.toList ++ right.toList)

def hashEmpty (H : HashFn) : Digest := H emptyInput
def hashLeaf (H : HashFn) (entry : Bytes) : Digest := H (leafInput entry)
def hashNode (H : HashFn) (left right : Digest) : Digest := H (nodeInput left right)

/-! ## Subtree geometry (§4.1) -/

/-- The largest power of two smaller than `n`, for `n ≥ 2`: `k < n ≤ 2k`.
Same as `Silmaril.Formats.Bao.Span.split`'s midpoint. -/
def splitPoint (n : Nat) : Nat := 2 ^ (n - 1).log2

/-- The smallest power of two that is at least `n`. -/
def ceilPow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)

/-- The half-open interval `[start, stop)` of entry indices (the draft's `[start, end)`). -/
structure Subtree where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

namespace Subtree

def size (sub : Subtree) : Nat := sub.stop - sub.start

/-- §4.1: `start < end`, and `start` is a multiple of the smallest power of two that is at
least `end - start`. (`end ≤ n` is a property of the tree, checked separately.) -/
def Valid (sub : Subtree) : Prop := sub.start < sub.stop ∧ sub.start % ceilPow2 sub.size = 0

instance (sub : Subtree) : Decidable sub.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- A full subtree: valid, with a power-of-two size (`isFull_iff`). Full subtrees are nodes of
every tree that contains them. -/
def IsFull (sub : Subtree) : Prop := sub.Valid ∧ ceilPow2 sub.size = sub.size

instance (sub : Subtree) : Decidable sub.IsFull := inferInstanceAs (Decidable (_ ∧ _))

/-- `start ≤ index < stop`. -/
def Contains (sub : Subtree) (index : Nat) : Prop := sub.start ≤ index ∧ index < sub.stop

instance (sub : Subtree) (index : Nat) : Decidable (sub.Contains index) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `inner ⊆ outer` as intervals. -/
def Within (inner outer : Subtree) : Prop := outer.start ≤ inner.start ∧ inner.stop ≤ outer.stop

instance (inner outer : Subtree) : Decidable (inner.Within outer) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The two children of a subtree of size at least two, split at the largest power of two `k`
below its size (`MTH`'s split): the left child is full. -/
def split (sub : Subtree) : Subtree × Subtree :=
  let k := splitPoint sub.size
  (⟨sub.start, sub.start + k⟩, ⟨sub.start + k, sub.stop⟩)

end Subtree

/-! ## Merkle Tree Hash -/

def mthFuel (H : HashFn) : Nat → List Bytes → Digest
  | _, [] => hashEmpty H
  | _, [entry] => hashLeaf H entry
  | 0, _ => hashEmpty H
  | fuel + 1, entries =>
    let k := splitPoint entries.length
    hashNode H (mthFuel H fuel (entries.take k)) (mthFuel H fuel (entries.drop k))

/-- RFC 9162 §2.1.1 `MTH(D_n)` (`mth_nil`, `mth_singleton`, `mth_split`). -/
def mth (H : HashFn) (entries : List Bytes) : Digest := mthFuel H entries.length entries

/-- `D[start:end]`. -/
def window (entries : List Bytes) (sub : Subtree) : List Bytes :=
  (entries.drop sub.start).take sub.size

/-- §4.1: the hash of a subtree is `MTH(D[start:end])`. -/
def subtreeHash (H : HashFn) (entries : List Bytes) (sub : Subtree) : Digest :=
  mth H (window entries sub)

/-! ## Inclusion and containment proofs (RFC 9162 §2.1.3, draft §4.2)

`nodePath` lists, root first, the siblings on the path from the root of `entries` down to the
node covering `[lo, hi)`. Read bottom-up it is `PATH` when `hi = lo + 1`, and the subtree
consistency proof of §4.3.1 when `[lo, hi)` is a node of the tree. -/

def nodePathFuel (H : HashFn) : Nat → List Bytes → Nat → Nat → List Digest
  | 0, _, _, _ => []
  | fuel + 1, entries, lo, hi =>
    if entries.length ≤ 1 ∨ (lo = 0 ∧ hi = entries.length) then []
    else
      let k := splitPoint entries.length
      if hi ≤ k then mth H (entries.drop k) :: nodePathFuel H fuel (entries.take k) lo hi
      else mth H (entries.take k) :: nodePathFuel H fuel (entries.drop k) (lo - k) (hi - k)

def nodePath (H : HashFn) (entries : List Bytes) (lo hi : Nat) : List Digest :=
  nodePathFuel H entries.length entries lo hi

/-- Recompute the root of a tree of `n` entries from the hash `node` of its node `[lo, hi)` and
the siblings above it, root first. Fails unless the siblings lead exactly to `[lo, hi)`: a
missing or extra sibling, or an interval that is not a node, is rejected. -/
def climb (H : HashFn) (n lo hi : Nat) (node : Digest) : List Digest → Option Digest
  | [] => if lo = 0 ∧ hi = n then some node else none
  | sibling :: rest =>
    if n ≤ 1 then none
    else
      let k := splitPoint n
      if hi ≤ k then (climb H k lo hi node rest).map (hashNode H · sibling)
      else if k ≤ lo then (climb H (n - k) (lo - k) (hi - k) node rest).map (hashNode H sibling ·)
      else none

/-- §4.2: the subtree inclusion proof `PATH(index - start, D[start:end])`, deepest first. -/
def inclusionProof (H : HashFn) (entries : List Bytes) (sub : Subtree) (index : Nat) :
    List Digest :=
  (nodePath H (window entries sub) (index - sub.start) (index - sub.start + 1)).reverse

/-- §4.2 and §7.2 steps 2 and 6: check that `[start, end)` is a subtree containing `index`, then
evaluate the inclusion proof of `entry` to the subtree hash it implies. -/
def verifyInclusion (H : HashFn) (sub : Subtree) (index : Nat) (entry : Bytes)
    (proof : List Digest) : Option Digest :=
  if sub.Valid ∧ sub.Contains index then
    climb H sub.size (index - sub.start) (index - sub.start + 1) (hashLeaf H entry) proof.reverse
  else none

/-- The siblings above `inner` up to `outer`, deepest first: for a full `inner` this is the
subtree consistency proof of `inner` within the tree `D[outer.start:outer.stop]`. -/
def subtreeProof (H : HashFn) (entries : List Bytes) (inner outer : Subtree) : List Digest :=
  (nodePath H (window entries outer) (inner.start - outer.start)
    (inner.stop - outer.start)).reverse

/-- Check that `inner` is a subtree within the subtree `outer`, then climb from `inner`'s hash to
the hash of `outer` that the proof implies. Only nodes of `outer`'s tree are accepted: full
subtrees, and subtrees ending where `outer` ends. -/
def verifySubtree (H : HashFn) (inner outer : Subtree) (innerRoot : Digest)
    (proof : List Digest) : Option Digest :=
  if inner.Valid ∧ outer.Valid ∧ inner.Within outer then
    climb H outer.size (inner.start - outer.start) (inner.stop - outer.start) innerRoot
      proof.reverse
  else none

/-- A leaf proof into `inner` followed by the proof from `inner` to `outer` is a leaf proof into
`outer` (`verifyInclusion_compose`). -/
def composeInclusion (leafProof coalesceProof : List Digest) : List Digest :=
  leafProof ++ coalesceProof

/-! ## Subtree consistency proofs (§4.3) -/

/-- `SUBTREE_SUBPROOF(lo, hi, entries, known)` of §4.3.1, root first. -/
def subproofFuel (H : HashFn) : Nat → List Bytes → Nat → Nat → Bool → List Digest
  | 0, _, _, _, _ => []
  | fuel + 1, entries, lo, hi, known =>
    if lo = 0 ∧ hi = entries.length then (if known then [] else [mth H entries])
    else if entries.length ≤ 1 then []
    else
      let k := splitPoint entries.length
      if hi ≤ k then mth H (entries.drop k) :: subproofFuel H fuel (entries.take k) lo hi known
      else if k ≤ lo then
        mth H (entries.take k) :: subproofFuel H fuel (entries.drop k) (lo - k) (hi - k) known
      else mth H (entries.take k) :: subproofFuel H fuel (entries.drop k) 0 (hi - k) false

/-- §4.3.1 `SUBTREE_PROOF(start, end, D_n)`, deepest first. -/
def subtreeConsistencyProof (H : HashFn) (entries : List Bytes) (sub : Subtree) (n : Nat) :
    List Digest :=
  let tree := entries.take n
  (subproofFuel H tree.length tree sub.start sub.stop true).reverse

/-- The recursive reading of §4.3.2: from a proof read root first, recompute the pair
`(fr, sr)` of the subtree hash and the root hash of a tree of `n` entries. While `known`, the
subtree hash is `node`; after the walk crosses a split inside `[0, hi)` it is rebuilt from the
proof. -/
def reconstruct (H : HashFn) (n lo hi : Nat) (known : Bool) (node : Digest) :
    List Digest → Option (Digest × Digest)
  | [] => if known ∧ lo = 0 ∧ hi = n then some (node, node) else none
  | c :: rest =>
    if lo = 0 ∧ hi = n then (if !known ∧ rest = [] then some (c, c) else none)
    else if n ≤ 1 then none
    else
      let k := splitPoint n
      if hi ≤ k then
        (reconstruct H k lo hi known node rest).map fun r => (r.1, hashNode H r.2 c)
      else if k ≤ lo then
        (reconstruct H (n - k) (lo - k) (hi - k) known node rest).map fun r =>
          (r.1, hashNode H c r.2)
      else if lo = 0 then
        (reconstruct H (n - k) 0 (hi - k) false node rest).map fun r =>
          (hashNode H c r.1, hashNode H c r.2)
      else none

/-- §4.3.2: `[start, end)` is a subtree of the tree of `n` entries, and the proof takes
`nodeHash` to `rootHash`. -/
def verifySubtreeConsistency (H : HashFn) (sub : Subtree) (n : Nat) (nodeHash rootHash : Digest)
    (proof : List Digest) : Bool :=
  decide (sub.Valid ∧ sub.stop ≤ n ∧
    reconstruct H n sub.start sub.stop true nodeHash proof.reverse = some (nodeHash, rootHash))

/-- RFC 9162 §2.1.4 `PROOF(n1, D[n2])`, as `SUBTREE_PROOF(0, n1, D[n2])`; empty for `n1 = 0`. -/
def consistencyProof (H : HashFn) (entries : List Bytes) (n1 n2 : Nat) : List Digest :=
  if n1 = 0 then [] else subtreeConsistencyProof H entries ⟨0, n1⟩ n2

/-- The tree head of size `n1` with root `oldRoot` is a prefix of the one of size `n2` with root
`newRoot`. The empty tree is a prefix of every tree, with an empty proof. -/
def verifyConsistency (H : HashFn) (n1 n2 : Nat) (oldRoot newRoot : Digest)
    (proof : List Digest) : Bool :=
  if n1 = 0 then decide (proof = [] ∧ oldRoot = hashEmpty H)
  else verifySubtreeConsistency H ⟨0, n1⟩ n2 oldRoot newRoot proof

/-! ## Proof bytes

`HashValue inclusion_proof<0..2^16-1>` (§6.1) carries the hashes back to back. -/

/-- The first 32 bytes as a hash value, zero-padded if shorter. -/
def Digest.ofBytes (bytes : Bytes) : Digest :=
  ⟨((bytes ++ List.replicate 32 0).take 32).toArray, by simp⟩

def takeHashes : Nat → Bytes → List Digest
  | 0, _ => []
  | count + 1, bytes => Digest.ofBytes (bytes.take 32) :: takeHashes count (bytes.drop 32)

/-- Split a byte string into hash values; a trailing partial hash is rejected. -/
def decodeHashes (bytes : Bytes) : Option (List Digest) :=
  if bytes.length % 32 = 0 then some (takeHashes (bytes.length / 32) bytes) else none

def encodeHashes (hashes : List Digest) : Bytes := hashes.flatMap Vector.toList

/-! ## Integers as bytes -/

/-- Little-endian bytes as a number. -/
def leNat : Bytes → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * leNat rest

/-- The low `width` bytes of `value`, little-endian. -/
def putLE : Nat → Nat → Bytes
  | 0, _ => []
  | width + 1, value => UInt8.ofNat value :: putLE width (value / 256)

/-! ## Cosignature input (§5.4.1)

```
struct { TrustAnchorID log_id; uint64 start; uint64 end; HashValue hash; } MTCSubtree;
struct { uint8 label[16] = "mtc-subtree/v1\n\0"; TrustAnchorID cosigner_id;
         MTCSubtree subtree; } MTCSubtreeSignatureInput;
```
with `opaque TrustAnchorID<1..2^8-1>`. -/

/-- `"mtc-subtree/v1\n\0"`. -/
def subtreeLabel : Bytes :=
  [0x6d, 0x74, 0x63, 0x2d, 0x73, 0x75, 0x62, 0x74, 0x72, 0x65, 0x65, 0x2f, 0x76, 0x31, 0x0a, 0x00]

/-- A big-endian `uint64`: the low eight bytes, most significant first. -/
def putU64 (value : Nat) : Bytes := (putLE 8 value).reverse

/-- A trust anchor ID with its one-byte length prefix. -/
def putTrustAnchorId (id : Bytes) : Bytes := UInt8.ofNat id.length :: id

/-- A TrustAnchorID's binary form: 1 to 255 bytes. -/
def TrustAnchorIdOk (id : Bytes) : Prop := 0 < id.length ∧ id.length < 256

instance (id : Bytes) : Decidable (TrustAnchorIdOk id) := inferInstanceAs (Decidable (_ ∧ _))

/-- An `MTCSubtree`: a log, a range and the subtree hash. -/
structure SignedSubtree where
  logId : Bytes
  start : Nat
  stop : Nat
  hash : Digest
  deriving DecidableEq, Repr

/-- Fields fit their encodings: the log ID is a TrustAnchorID and the range fits `uint64`. -/
def SignedSubtree.Encodable (t : SignedSubtree) : Prop :=
  TrustAnchorIdOk t.logId ∧ t.start < 2 ^ 64 ∧ t.stop < 2 ^ 64

def SignedSubtree.encode (t : SignedSubtree) : Bytes :=
  putTrustAnchorId t.logId ++ putU64 t.start ++ putU64 t.stop ++ t.hash.toList

/-- `MTCSubtreeSignatureInput`, the message a cosigner signs. -/
def signatureInput (cosignerId : Bytes) (subtree : SignedSubtree) : Bytes :=
  subtreeLabel ++ putTrustAnchorId cosignerId ++ subtree.encode

/-! ## SHA-256 -/

/-- `HASH` = SHA-256 (FIPS 180-4), `Silmaril.Crypto.SHA256.digest`. -/
def sha256Hash : HashFn := fun msg =>
  ⟨(Silmaril.Crypto.SHA256.digest msg).toArray, by
    simp [Silmaril.Crypto.SHA256.digest_length]⟩

/-- A digest as the `BitVec 256` of `Silmaril.Elf.Link.Storeld` (`Ref.hash`), which reads the 32
hash bytes as one little-endian number. -/
def Digest.toBitVecLE (digest : Digest) : BitVec 256 := BitVec.ofNat 256 (leNat digest.toList)

def Digest.ofBitVecLE (value : BitVec 256) : Digest :=
  ⟨(putLE 32 value.toNat).toArray, by
    suffices ∀ width value, (putLE width value).length = width by simp [this]
    intro width; induction width <;> simp_all [putLE]⟩

end Silmaril.Formats.Mtc

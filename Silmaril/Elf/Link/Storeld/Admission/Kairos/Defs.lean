module

public import Silmaril.Elf.Link.Storeld.Admission.Wire.Defs

/-!
# Kairos: timeless proof admission

The Kairos plane admits a STORELD root image when an append-only Merkle Tree Certificates
log (`Silmaril.Formats.Mtc`) contains an entry binding the image's SHA-256 digest to a claim
and the proof that discharged it, checked by a checker of a given epoch. Kairos has no
wall-clock time: an entry stays admitted until its checker epoch is retired, and a landmark
stays trusted forever. Landmarks only grow, by coalescing a subtree into a subtree containing
it (`TrustStore.coalesce`); a witness into the smaller landmark becomes a witness into the
larger one by appending the containment proof (`Witness.coalesce`).

Witnesses carry no signatures: the trust store pins the landmark roots.

Leaf wire format, 112 bytes:

```
"KAIROS1\0" || rootSha256[32] || claimCid[32] || proofCid[32] || uint64 checkerEpoch
```
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Kairos

open Silmaril.Formats

/-- A log entry: the root image's digest, a claim, the proof of the claim, and the epoch of
the checker that accepted the proof. -/
structure Entry where
  rootSha256 : Storeld.Digest
  claimCid : Mtc.Digest
  proofCid : Mtc.Digest
  checkerEpoch : Nat
  deriving DecidableEq, Repr

namespace Entry

/-- The epoch fits its `uint64` field. -/
def Encodable (entry : Entry) : Prop := entry.checkerEpoch < 2 ^ 64

instance (entry : Entry) : Decidable entry.Encodable := inferInstanceAs (Decidable (_ < _))

def encode (entry : Entry) : Mtc.Bytes :=
  Wire.kairosTag ++ Wire.putRoot entry.rootSha256 ++ entry.claimCid.toList ++
    entry.proofCid.toList ++ Mtc.putU64 entry.checkerEpoch

def decode (bytes : Mtc.Bytes) : Option Entry :=
  if bytes.length = 112 ∧ bytes.take 8 = Wire.kairosTag then
    some ⟨Wire.getRoot (Wire.field bytes 8 32), Mtc.Digest.ofBytes (Wire.field bytes 40 32),
      Mtc.Digest.ofBytes (Wire.field bytes 72 32), Wire.getU64 (Wire.field bytes 104 8)⟩
  else none

end Entry

/-- A pinned subtree of the log and its hash. -/
structure Landmark where
  subtree : Mtc.Subtree
  root : Mtc.Digest
  deriving DecidableEq, Repr

structure TrustStore where
  landmarks : List Landmark
  /-- Checker epochs found unsound. -/
  retiredEpochs : List Nat
  requiredClaim : Option Mtc.Digest
  deriving DecidableEq, Repr

/-- A claimed log entry with its inclusion proof into one landmark. -/
structure Witness where
  landmarkIdx : Nat
  leafIndex : Nat
  entry : Entry
  proof : List Mtc.Digest
  deriving DecidableEq, Repr

inductive Error where
  | unknownLandmark
  | invalidSubtree
  | unencodable
  | badProof
  | rootMismatch
  | retiredEpoch (epoch : Nat)
  | claimMismatch
  deriving DecidableEq, Repr

/-- The claim is the required one, if the store requires one. -/
def ClaimOk (required : Option Mtc.Digest) (claim : Mtc.Digest) : Prop :=
  match required with
  | none => True
  | some expected => claim = expected

instance (required : Option Mtc.Digest) (claim : Mtc.Digest) : Decidable (ClaimOk required claim) :=
  match required with
  | none => inferInstanceAs (Decidable True)
  | some expected => inferInstanceAs (Decidable (claim = expected))

/-- What an accepted witness establishes. The proofs erase when compiled. -/
structure Cert (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest) where
  landmarkIdx : Nat
  leafIndex : Nat
  entry : Entry
  proof : List Mtc.Digest
  landmark : Landmark
  found : store.landmarks[landmarkIdx]? = some landmark
  valid : landmark.subtree.Valid
  encodable : entry.Encodable
  included : Mtc.verifyInclusion H landmark.subtree leafIndex entry.encode proof = some landmark.root
  rootMatches : entry.rootSha256 = rootSha256
  live : entry.checkerEpoch ∉ store.retiredEpochs
  claimOk : ClaimOk store.requiredClaim entry.claimCid

/-- The root digest the certificate admits. -/
def Cert.rootSha256 {H : Mtc.HashFn} {store : TrustStore} {root : Storeld.Digest}
    (_ : Cert H store root) : Storeld.Digest := root

/-- Admit `rootSha256` on the witness. There is no clock: the outcome depends only on the
store, the digest and the witness. -/
def verify (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest) (w : Witness) :
    Except Error (Cert H store rootSha256) :=
  if live : w.entry.checkerEpoch ∈ store.retiredEpochs then
    .error (.retiredEpoch w.entry.checkerEpoch)
  else
    match found : store.landmarks[w.landmarkIdx]? with
    | none => .error .unknownLandmark
    | some lm =>
      if valid : lm.subtree.Valid then
        if encodable : w.entry.Encodable then
          if included :
              Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root then
            if rootMatches : w.entry.rootSha256 = rootSha256 then
              if claimOk : ClaimOk store.requiredClaim w.entry.claimCid then
                .ok ⟨w.landmarkIdx, w.leafIndex, w.entry, w.proof, lm, found, valid, encodable,
                  included, rootMatches, live, claimOk⟩
              else .error .claimMismatch
            else .error .rootMismatch
          else .error .badProof
        else .error .unencodable
      else .error .invalidSubtree

/-! ## Store operations -/

/-- Retire a checker epoch: every entry it checked is rejected from now on. -/
def TrustStore.retire (store : TrustStore) (epoch : Nat) : TrustStore :=
  { store with retiredEpochs := epoch :: store.retiredEpochs }

/-- Coalesce the landmark at `innerIdx` into `outer`, given the containment proof of the inner
subtree in the outer one (`Mtc.verifySubtree`). Returns the store and the index of `outer`:
an equal landmark already in the store is reused, otherwise `outer` is added at the end. No
landmark is removed or moved, so every index stays valid. -/
def TrustStore.coalesce (H : Mtc.HashFn) (store : TrustStore) (innerIdx : Nat) (outer : Landmark)
    (coalesceProof : List Mtc.Digest) : Option (TrustStore × Nat) :=
  match store.landmarks[innerIdx]? with
  | none => none
  | some inner =>
    if Mtc.verifySubtree H inner.subtree outer.subtree inner.root coalesceProof = some outer.root then
      match store.landmarks.findIdx? (· == outer) with
      | some j => some (store, j)
      | none => some ({ store with landmarks := store.landmarks ++ [outer] }, store.landmarks.length)
    else none

/-- A witness into the inner landmark, moved to the coalesced one (`Mtc.composeInclusion`). -/
def Witness.coalesce (w : Witness) (outerIdx : Nat) (coalesceProof : List Mtc.Digest) : Witness :=
  { w with landmarkIdx := outerIdx, proof := Mtc.composeInclusion w.proof coalesceProof }

/-- The honest witness for `entry` at `index` of `log`, under the landmark `landmarkIdx` over
`subtree`. -/
def Witness.ofLog (H : Mtc.HashFn) (log : List Entry) (landmarkIdx : Nat) (subtree : Mtc.Subtree)
    (index : Nat) (entry : Entry) : Witness :=
  ⟨landmarkIdx, index, entry, Mtc.inclusionProof H (log.map Entry.encode) subtree index⟩

/-- The landmark is a subtree of `log` and pins its hash. -/
def Landmark.Matches (H : Mtc.HashFn) (log : List Entry) (lm : Landmark) : Prop :=
  lm.subtree.stop ≤ log.length ∧ lm.root = Mtc.subtreeHash H (log.map Entry.encode) lm.subtree

end Silmaril.Elf.Link.Storeld.Admission.Kairos

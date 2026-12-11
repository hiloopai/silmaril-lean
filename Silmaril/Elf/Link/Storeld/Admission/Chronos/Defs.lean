module

public import Silmaril.Elf.Link.Storeld.Admission.Wire.Defs

/-!
# Chronos: clock-driven operational clearance

The Chronos plane clears a STORELD root image for operation now. Its log entries bind the
image's SHA-256 digest to a policy and a validity window `[notBefore, notAfter)`; its
landmarks carry the time they were issued and expire after `maxLandmarkAge`. Operators withdraw
clearance by index, without reading entries: everything below `minimumIndex` is pruned, and
revoked ranges `[start, stop)` are rejected (the index-range revocation of Merkle Tree
Certificates). Rotating to a new tree head requires a consistency proof from the current one,
so indices keep naming the same entries as the log grows (`rotate_consistency_prefix`).

Witnesses carry no signatures: the trust store pins the landmark roots.

Leaf wire format, 88 bytes:

```
"CHRONOS1" || rootSha256[32] || policyId[32] || uint64 notBefore || uint64 notAfter
```
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Chronos

open Silmaril.Formats

/-- The half-open index range `[start, stop)`. -/
structure RevokedRange where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def RevokedRange.Contains (range : RevokedRange) (index : Nat) : Prop :=
  range.start ≤ index ∧ index < range.stop

instance (range : RevokedRange) (index : Nat) : Decidable (range.Contains index) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A log entry: the root image's digest, the policy clearing it, and its validity window. -/
structure Entry where
  rootSha256 : Storeld.Digest
  policyId : Mtc.Digest
  notBefore : Nat
  notAfter : Nat
  deriving DecidableEq, Repr

namespace Entry

/-- The timestamps fit their `uint64` fields. -/
def Encodable (entry : Entry) : Prop := entry.notBefore < 2 ^ 64 ∧ entry.notAfter < 2 ^ 64

instance (entry : Entry) : Decidable entry.Encodable := inferInstanceAs (Decidable (_ ∧ _))

def encode (entry : Entry) : Mtc.Bytes :=
  Wire.chronosTag ++ Wire.putRoot entry.rootSha256 ++ entry.policyId.toList ++
    Mtc.putU64 entry.notBefore ++ Mtc.putU64 entry.notAfter

def decode (bytes : Mtc.Bytes) : Option Entry :=
  if bytes.length = 88 ∧ bytes.take 8 = Wire.chronosTag then
    some ⟨Wire.getRoot (Wire.field bytes 8 32), Mtc.Digest.ofBytes (Wire.field bytes 40 32),
      Wire.getU64 (Wire.field bytes 72 8), Wire.getU64 (Wire.field bytes 80 8)⟩
  else none

end Entry

/-- A pinned subtree of the log, its hash, and when it was issued. -/
structure Landmark where
  subtree : Mtc.Subtree
  root : Mtc.Digest
  issuedAt : Nat
  deriving DecidableEq, Repr

structure TrustStore where
  landmarks : List Landmark
  /-- Entries below this index are pruned. -/
  minimumIndex : Nat
  revoked : List RevokedRange
  maxLandmarkAge : Nat
  requiredPolicy : Option Mtc.Digest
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
  | pruned (index minimum : Nat)
  | revoked (index : Nat)
  | futureLandmark
  | staleLandmark
  | notYetValid
  | expired
  | badProof
  | rootMismatch
  | policyMismatch
  deriving DecidableEq, Repr

/-- The policy is the required one, if the store requires one. -/
def PolicyOk (required : Option Mtc.Digest) (policy : Mtc.Digest) : Prop :=
  match required with
  | none => True
  | some expected => policy = expected

instance (required : Option Mtc.Digest) (policy : Mtc.Digest) :
    Decidable (PolicyOk required policy) :=
  match required with
  | none => inferInstanceAs (Decidable True)
  | some expected => inferInstanceAs (Decidable (policy = expected))

/-- A revoked range contains the index. -/
def TrustStore.Revoked (store : TrustStore) (index : Nat) : Prop :=
  ∃ range ∈ store.revoked, range.Contains index

instance (store : TrustStore) (index : Nat) : Decidable (store.Revoked index) :=
  inferInstanceAs (Decidable (∃ range ∈ store.revoked, range.Contains index))

/-- The landmark was issued at most `maxAge` before `now`, and not after it. -/
def Fresh (maxAge now : Nat) (lm : Landmark) : Prop := lm.issuedAt ≤ now ∧ now - lm.issuedAt ≤ maxAge

/-- What an accepted witness establishes at time `now`. The proofs erase when compiled. -/
structure Cert (H : Mtc.HashFn) (store : TrustStore) (rootSha256 : Storeld.Digest) where
  now : Nat
  landmarkIdx : Nat
  leafIndex : Nat
  entry : Entry
  proof : List Mtc.Digest
  landmark : Landmark
  found : store.landmarks[landmarkIdx]? = some landmark
  valid : landmark.subtree.Valid
  encodable : entry.Encodable
  unpruned : store.minimumIndex ≤ leafIndex
  unrevoked : ∀ range ∈ store.revoked, ¬ range.Contains leafIndex
  fresh : Fresh store.maxLandmarkAge now landmark
  inWindow : entry.notBefore ≤ now ∧ now < entry.notAfter
  included : Mtc.verifyInclusion H landmark.subtree leafIndex entry.encode proof = some landmark.root
  rootMatches : entry.rootSha256 = rootSha256
  policyOk : PolicyOk store.requiredPolicy entry.policyId

def Cert.rootSha256 {H : Mtc.HashFn} {store : TrustStore} {root : Storeld.Digest}
    (_ : Cert H store root) : Storeld.Digest := root

/-- Clear `rootSha256` at time `now`. Index checks come first and read no payload; then the
entry's window, the landmark's age, and the proof. -/
def verify (H : Mtc.HashFn) (store : TrustStore) (now : Nat) (rootSha256 : Storeld.Digest)
    (w : Witness) : Except Error (Cert H store rootSha256) :=
  if pruned : w.leafIndex < store.minimumIndex then
    .error (.pruned w.leafIndex store.minimumIndex)
  else if revoked : store.Revoked w.leafIndex then
    .error (.revoked w.leafIndex)
  else
    match found : store.landmarks[w.landmarkIdx]? with
    | none => .error .unknownLandmark
    | some lm =>
      if valid : lm.subtree.Valid then
        if encodable : w.entry.Encodable then
          if early : now < w.entry.notBefore then .error .notYetValid
          else if late : w.entry.notAfter ≤ now then .error .expired
          else if future : now < lm.issuedAt then .error .futureLandmark
          else if stale : store.maxLandmarkAge < now - lm.issuedAt then .error .staleLandmark
          else if included :
              Mtc.verifyInclusion H lm.subtree w.leafIndex w.entry.encode w.proof = some lm.root then
            if rootMatches : w.entry.rootSha256 = rootSha256 then
              if policyOk : PolicyOk store.requiredPolicy w.entry.policyId then
                .ok ⟨now, w.landmarkIdx, w.leafIndex, w.entry, w.proof, lm, found, valid,
                  encodable, Nat.le_of_not_lt pruned, fun range mem hit => revoked ⟨range, mem, hit⟩,
                  ⟨Nat.le_of_not_lt future, Nat.le_of_not_lt stale⟩,
                  ⟨Nat.le_of_not_lt early, Nat.lt_of_not_le late⟩, included, rootMatches, policyOk⟩
              else .error .policyMismatch
            else .error .rootMismatch
          else .error .badProof
        else .error .unencodable
      else .error .invalidSubtree

/-! ## Store operations -/

/-- Prune every entry below `minimum`. -/
def TrustStore.prune (store : TrustStore) (minimum : Nat) : TrustStore :=
  { store with minimumIndex := minimum }

/-- Revoke the indices `[range.start, range.stop)`. -/
def TrustStore.revoke (store : TrustStore) (range : RevokedRange) : TrustStore :=
  { store with revoked := range :: store.revoked }

/-- A new tree head and its consistency proof from the store's newest landmark. -/
structure Rotation where
  landmark : Landmark
  consistency : List Mtc.Digest
  deriving Repr

/-- Append the new tree head after checking `Mtc.verifyConsistency` from the newest landmark,
which must be a tree head too. Existing landmarks keep their indices. -/
def TrustStore.rotate (H : Mtc.HashFn) (store : TrustStore) (rotation : Rotation) :
    Option TrustStore :=
  match store.landmarks.getLast? with
  | none => none
  | some head =>
    if head.subtree.start = 0 ∧ rotation.landmark.subtree.start = 0 ∧
        Mtc.verifyConsistency H head.subtree.stop rotation.landmark.subtree.stop head.root
          rotation.landmark.root rotation.consistency = true then
      some { store with landmarks := store.landmarks ++ [rotation.landmark] }
    else none

/-- The honest witness for `entry` at `index` of `log`, under the landmark `landmarkIdx` over
`subtree`. -/
def Witness.ofLog (H : Mtc.HashFn) (log : List Entry) (landmarkIdx : Nat) (subtree : Mtc.Subtree)
    (index : Nat) (entry : Entry) : Witness :=
  ⟨landmarkIdx, index, entry, Mtc.inclusionProof H (log.map Entry.encode) subtree index⟩

/-- The landmark is a subtree of `log` and pins its hash. -/
def Landmark.Matches (H : Mtc.HashFn) (log : List Entry) (lm : Landmark) : Prop :=
  lm.subtree.stop ≤ log.length ∧ lm.root = Mtc.subtreeHash H (log.map Entry.encode) lm.subtree

end Silmaril.Elf.Link.Storeld.Admission.Chronos

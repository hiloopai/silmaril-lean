module

public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Defs

/-!
# Admission files: trust stores and witnesses

The `storeld-preflight` executable reads the inputs of both admission planes from four files:
a trust store and a witness (a "cert") per plane. Every file is a fixed sequence of fields with
no optional encodings, so each value has exactly one file (`Codec.Thms`). Integers are
big-endian `uint64` (`Mtc.putU64`), digests are 32 bytes, and lists are a `uint64` count and
that many fixed-width items. A one-byte flag, `0` or `1`, precedes the optional required claim
or policy. Decoders reject trailing bytes.

```
Kairos store   "KTRUST1\0" || uint64 n || n × (uint64 start || uint64 stop || root[32])
                           || uint64 m || m × uint64 retiredEpoch
                           || 0x00 | 0x01 claimCid[32]
Kairos cert    leaf[112] ("KAIROS1\0" …) || uint64 landmarkIdx || uint64 leafIndex
                           || uint64 k || k × digest[32]
Chronos store  "CTRUST1\0" || uint64 minimumIndex || uint64 maxLandmarkAge
                           || uint64 n || n × (uint64 start || uint64 stop || uint64 issuedAt || root[32])
                           || uint64 m || m × (uint64 start || uint64 stop)
                           || 0x00 | 0x01 policyId[32]
Chronos cert   leaf[88] ("CHRONOS1" …) || uint64 landmarkIdx || uint64 leafIndex
                           || uint64 k || k × digest[32]
```

A cert begins with the logged leaf itself (`Entry.encode`), so its first eight bytes are the
plane's leaf tag. The four magics differ pairwise, and a file of one kind never decodes as
another kind (`Codec.Thms`).
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Codec

open Silmaril.Formats

/-- A decoder reads a prefix of the input; its state is the rest. -/
abbrev Decoder (α : Type) := StateT Mtc.Bytes Option α

/-- The first `n` bytes. -/
def bytes (n : Nat) : Decoder Mtc.Bytes := fun bs =>
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- A big-endian `uint64`. -/
def u64 : Decoder Nat := fun bs =>
  if 8 ≤ bs.length then some (Wire.getU64 (bs.take 8), bs.drop 8) else none

def digest : Decoder Mtc.Digest := fun bs =>
  if 32 ≤ bs.length then some (Mtc.Digest.ofBytes (bs.take 32), bs.drop 32) else none

/-- The value, consuming nothing; fails on `none`. -/
def ofOption {α : Type} (value : Option α) : Decoder α := fun bs => value.map (·, bs)

/-- The bytes `m`, exactly. -/
def magic (m : Mtc.Bytes) : Decoder Unit := fun bs =>
  if bs.take m.length = m then some ((), bs.drop m.length) else none

/-- `n` items in a row. Every item decoder here consumes at least eight bytes, so a count beyond
the input fails within `bs.length / 8 + 1` steps. -/
def many {α : Type} (item : Decoder α) : Nat → Decoder (List α)
  | 0 => pure []
  | n + 1 => do
    let a ← item
    let as ← many item n
    return a :: as

/-- A `uint64` count, then that many items. -/
def list {α : Type} (item : Decoder α) : Decoder (List α) := do
  let n ← u64
  many item n

def putList {α : Type} (put : α → Mtc.Bytes) (xs : List α) : Mtc.Bytes :=
  Mtc.putU64 xs.length ++ xs.flatMap put

/-- A flag byte, `0` for absent or `1` for present, and the digest when present. -/
def optDigest : Decoder (Option Mtc.Digest) := fun bs =>
  match bs with
  | [] => none
  | flag :: bs =>
    if flag = 0 then some (none, bs)
    else if flag = 1 then (digest.run bs).map fun (d, rest) => (some d, rest)
    else none

def putOptDigest : Option Mtc.Digest → Mtc.Bytes
  | none => [0]
  | some d => 1 :: d.toList

/-- The value, with no bytes after it. -/
def whole {α : Type} (decoder : Decoder α) (bs : Mtc.Bytes) : Option α :=
  match decoder.run bs with
  | some (a, []) => some a
  | _ => none

/-- `"KTRUST1\0"`. -/
def kairosStoreMagic : Mtc.Bytes := [0x4b, 0x54, 0x52, 0x55, 0x53, 0x54, 0x31, 0x00]

/-- `"CTRUST1\0"`. -/
def chronosStoreMagic : Mtc.Bytes := [0x43, 0x54, 0x52, 0x55, 0x53, 0x54, 0x31, 0x00]

/-- A `uint64` count and the digests. -/
def putDigests (ds : List Mtc.Digest) : Mtc.Bytes := putList Vector.toList ds

end Silmaril.Elf.Link.Storeld.Admission.Codec

namespace Silmaril.Elf.Link.Storeld.Admission.Kairos

open Silmaril.Formats
open Codec

/-! ## Kairos files -/

def Landmark.Encodable (lm : Landmark) : Prop := lm.subtree.start < 2 ^ 64 ∧ lm.subtree.stop < 2 ^ 64

instance (lm : Landmark) : Decidable lm.Encodable := inferInstanceAs (Decidable (_ ∧ _))

def Landmark.encode (lm : Landmark) : Mtc.Bytes :=
  Mtc.putU64 lm.subtree.start ++ Mtc.putU64 lm.subtree.stop ++ lm.root.toList

def Landmark.decoder : Decoder Landmark := do
  let start ← u64
  let stop ← u64
  let root ← digest
  return ⟨⟨start, stop⟩, root⟩

/-- Every integer and count fits `uint64`. -/
def TrustStore.Encodable (store : TrustStore) : Prop :=
  store.landmarks.length < 2 ^ 64 ∧ (∀ lm ∈ store.landmarks, lm.Encodable) ∧
    store.retiredEpochs.length < 2 ^ 64 ∧ ∀ e ∈ store.retiredEpochs, e < 2 ^ 64

instance (store : TrustStore) : Decidable store.Encodable :=
  inferInstanceAs (Decidable (_ ∧ _))

def TrustStore.encode (store : TrustStore) : Mtc.Bytes :=
  kairosStoreMagic ++ putList Landmark.encode store.landmarks ++
    putList Mtc.putU64 store.retiredEpochs ++ putOptDigest store.requiredClaim

def TrustStore.decoder : Decoder TrustStore := do
  magic kairosStoreMagic
  let landmarks ← list Landmark.decoder
  let retiredEpochs ← list u64
  let requiredClaim ← optDigest
  return ⟨landmarks, retiredEpochs, requiredClaim⟩

def TrustStore.decode (bs : Mtc.Bytes) : Option TrustStore := whole TrustStore.decoder bs

/-- The 112-byte leaf. -/
def Entry.decoder : Decoder Entry := do
  let leaf ← Codec.bytes 112
  ofOption (Entry.decode leaf)

def Witness.Encodable (w : Witness) : Prop :=
  w.entry.Encodable ∧ w.landmarkIdx < 2 ^ 64 ∧ w.leafIndex < 2 ^ 64 ∧ w.proof.length < 2 ^ 64

instance (w : Witness) : Decidable w.Encodable := inferInstanceAs (Decidable (_ ∧ _))

def Witness.encode (w : Witness) : Mtc.Bytes :=
  w.entry.encode ++ Mtc.putU64 w.landmarkIdx ++ Mtc.putU64 w.leafIndex ++ putDigests w.proof

def Witness.decoder : Decoder Witness := do
  let entry ← Entry.decoder
  let landmarkIdx ← u64
  let leafIndex ← u64
  let proof ← list digest
  return ⟨landmarkIdx, leafIndex, entry, proof⟩

def Witness.decode (bs : Mtc.Bytes) : Option Witness := whole Witness.decoder bs

end Silmaril.Elf.Link.Storeld.Admission.Kairos

namespace Silmaril.Elf.Link.Storeld.Admission.Chronos

open Silmaril.Formats
open Codec

/-! ## Chronos files -/

def Landmark.Encodable (lm : Landmark) : Prop :=
  lm.subtree.start < 2 ^ 64 ∧ lm.subtree.stop < 2 ^ 64 ∧ lm.issuedAt < 2 ^ 64

instance (lm : Landmark) : Decidable lm.Encodable := inferInstanceAs (Decidable (_ ∧ _))

def Landmark.encode (lm : Landmark) : Mtc.Bytes :=
  Mtc.putU64 lm.subtree.start ++ Mtc.putU64 lm.subtree.stop ++ Mtc.putU64 lm.issuedAt ++
    lm.root.toList

def Landmark.decoder : Decoder Landmark := do
  let start ← u64
  let stop ← u64
  let issuedAt ← u64
  let root ← digest
  return ⟨⟨start, stop⟩, root, issuedAt⟩

def RevokedRange.Encodable (range : RevokedRange) : Prop := range.start < 2 ^ 64 ∧ range.stop < 2 ^ 64

instance (range : RevokedRange) : Decidable range.Encodable := inferInstanceAs (Decidable (_ ∧ _))

def RevokedRange.encode (range : RevokedRange) : Mtc.Bytes :=
  Mtc.putU64 range.start ++ Mtc.putU64 range.stop

def RevokedRange.decoder : Decoder RevokedRange := do
  let start ← u64
  let stop ← u64
  return ⟨start, stop⟩

/-- Every integer and count fits `uint64`. -/
def TrustStore.Encodable (store : TrustStore) : Prop :=
  store.minimumIndex < 2 ^ 64 ∧ store.maxLandmarkAge < 2 ^ 64 ∧
    store.landmarks.length < 2 ^ 64 ∧ (∀ lm ∈ store.landmarks, lm.Encodable) ∧
    store.revoked.length < 2 ^ 64 ∧ ∀ range ∈ store.revoked, range.Encodable

instance (store : TrustStore) : Decidable store.Encodable :=
  inferInstanceAs (Decidable (_ ∧ _))

def TrustStore.encode (store : TrustStore) : Mtc.Bytes :=
  chronosStoreMagic ++ Mtc.putU64 store.minimumIndex ++ Mtc.putU64 store.maxLandmarkAge ++
    putList Landmark.encode store.landmarks ++ putList RevokedRange.encode store.revoked ++
    putOptDigest store.requiredPolicy

def TrustStore.decoder : Decoder TrustStore := do
  magic chronosStoreMagic
  let minimumIndex ← u64
  let maxLandmarkAge ← u64
  let landmarks ← list Landmark.decoder
  let revoked ← list RevokedRange.decoder
  let requiredPolicy ← optDigest
  return ⟨landmarks, minimumIndex, revoked, maxLandmarkAge, requiredPolicy⟩

def TrustStore.decode (bs : Mtc.Bytes) : Option TrustStore := whole TrustStore.decoder bs

/-- The 88-byte leaf. -/
def Entry.decoder : Decoder Entry := do
  let leaf ← Codec.bytes 88
  ofOption (Entry.decode leaf)

def Witness.Encodable (w : Witness) : Prop :=
  w.entry.Encodable ∧ w.landmarkIdx < 2 ^ 64 ∧ w.leafIndex < 2 ^ 64 ∧ w.proof.length < 2 ^ 64

instance (w : Witness) : Decidable w.Encodable := inferInstanceAs (Decidable (_ ∧ _))

def Witness.encode (w : Witness) : Mtc.Bytes :=
  w.entry.encode ++ Mtc.putU64 w.landmarkIdx ++ Mtc.putU64 w.leafIndex ++ putDigests w.proof

def Witness.decoder : Decoder Witness := do
  let entry ← Entry.decoder
  let landmarkIdx ← u64
  let leafIndex ← u64
  let proof ← list digest
  return ⟨landmarkIdx, leafIndex, entry, proof⟩

def Witness.decode (bs : Mtc.Bytes) : Option Witness := whole Witness.decoder bs

end Silmaril.Elf.Link.Storeld.Admission.Chronos

module

public import Silmaril.Formats.Dasl.FunctionBag.Defs
public import Silmaril.Formats.Dasl.Wire.Canonical.Defs

/-! # Thin wire/BDASL boundary adapter for abstract-name `CasStore`

Adapts a raw byte store (`Name → Option ByteArray`) and a canonical wire profile
(`Wire.Profile Name`, specifically `Wire.Profile.bdasl` over `Wire.BdaslCid`)
into an abstract `CasStore Name`.

This adapter enforces:
- Object (`0x71`) vs raw-blob (`0x55`) CID codec separation (wrong kind returns
  `.invalidWire`, never `.missing` or `.found`),
- Canonical DRISL CBOR parsing on object blocks (malformed/non-canonical bytes
  return `.invalidWire`).

Cryptographic name/digest authentication (e.g. BLAKE3 over canonical wire bytes)
is explicitly external to this adapter and checked by the external BDASL
authenticator (`scripts/check-dasl-function-bag.py`).
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.FunctionBag.Wire

open Silmaril.Formats
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.FunctionBag

/-- Raw byte reader over an abstract `Name`. -/
abbrev ByteReader (Name : Type) := Name → Option ByteArray

def readerOfList {Name : Type} [DecidableEq Name] (entries : List (Name × ByteArray)) :
    ByteReader Name :=
  fun name => (entries.find? (·.1 == name)).map Prod.snd

/-- Adapt any `ByteReader Name` and `Wire.Profile Name` with an explicit raw-blob
name predicate into an abstract `CasStore Name`. -/
def casOfWireProfile {Name : Type} (profile : Dasl.Wire.Profile Name)
    (blobName : Name → Bool) (readBytes : ByteReader Name) : CasStore Name where
  readObj name :=
    if profile.objectName name then
      match readBytes name with
      | none => .missing
      | some bytes => match profile.parse? bytes with
        | none => .invalidWire
        | some tree => .found tree
    else .invalidWire
  readBlob name :=
    if blobName name then
      match readBytes name with
      | none => .missing
      | some bytes => .found bytes
    else .invalidWire

/-- Predicate identifying a BDASL raw-blob CID (`codec = 0x55`). -/
def bdaslBlobName (cid : Dasl.Wire.BdaslCid) : Bool :=
  Dasl.Wire.linkSupported (.blob cid)

/-- Thin BDASL CAS adapter (`Wire.Profile.bdasl`, supporting BLAKE3 `0x1e` and
SHA-256 `0x12` CIDs with disjoint object `0x71` and raw `0x55` codecs). -/
def casOfBdasl (readBytes : ByteReader Dasl.Wire.BdaslCid) : CasStore Dasl.Wire.BdaslCid :=
  casOfWireProfile Dasl.Wire.Profile.bdasl bdaslBlobName readBytes

/-- Canonical DRISL wire bytes emitted by `Wire.canonicalBdaslModel`. -/
def bdaslBytes (tree : Shallow Dasl.Wire.BdaslCid) : ByteArray :=
  (Dasl.Wire.canonicalBdaslModel tree).encode.toByteArray

/-- Construct a BDASL BLAKE3 object CID (`0x01 0x71 0x1e 0x20 || digest32`) from
any 32-byte digest without running BLAKE3 in Lean. -/
def mkBdaslBlake3ObjectCid (digest : List UInt8) (hlen : digest.length = 32) :
    Dasl.Wire.BdaslCid :=
  ⟨[0x01, 0x71, 0x1e, 0x20] ++ digest, by
    simp [Cbor.Drisl.CidProfile.accepts, Cbor.Drisl.cidOk, Cbor.Drisl.LinkRule.bdasl, hlen]⟩

/-- Construct a BDASL BLAKE3 raw-blob CID (`0x01 0x55 0x1e 0x20 || digest32`)
from any 32-byte digest without running BLAKE3 in Lean. -/
def mkBdaslBlake3RawCid (digest : List UInt8) (hlen : digest.length = 32) :
    Dasl.Wire.BdaslCid :=
  ⟨[0x01, 0x55, 0x1e, 0x20] ++ digest, by
    simp [Cbor.Drisl.CidProfile.accepts, Cbor.Drisl.cidOk, Cbor.Drisl.LinkRule.bdasl, hlen]⟩

/-- Structural check ensuring a shallow BDASL tree contains no dictionaries and
satisfies CBOR length bounds without inspecting digest bytes. -/
def smallNoDictB : Shallow Dasl.Wire.BdaslCid → Bool
  | .ref _ => true
  | .obj e _ | .blob e _ => e.elim
  | .i64 _ | .bool _ | .null => true
  | .bytes bs => decide (bs.size < 2 ^ 64)
  | .string s => decide (s.utf8ByteSize < 2 ^ 64)
  | .list len children =>
    decide (len < 2 ^ 64) && (List.finRange len).all (fun i => smallNoDictB (children i))
  | .dict _ _ => false

/-- Structural check ensuring every link in a shallow BDASL tree matches its
CID codec (`0x71` for `.obj`, `0x55` for `.blob`). -/
def allBdaslLinksSupportedB : Shallow Dasl.Wire.BdaslCid → Bool
  | .ref link => Dasl.Wire.linkSupported link
  | .obj e _ | .blob e _ => e.elim
  | .i64 _ | .bytes _ | .string _ | .bool _ | .null => true
  | .list len children =>
    (List.finRange len).all (fun i => allBdaslLinksSupportedB (children i))
  | .dict _ _ => false

end Silmaril.Formats.Dasl.FunctionBag.Wire

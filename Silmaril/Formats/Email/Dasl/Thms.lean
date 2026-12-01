module

public import Silmaril.Formats.Email.Dasl.Codec
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms
import Silmaril.Formats.Dasl.Wire.Thms
import Silmaril.Proofs.Formats.Email.Dasl.Basic

public section

namespace Silmaril.Formats.Email.Dasl

open Silmaril.Formats.Dasl

@[simp] theorem Object.fromNode_toNode (obj : Object) : fromNode? obj.toNode = some obj :=
  Proofs.Formats.Email.Dasl.node_roundtrip obj

@[expose] def nodeCodec : Codec Object := ⟨Object.toNode, Object.fromNode?, Object.fromNode_toNode⟩

theorem Object.toNode_injective : Function.Injective Object.toNode := nodeCodec.injective

theorem Object.wire_roundtrip {obj : Object} {block : ByteArray} (encoded : obj.encode? = some block) :
    Object.decode? block = some obj := by
  simp [Object.decode?, Wire.parse_renderBounded encoded]

theorem Object.cid?_iff {obj : Object} {key : NodeCid} :
    obj.cid? = some key ↔
      ∃ block, obj.encode? = some block ∧ WithinSha256Limit block ∧ NodeCid.ofBlock block = key := by
  simp [Object.cid?, Option.bind_eq_some_iff, WithinSha256Limit, guard]

theorem RawCid.binary_ofBytes (original : ByteArray) :
    (ofBytes original).val.val = [1, 0x55, 0x12, 0x20] ++ Crypto.SHA256.digest original.data.toList := rfl

theorem NodeCid.binary_ofBlock (block : ByteArray) :
    (ofBlock block).val.val = [1, 0x71, 0x12, 0x20] ++ Crypto.SHA256.digest block.data.toList := rfl

/-- The two CID codecs are disjoint for arbitrary payloads, even if their digests coincide. -/
theorem nodeCid_ne_rawCid (node : NodeCid) (raw : RawCid) : node.val ≠ raw.val := by
  intro same
  exact Wire.object_raw_disjoint (same ▸ node.property) raw.property

theorem RawCid.resolve_iff {key : RawCid} {read : RawReader} {bytes : ByteArray} :
    key.resolve? read = some bytes ↔ read key = some bytes ∧ key.Integrity bytes := by
  simp [RawCid.resolve?, Option.filter_eq_some_iff]

theorem Object.exactSource_iff {obj : Object} {read : RawReader} {bytes : ByteArray} :
    obj.ExactSource read bytes ↔
      ∃ key, obj.raw? = some key ∧ read key = some bytes ∧ key.Integrity bytes := by
  simp only [ExactSource, Option.bind_eq_some_iff, RawCid.resolve_iff]

theorem bare_ofBytes_exact {original : ByteArray} {read : RawReader} (bound : WithinSha256Limit original)
    (found : read (RawCid.ofBytes original) = some original) :
    (Object.bare (RawCid.ofBytes original)).ExactSource read original :=
  Object.exactSource_iff.mpr ⟨_, rfl, found, bound, rfl⟩

/-- Uniqueness follows from the fixed reader and the object's raw reference. -/
theorem Object.exactSource_unique {obj : Object} {read : RawReader} {a b : ByteArray}
    (ha : obj.ExactSource read a) (hb : obj.ExactSource read b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

@[simp] theorem parsed_no_exactSource (p : Parsed) (read : RawReader) (b : ByteArray) :
    ¬ (Object.parsed p).ExactSource read b := by simp [Object.ExactSource, Object.raw?]

@[simp] theorem paired_projections (p : Parsed) (key : RawCid) :
    (Object.parsedRaw ⟨p, key⟩).parsed? = some p ∧ (Object.parsedRaw ⟨p, key⟩).raw? = some key :=
  ⟨rfl, rfl⟩

@[simp] theorem structured_of_core (c : Core) :
    (Metadata.structured c.toMessage).toCore = c := rfl

@[simp] theorem Parsed.toCore_project (level : Detail) (policy : BodyPolicy) (m : Mail) :
    (project level policy m).toCore = project .core policy m := by cases level <;> rfl

theorem Parsed.FaithfulTo.toCore {p : Parsed} {parses : ParseRelation} {source : ByteArray}
    (faithful : p.FaithfulTo parses source) : p.toCore.FaithfulTo parses source := by
  obtain ⟨m, accepted, same⟩ := faithful
  exact ⟨m, accepted, (Parsed.toCore_project _ _ _).symm.trans (congrArg Parsed.toCore same)⟩

theorem WithRaw.faithful_iff {both : WithRaw} {read : RawReader} {parses : ParseRelation} :
    both.Faithful read parses ↔ ∃ bytes m, read both.raw = some bytes ∧ both.raw.Integrity bytes ∧
      parses bytes m ∧ Parsed.project both.parsed.metadata.detail both.parsed.bodyPolicy m = both.parsed := by
  simp [Faithful, Object.exactSource_iff, Object.raw?, Parsed.FaithfulTo, and_assoc, exists_and_left]

end Silmaril.Formats.Email.Dasl

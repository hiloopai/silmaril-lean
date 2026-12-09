module

public import Silmaril.Formats.Binary.CanonicalULEB128.Defs
import Silmaril.Proofs.Formats.Binary.CanonicalULEB128.Correctness

public section

namespace Silmaril.Formats.Binary.CanonicalULEB128

/-- A successful read splits the input at the end of a canonical value, with
the remaining bytes starting exactly at the returned cursor. -/
theorem readPrefix_ok_iff {source : Bytes} {offset next : Nat} {value : UInt64} :
    readPrefix source offset = .ok (value, next) ↔
      ∃ octets : List UInt8,
        source.toList.drop offset = octets ++ source.toList.drop next ∧
        Wire octets value ∧ next = offset + octets.length :=
  Proofs.Formats.Binary.CanonicalULEB128.readPrefix_ok_iff

/-- The canonical wire spelling is unique and is produced by the encoder. -/
theorem wire_iff_encode {octets : List UInt8} {value : UInt64} :
    Wire octets value ↔ octets = (encode value).toList :=
  Proofs.Formats.Binary.CanonicalULEB128.wire_iff_encode

/-- A successful prefix can be re-encoded byte for byte, leaving the suffix intact. -/
theorem readPrefix_eq_encode {source : Bytes} {offset next : Nat} {value : UInt64}
    (h : readPrefix source offset = .ok (value, next)) :
    source.toList.drop offset = (encode value).toList ++ source.toList.drop next ∧
      next = offset + (encode value).length := by
  obtain ⟨octets, split, wire, cursor⟩ := readPrefix_ok_iff.mp h
  rw [wire_iff_encode.mp wire] at split cursor
  exact ⟨split, by simpa using cursor⟩

/-- Read an encoded value after any leading bytes, stopping before the suffix. -/
theorem readPrefix_encode (value : UInt64) (leading trailing : Bytes) :
    readPrefix (leading.append ((encode value).append trailing)) leading.length =
      .ok (value, leading.length + (encode value).length) :=
  Proofs.Formats.Binary.CanonicalULEB128.readPrefix_encode value leading trailing

/-- The exact reader accepts precisely the canonical encoding of its result. -/
theorem readExact_ok_iff {source : Bytes} {value : UInt64} :
    readExact source = .ok value ↔ source = encode value :=
  Proofs.Formats.Binary.CanonicalULEB128.readExact_ok_iff

end Silmaril.Formats.Binary.CanonicalULEB128

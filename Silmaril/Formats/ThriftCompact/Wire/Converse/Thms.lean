module

public import Silmaril.Formats.ThriftCompact.Wire.Converse.Defs
import Silmaril.Proofs.Formats.ThriftCompact.Wire.Converse

/-! The struct traversal converse on the admitted grammar. -/

public section

namespace Silmaril.Formats.ThriftCompact.Wire

open Traversal

/-- If `readStruct` succeeds and the struct reaches no field of an unsupported
type, the consumed bytes are in the declarative grammar within the traversal
limits, and the returned spans hold the declared fields. -/
theorem readStruct_converse {reader : Reader} {offset next : Nat} {spans : List Field}
    (read : readStruct reader offset = .ok (spans, next))
    (supported : ¬ ReachesUnsupported reader.mode 0 (reader.source.toList.drop offset)) :
    ∃ bytes suffix fields, reader.source.toList.drop offset = bytes ++ suffix ∧
      next = offset + bytes.length ∧ FieldsWire reader.mode 0 bytes fields ∧
      Fits reader.limits fields ∧ SpansHold reader.mode reader.source.toList next fields spans :=
  Proofs.Formats.ThriftCompact.Wire.Converse.readStruct_converse read supported

/-- Bytes in the grammar never reach an unsupported field type, whatever follows them. -/
theorem FieldsWire.not_reaches {mode : VarintMode} {previous : Int} {bytes : List UInt8}
    {fields : List (Int × Value)} (wire : FieldsWire mode previous bytes fields)
    (rest : List UInt8) : ¬ ReachesUnsupported mode previous (bytes ++ rest) :=
  Proofs.Formats.ThriftCompact.Wire.Converse.fieldsWire_not_reaches wire rest

/-- On structs that `readStruct` accepts, the admission condition is exact: the
struct avoids unsupported field types if and only if its bytes are in the
grammar. -/
theorem readStruct_supported_iff {reader : Reader} {offset next : Nat} {spans : List Field}
    (read : readStruct reader offset = .ok (spans, next)) :
    ¬ ReachesUnsupported reader.mode 0 (reader.source.toList.drop offset) ↔
      ∃ bytes suffix fields, reader.source.toList.drop offset = bytes ++ suffix ∧
        FieldsWire reader.mode 0 bytes fields := by
  refine ⟨fun supported => ?_, fun ⟨_, suffix, _, dropped, wire⟩ => dropped ▸ wire.not_reaches suffix⟩
  obtain ⟨bytes, suffix, fields, dropped, -, wire, -⟩ := readStruct_converse read supported
  exact ⟨bytes, suffix, fields, dropped, wire⟩

end Silmaril.Formats.ThriftCompact.Wire

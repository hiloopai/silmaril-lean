module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Thms
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Tag

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary

public section

/-- Each decoded field has the admitted discriminator at its original table. -/
theorem header_tag {bytes : KBytes} {position : Nat} {field : Wire.FieldHeader Kind}
    (accepted : header bytes position = .ok field) : Wire.fieldTypeTag bytes position = .ok field.kind.tag :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.header_tag accepted

theorem field_tag {bytes : KBytes} {depth position used : Nat} {name : Option String} {nullable : Bool}
    {kind : Kind} {children : List (Field Kind)} (wire : FieldWire bytes depth position (.node name nullable kind children) used) :
    Wire.fieldTypeTag bytes position = .ok kind.tag := by
  cases wire with
  | node original _ _ => exact header_tag original

theorem readMessage_wire {limits : Limits} {metadata : KBytes} {schema : Schema}
    (accepted : readMessage limits metadata = .ok schema) : SchemaWire limits metadata schema :=
  readMessageFor_wire accepted

theorem readMessage_iff {limits : Limits} {metadata : KBytes} {schema : Schema} :
    readMessage limits metadata = .ok schema ↔ SchemaWire limits metadata schema :=
  readMessageFor_iff

/-- The checked declaration comes from the original ordered Field vectors
in the padded V5 metadata. The cursor ends at the original metadata limit. -/
theorem readFrame_wire {limits : Limits} {input : KBytes} {schema : Schema} {next : Nat}
    (accepted : readFrame limits input = .ok (schema, next)) :
    ∃ size, next = 8 + size ∧
      EnvelopeWire limits.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      SchemaWire limits (input.slice 8 size) schema :=
  readFrameFor_wire accepted

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary

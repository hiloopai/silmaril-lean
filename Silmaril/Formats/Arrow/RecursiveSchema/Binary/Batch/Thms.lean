module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch.Wire

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch

open RecursiveSchema.Batch (BufferWire Cursor)
open RecursiveSchema.Batch.Semantics (Presence)

theorem decode_wire {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    {frame : Frame limits schema input offset} {observed : Observation}
    (read : decode frame = .ok observed) : ObservationWire frame observed :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch.decoded read

/-- The checked observation retains the exact original descriptor partition,
original bitmap spans and the typed payload of each node in declaration order. -/
theorem readFrame_wire {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    {frame : Frame limits schema input offset} {observed : Observation}
    (read : readFrame limits schema input offset = .ok (frame, observed)) :
    ObservationWire frame observed :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch.read_frame read

/-- The frame follows the original checked Schema. Its metadata witness is
retained in `First.schema_read`. -/
theorem readFirst_wire {limits : Limits} {input : KBytes}
    {first : First limits input} {observed : Observation}
    (read : readFirst limits input = .ok (first, observed)) :
    ObservationWire first.batch observed :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch.read_first read

/-- Every physical slot, including a hidden one, has an original offset
pair and an observation masked by its own validity and ancestor visibility. -/
theorem BinaryWire.value_at {body : KBytes} {node : FieldNode} {offsets data : Buffer}
    {presence : Presence} {values : List (Option KBytes)}
    (wire : BinaryWire body node offsets data presence values)
    {slot : Nat} (inRange : slot < node.length) :
    ∃ value, values[slot]? = some value ∧
      SlotWire (binaryBuffers body offsets data) presence slot value :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch.value_at wire inRange

/-- Both signed offset words and every visible, valid value are exact slices
of the original input. Equal endpoints give a present empty byte string. -/
theorem SlotWire.absolute {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) {offsetCursor dataCursor : Cursor}
    {offsets data : Buffer} (offsetWire : BufferWire frame.carrier offsetCursor offsets)
    (dataWire : BufferWire frame.carrier dataCursor data)
    {presence : Presence} {slot : Nat} {value : Option KBytes}
    (wire : SlotWire (binaryBuffers frame.body offsets data) presence slot value) :
    ∃ lo hi,
      4 * (slot + 1) + 4 ≤ offsets.length ∧
      KBytes.leVal ((input.toList.drop (frame.bodyStart + offsets.offset + 4 * slot)).take 4) = lo ∧
      KBytes.leVal ((input.toList.drop (frame.bodyStart + offsets.offset + 4 * (slot + 1))).take 4) = hi ∧
      lo ≤ hi ∧ hi ≤ data.length ∧ hi < 2^31 ∧
      value.map KBytes.toList =
        if presence.visible[slot]? = some true ∧ presence.valid[slot]? = some true then
          some ((input.toList.drop (frame.bodyStart + data.offset + lo)).take (hi - lo)) else none :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Batch.slot_absolute frame offsetWire dataWire wire

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch

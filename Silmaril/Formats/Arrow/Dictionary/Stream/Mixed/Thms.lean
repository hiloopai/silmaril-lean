module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed

theorem Internal.open_schema_as_wire {α β : Type}
    {parse : Arrow.Limits → KBytes → Except Arrow.Error α}
    {fieldsOf : α → List β} {dictionaries : List β → List Field}
    {limits : Limits} {input : KBytes} {schema : α} {cursor : Many.Internal.Cursor}
    (opened : Internal.openSchemaAs parse fieldsOf dictionaries limits input = .ok (schema, cursor)) :
    input.len ≤ limits.stream.wireBytes ∧ input.wf = true ∧
    ((dictionaries (fieldsOf schema)).map (·.id)).Nodup ∧
    ∃ size, EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      parse limits.stream.ipc (input.slice 8 size) = .ok schema ∧
      Many.Internal.schemaWork (fieldsOf schema).length ≤ limits.work ∧
      cursor = ⟨0, 8 + size, limits.work - Many.Internal.schemaWork (fieldsOf schema).length⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.open_schema_as_wire opened

theorem Internal.open_schema_with_wire {α : Type}
    {parse : Arrow.Limits → KBytes → Except Arrow.Error (List α)} {dictionaries : List α → List Field}
    {limits : Limits} {input : KBytes} {fields : List α} {cursor : Many.Internal.Cursor}
    (opened : Internal.openSchemaWith parse dictionaries limits input = .ok (fields, cursor)) :
    input.len ≤ limits.stream.wireBytes ∧ input.wf = true ∧ ((dictionaries fields).map (·.id)).Nodup ∧
    ∃ size, EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      parse limits.stream.ipc (input.slice 8 size) = .ok fields ∧
      Many.Internal.schemaWork fields.length ≤ limits.work ∧
      cursor = ⟨0, 8 + size, limits.work - Many.Internal.schemaWork fields.length⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.open_schema_with_wire opened

/-- The trace consumes original frames in order and ends at exact EOS or
the first failed step. Every decoded column follows its schema route. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.read_wire success

/-- Each observed batch is decoded from its original RecordBatch body.
Ordinary values and dictionary indices retain the physical Int32 values
and null slots, and dictionary values expand by schema ID. -/
theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (Many.Internal.forWidth limits trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.batch_uses_schema wire member

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed

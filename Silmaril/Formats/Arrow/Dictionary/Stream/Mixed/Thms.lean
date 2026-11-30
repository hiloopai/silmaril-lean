module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed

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

module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Two.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Two

/-- The schema orders the physical columns, and their IDs select the full
bases from the original stream in either arrival order. The ordered record
prefix uses those bases, and ends at exact EOS or the next frame boundary. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Two.read_wire success

/-- Every observed batch uses the two original bases with its schema's IDs,
in physical field order. The base witnesses are returned in schema order
for either order of their wire offsets. -/
theorem TraceWire.batch_uses_schema_ids {limits : Limits} {input : KBytes} {trace : Trace}
    {batch : Batch} (wire : TraceWire limits input trace) (member : batch ∈ trace.batches) :
    ∃ first second firstOffset firstEnd secondOffset secondEnd recordOffset size message,
      trace.dictionaries = (some first, some second) ∧
      BaseWire limits input trace.fields.1.id firstOffset firstEnd first ∧
      BaseWire limits input trace.fields.2.id secondOffset secondEnd second ∧
      MessageWire limits input recordOffset size message ∧ message.kind = .record ∧
      RecordWire input (recordOffset + 8 + size) trace.fields (first, second) message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Two.batch_uses_schema_ids wire member

end Silmaril.Formats.Arrow.Dictionary.Stream.Two

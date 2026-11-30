module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many

/-- Completed bases and batches use contiguous original frames. Every
physical index column is interpreted by its schema ID in schema order.
The trace stops at the first failed step or exact EOS. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.read_wire success

theorem TraceWire.distinct_base_ids {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) : (trace.bases.map Prod.fst).Nodup :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.distinct_base_ids wire

/-- For distinct IDs the schema's lookup is independent of base arrival order. -/
theorem lookup_permuted {bases permuted : Bases} (distinct : (bases.map Prod.fst).Nodup)
    (permutation : bases.Perm permuted) (id : Int) : bases.lookup id = permuted.lookup id :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.lookup_permuted distinct permutation id

/-- Every completed batch comes from one body whose physical columns match
the schema order and expand through their declared IDs. -/
theorem TraceWire.batch_uses_schema_ids {limits : Limits} {input : KBytes} {trace : Trace}
    {batch : Batch} (wire : TraceWire limits input trace) (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (Internal.forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.batch_uses_schema_ids wire member

end Silmaril.Formats.Arrow.Dictionary.Stream.Many

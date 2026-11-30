module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8

/-- Original frames cover the completed prefix, in order, up to the first
failure or the exact EOS marker. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.read_wire success

/-- Each completed record comes from its original body and consumes all its
field nodes and buffers in schema order. -/
theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (Many.Internal.forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧ RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.batch_uses_schema wire member

/-- The chosen field uses its own node and consecutive original body
descriptors, starting after the arities of the preceding fields. -/
theorem ColumnsWire.field_at {bases : Many.Bases} {body : KBytes} {fields : List MixedFlatField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {index : Nat}
    {field : MixedFlatField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[index]? = some field) (nodeAt : nodes[index]? = some node)
    (columnAt : batch[index]? = some column) :
    ∃ buffers, Body.nextColumn body field.physical.type
      ((descriptors.drop (bufferIndex fields index)).take (arity field)) = some (buffers, []) ∧
      ColumnWire bases field node buffers column :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.field_at wire fieldAt nodeAt columnAt

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8

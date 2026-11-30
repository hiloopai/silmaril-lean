module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values

open Many.Internal (forWidth)

/-- The completed prefix follows contiguous original frames, with exact EOS
or a refusal at the first failed step. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.read_wire success

/-- Each retained base uses the original buffer layout declared for its ID. -/
theorem TraceWire.base_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ field offset size message,
      (field, values.kind) ∈ baseDeclarations trace.fields ∧ field.id = id ∧
      MessageWire (forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .dictionary id false ∧
      Stream.ColumnWire input (offset + 8 + size) message (baseField values.kind) values.cells :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.base_uses_schema wire member

theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧ RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.batch_uses_schema wire member

/-- Select a column's original span by its schema position. A dictionary
column retains its width-sized decoded index slots and expands by schema ID. -/
theorem ColumnsWire.field_at {bases : Bases} {body : KBytes} {fields : List MixedValueField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {position : Nat}
    {field : MixedValueField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[position]? = some field) (nodeAt : nodes[position]? = some node)
    (columnAt : batch[position]? = some column) :
    ColumnWire bases body field node
      ((descriptors.drop (Signed.bufferIndex (fields.map physical) position)).take (arity field)) column :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.field_at wire fieldAt nodeAt columnAt

/-- A live output from a dictionary expansion has the value type declared
for that schema field, including when other IDs have different value types. -/
theorem TraceWire.dictionary_cells_typed {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {body : KBytes} {field : Field}
    {kind : Arrow.FieldType} {index : DictionaryIndexType} {node : FieldNode} {descriptors : List Buffer}
    {indices : Signed.Indices} {values : TypedColumn}
    (column : ColumnWire trace.bases body (.dictionary field kind index) node descriptors (.dictionary indices values))
    {cell : Option Value} (member : cell ∈ values.cells) :
    CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.dictionary_cells_typed wire column member

/-- For a column or index refusal, the body was checked and all preceding
fields of that record decoded from their own buffer spans. -/
theorem Internal.decode_first_field_failure {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Bases} {bindings : List (Internal.Binding bases)} {message : BatchMessage} {cause : Error}
    (fieldError : match cause with | .stream _ => False | _ => True)
    (failed : Internal.decodeRecord limits input start bindings message = .error cause) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits (bindings.map (Signed.layoutField ∘ physical ∘ Internal.Binding.field)) body.len ∧
      FirstFieldFailure body 0 bindings message.metadata.nodes message.metadata.buffers cause :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.decode_first_field_failure fieldError failed

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values

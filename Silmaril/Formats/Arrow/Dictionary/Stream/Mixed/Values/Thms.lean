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

theorem ColumnsWireUsing.field_at {bases : Bases} {α : Type} {bytes : α → KBytes}
    {fields : List MixedValueField} {nodes : List FieldNode} {descriptors : List α} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes descriptors batch) {position : Nat}
    {field : MixedValueField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[position]? = some field) (nodeAt : nodes[position]? = some node)
    (columnAt : batch[position]? = some column) :
    ColumnWireUsing bases bytes field node
      ((descriptors.drop (bufferIndex fields position)).take (arity field)) column :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.field_at_using wire fieldAt nodeAt columnAt

theorem cells_typed_using {α : Type} (kind : Arrow.FieldType) (bytes : α → KBytes)
    (descriptors : List α) {buffers : Body.ColumnBuffers}
    (layout : Body.nextColumnUsing bytes kind descriptors = some (buffers, []))
    {node : FieldNode} {cells : Column} (wire : Body.ColumnWire node buffers cells)
    {cell : Option Value} (member : cell ∈ cells) : CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.cells_typed_using kind bytes descriptors
    layout wire.2.2.1 member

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

theorem Internal.bases_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    (wf : input.wf = true) (fuel entries : Nat) (cursor : Many.Internal.Cursor) (seen : Bases) :
    BasesWire limits input fields fuel entries cursor seen
      (Many.Internal.readBasesWith (Internal.nextBase limits input fields) fuel entries cursor seen) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.bases_wire wf fuel entries cursor seen

theorem Internal.read_base_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {message : BatchMessage} {kind : Arrow.FieldType} {values : TypedColumn}
    (wf : input.wf = true) (success : Internal.readBase limits input start message kind = .ok values) :
    values.kind = kind ∧ Stream.ColumnWire input start message (baseField kind) values.cells :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.read_base_wire wf success

theorem base_column_typed {input : KBytes} {start : Nat} {message : BatchMessage}
    {kind : Arrow.FieldType} {cells : Column}
    (original : Stream.ColumnWire input start message (baseField kind) cells)
    {cell : Option Value} (selected : cell ∈ cells) : CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.base_column_typed original selected

theorem expanded_cell_typed {kind : Arrow.FieldType} {cells : Column}
    (typed : ∀ cell ∈ cells, CellHasType kind cell) {indices : Signed.Indices}
    {values : Column} (expanded : Signed.referenceExpand cells indices = some values)
    {cell : Option Value} (member : cell ∈ values) : CellHasType kind cell :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.expanded_cell_typed typed expanded member

/-- Shared decoding for original or expanded descriptors in schema order. -/
theorem Internal.columns_using_wire {bases : Bases} {α : Type} {bytes : α → KBytes}
    {position : Nat} {bindings : List (Internal.Binding bases)} {nodes : List FieldNode}
    {descriptors : List α} {batch : Batch}
    (success : Internal.readColumnsUsing bytes position bindings nodes descriptors = .ok batch) :
    ColumnsWireUsing bases bytes (bindings.map Internal.Binding.field) nodes descriptors batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.columns_using_wire success

theorem Internal.decode_record_slice {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Bases} {bindings : List (Internal.Binding bases)} {message : BatchMessage} {batch : Batch}
    (success : Internal.decodeRecord limits input start bindings message = .ok batch) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits ((bindings.map Internal.Binding.field).map (Signed.layoutField ∘ physical)) body.len ∧
      ColumnsWire bases body (bindings.map Internal.Binding.field) message.metadata.nodes message.metadata.buffers batch := by
  simpa only [List.map_map, Function.comp_def] using
    Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.decode_slice success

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

module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed

/-- The full unsigned word is recoverable from either signed branch. -/
theorem signed_word_exact {width : IndexWidth} {word : Nat} (fits : word < 2 * signBit width) :
    let sign := Int.ofNat (signBit width)
    let index := signedWord width word;
    -sign ≤ index ∧ index < sign ∧
      (word < signBit width → index = Int.ofNat word) ∧
      (signBit width ≤ word → index < 0 ∧ index + 2 * sign = Int.ofNat word) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.signed_word_exact fits

theorem index_cell_wire {width : IndexWidth} {bitmap data : KBytes} {row : Nat} {index : Option Int}
    (success : readIndexCell width bitmap data row = .ok index) :
    IndexCellWire width bitmap data row index :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.index_cell_wire success

theorem index_column_wire_with {signed : Bool} {width : IndexWidth} {node : FieldNode}
    {bitmap data : KBytes} {indices : Indices}
    (success : readIndicesWith signed width node bitmap data = .ok indices) :
    IndexColumnWireWith signed width node bitmap data indices :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.index_column_wire success

theorem index_column_wire {width : IndexWidth} {node : FieldNode} {bitmap data : KBytes}
    {indices : Indices} (success : readIndices width node bitmap data = .ok indices) :
    IndexColumnWire width node bitmap data indices :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.index_column_wire success

theorem IndexColumnWireWith.cell_at {signed : Bool} {width : IndexWidth} {node : FieldNode}
    {bitmap data : KBytes} {indices : Indices} (wire : IndexColumnWireWith signed width node bitmap data indices)
    {row : Nat} {index : Option Int} (indexAt : indices[row]? = some index) :
    IndexCellWireWith signed width bitmap data row index :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.index_column_cell_at wire indexAt

theorem Internal.read_field_wire_with {signed : Bool} {bases : Many.Bases} {body : KBytes} {position : Nat}
    {binding : Internal.Binding bases} {node : FieldNode} {descriptors : List Buffer} {observed : ObservedColumn}
    (success : Internal.readFieldWith signed body position node descriptors binding = .ok observed) :
    ColumnWireWith signed bases body binding.field node descriptors observed :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.read_field_wire_with success

/-- A selected slot comes from its own width-sized word and validity bit. -/
theorem IndexColumnWire.cell_at {width : IndexWidth} {node : FieldNode} {bitmap data : KBytes}
    {indices : Indices} (wire : IndexColumnWire width node bitmap data indices)
    {row : Nat} {index : Option Int} (indexAt : indices[row]? = some index) :
    IndexCellWire width bitmap data row index :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.index_column_cell_at wire indexAt

theorem expandCell_negative {base : Array (Option String)} {row : Nat} {index : Int}
    (negative : index < 0) : expandCell base row (some index) = .error (.negative row index) := by
  simp [expandCell, negative]

theorem expandCell_above {base : Array (Option String)} {row : Nat} {index : Int}
    (nonnegative : 0 ≤ index) (above : base.size ≤ index.toNat) :
    expandCell base row (some index) = .error (.outOfBounds row index.toNat base.size) := by
  simp [expandCell, nonnegative, Array.getElem?_eq_none above]

/-- Expansion is exact over signed indices and retains both kinds of null. -/
theorem expand_reference {α : Type} (base : List (Option α)) (indices : Indices) (row : Nat) :
    (expandFrom base.toArray row indices).toOption = referenceExpand base indices :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.expand_reference base indices row

theorem Internal.read_columns_first_failure {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Internal.Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {error : Error} (failed : Internal.readColumns body position bindings nodes descriptors = .error error) :
    FirstFieldFailure body position bindings nodes descriptors error :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.read_columns_first_failure failed

theorem Internal.decode_record_slice {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Internal.Binding bases)} {message : BatchMessage} {batch : Batch}
    (success : Internal.decodeRecord limits input start bindings message = .ok batch) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits ((bindings.map Internal.Binding.field).map layoutField) body.len ∧
      ColumnsWire bases body (bindings.map Internal.Binding.field) message.metadata.nodes message.metadata.buffers
        batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.decode_slice success

/-- The completed prefix follows the original frames and stops at the first
refusal or exact EOS, under the schema's width-dependent work charge. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.read_wire success

theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (Many.Internal.forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧ RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.batch_uses_schema wire member

/-- The selected field uses its schema width and the original consecutive
descriptors following the preceding fields' arities. -/
theorem ColumnsWire.field_at {bases : Many.Bases} {body : KBytes} {fields : List SignedMixedField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {index : Nat}
    {field : SignedMixedField} {node : FieldNode} {column : ObservedColumn}
    (fieldAt : fields[index]? = some field) (nodeAt : nodes[index]? = some node)
    (columnAt : batch[index]? = some column) :
    ColumnWire bases body field node ((descriptors.drop (bufferIndex fields index)).take (arity field)) column :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Signed.field_at wire fieldAt nodeAt columnAt

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed

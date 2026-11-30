module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer

/-- A live unsigned slot retains the complete original little-endian word,
including a set high bit, as a nonnegative mathematical integer. -/
theorem unsigned_slot {width : IndexWidth} {node : FieldNode} {bitmap data : KBytes} {indices : Signed.Indices}
    (wire : Signed.IndexColumnWireWith false width node bitmap data indices)
    {row : Nat} {index : Int} (selected : indices[row]? = some (some index)) :
    ∃ word, Body.validAt bitmap row = some true ∧
      data.readLE (width.bytes * row) width.bytes = some word ∧
      word < 2 * Signed.signBit width ∧ index = Int.ofNat word :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.unsigned_slot wire selected

theorem unsigned_above {base : Array (Option String)} {row word : Nat} (above : base.size ≤ word) :
    Signed.expandCell base row (some (Int.ofNat word)) = .error (.outOfBounds row word base.size) :=
  Signed.expandCell_above (Int.natCast_nonneg word) (by simpa using above)

/-- The trace is the checked prefix in original frame order, ending at
the first localized refusal or the exact end marker. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.read_wire success

theorem TraceWire.batch_uses_schema {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {batch : Batch} (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (Many.Internal.forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧ RecordWire input (offset + 8 + size) trace.fields trace.bases message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.batch_uses_schema wire member

/-- Each field uses its original consecutive buffer span and signedness.
Dictionary values expand against the base named by the schema ID. -/
theorem ColumnsWire.field_at {bases : Many.Bases} {body : KBytes} {fields : List IntegerMixedField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) {position : Nat}
    {field : IntegerMixedField} {node : FieldNode} {column : Signed.ObservedColumn}
    (fieldAt : fields[position]? = some field) (nodeAt : nodes[position]? = some node)
    (columnAt : batch[position]? = some column) :
    ColumnWire bases body field node ((descriptors.drop (bufferIndex fields position)).take (arity field)) column :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.field_at wire fieldAt nodeAt columnAt

theorem Internal.read_columns_first_failure {bases : Many.Bases} {body : KBytes} {position : Nat}
    {bindings : List (Internal.Binding bases)} {nodes : List FieldNode} {descriptors : List Buffer}
    {error : Error}
    (failed : Signed.Internal.readColumnsWith id body position bindings nodes descriptors = .error error) :
    FirstFieldFailure body position bindings nodes descriptors error :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.read_columns_first_failure failed

theorem Internal.decode_record_slice {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Internal.Binding bases)} {message : BatchMessage} {batch : Batch}
    (success : Internal.decodeRecord limits input start bindings message = .ok batch) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits ((bindings.map Internal.Binding.field).map (Signed.layoutField ∘ widthField)) body.len ∧
      ColumnsWire bases body (bindings.map Internal.Binding.field) message.metadata.nodes message.metadata.buffers
        batch := by
  simpa [List.map_map, Function.comp_def] using
    Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.decode_slice success

/-- A localized column or index error has a checked original body and
successful decodes for every preceding field of that record. -/
theorem Internal.decode_first_field_failure {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {bases : Many.Bases} {bindings : List (Internal.Binding bases)} {message : BatchMessage} {cause : Error}
    (fieldError : match cause with | .stream _ => False | _ => True)
    (failed : Internal.decodeRecord limits input start bindings message = .error cause) :
    ∃ body, readBody limits.ipc input start message.bodyLength = .ok body ∧
      message.metadata.Fits (bindings.map (Signed.layoutField ∘ widthField ∘ Internal.Binding.field)) body.len ∧
      FirstFieldFailure body 0 bindings message.metadata.nodes message.metadata.buffers cause :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Integer.decode_first_field_failure fieldError failed

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer

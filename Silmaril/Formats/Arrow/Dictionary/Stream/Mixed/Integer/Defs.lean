module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer

open Many.Internal (BasePass Cursor bindingWork forWidth readBases recordFrameWork schemaWork)

abbrev Limits := Many.Limits
abbrev Batch := Signed.Batch
abbrev Error := Signed.Error
abbrev Termination := Signed.Termination

structure Trace where
  fields : List IntegerMixedField
  bases : Many.Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

def dictionaryFields (fields : List IntegerMixedField) : List Field :=
  fields.filterMap IntegerMixedField.dictionary?

def widthField : IntegerMixedField → SignedMixedField
  | .plain field => .plain field
  | .dictionary field index => .dictionary field index.width

def isSigned : IntegerMixedField → Bool
  | .plain _ => true
  | .dictionary _ index => index.signed

def arity (field : IntegerMixedField) : Nat := Signed.arity (widthField field)

def bufferIndex (fields : List IntegerMixedField) (position : Nat) : Nat :=
  Signed.bufferIndex (fields.map widthField) position

def rowWork (fields : List IntegerMixedField) : Nat := Signed.rowWork (fields.map widthField)

def ColumnWire (bases : Many.Bases) (body : KBytes) (field : IntegerMixedField)
    (node : FieldNode) (descriptors : List Buffer) (observed : Signed.ObservedColumn) : Prop :=
  Signed.ColumnWireWith (isSigned field) bases body (widthField field) node descriptors observed

inductive ColumnsWire (bases : Many.Bases) (body : KBytes) :
    List IntegerMixedField → List FieldNode → List Buffer → Batch → Prop
  | nil : ColumnsWire bases body [] [] [] []
  | cons {field fields node nodes descriptors observed columns}
      (column : ColumnWire bases body field node (descriptors.take (arity field)) observed)
      (rest : ColumnsWire bases body fields nodes (descriptors.drop (arity field)) columns) :
      ColumnsWire bases body (field :: fields) (node :: nodes) descriptors (observed :: columns)

def RecordWire (input : KBytes) (start : Nat) (fields : List IntegerMixedField) (bases : Many.Bases)
    (message : BatchMessage) (batch : Batch) : Prop :=
  ∃ body, body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits (fields.map (Signed.layoutField ∘ widthField)) body.len ∧
    ColumnsWire bases body fields message.metadata.nodes message.metadata.buffers batch

namespace Internal

abbrev Binding (bases : Many.Bases) := Signed.Internal.Binding bases × Bool

def Binding.field {bases : Many.Bases} (binding : Binding bases) : IntegerMixedField :=
  match binding.1.field with
  | .plain field => .plain field
  | .dictionary field width => .dictionary field ⟨width, binding.2⟩

def bindField (bases : Many.Bases) (field : IntegerMixedField) :
    Except Many.Error {binding : Binding bases // binding.field = field} :=
  match field with
  | .plain field => .ok ⟨(.plain field, true), rfl⟩
  | .dictionary field index => do
    let physical ← Signed.Internal.bindField bases (.dictionary field index.width)
    return ⟨(physical.val, index.signed), by simp [Binding.field, physical.property]⟩

def bindFields (bases : Many.Bases) : (fields : List IntegerMixedField) →
    Except Many.Error {bindings : List (Binding bases) // bindings.map Binding.field = fields}
  | [] => .ok ⟨[], rfl⟩
  | field :: fields => do
    let binding ← bindField bases field
    let rest ← bindFields bases fields
    return ⟨binding.val :: rest.val, by simp [binding.property, rest.property]⟩

def prepare (fields : List IntegerMixedField) (bases : Many.Bases) (cursor : Cursor) (entriesUsed : Nat) :
    Except Many.Error ({bindings : List (Binding bases) // bindings.map Binding.field = fields} × Cursor) := do
  let work := bindingWork fields.length entriesUsed
  if work > cursor.work then throw .workLimit
  return (← bindFields bases fields, { cursor with work := cursor.work - work })

def decodeRecord (limits : Stream.Limits) (input : KBytes) (start : Nat) {bases : Many.Bases}
    (bindings : List (Binding bases)) (message : BatchMessage) : Except Error Batch :=
  Signed.Internal.decodeRecordWith limits input start
    (bindings.map (Signed.layoutField ∘ widthField ∘ Binding.field))
    (fun body => Signed.Internal.readColumnsWith id body 0 bindings) message

def nextRecord (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) :=
  Signed.Internal.nextRecordWith limits input bases (fun start => decodeRecord limits input start bindings)

def afterBases (limits : Limits) (input : KBytes) (fields : List IntegerMixedField) (pass : BasePass) :
    List Batch × Termination :=
  match pass.failure with
  | some cause => ([], Signed.Internal.fail pass.cursor (.stream cause))
  | none =>
    match prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => ([], Signed.Internal.fail pass.cursor (.stream cause))
    | .ok (bindings, next) =>
      Signed.Internal.readRecordsWith input (nextRecord (forWidth limits fields.length) input bindings.val
        (rowWork fields)) limits.stream.ipc.batches limits.stream.totalRows next

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List IntegerMixedField) (cursor : Cursor) : Trace :=
  let dictionaries := dictionaryFields fields
  let pass := readBases (forWidth limits fields.length) input dictionaries dictionaries.length
    limits.stream.entries cursor []
  let (batches, stop) := afterBases limits input fields pass
  ⟨fields, pass.seen.reverse, batches, stop⟩

end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Internal (Binding)

/-- A field failure follows the successfully decoded earlier fields in the
same frame. An unmatched node or buffer is localized to that position. -/
inductive FirstFieldFailure {bases : Many.Bases} (body : KBytes) :
    Nat → List (Binding bases) → List FieldNode → List Buffer → Error → Prop
  | here {position binding bindings node nodes descriptors error}
      (failed : Signed.Internal.readFieldWith binding.2 body position node
        (descriptors.take (arity binding.field)) binding.1 = .error error) :
      FirstFieldFailure body position (binding :: bindings) (node :: nodes) descriptors error
  | later {position binding bindings node nodes descriptors observed error}
      (accepted : ColumnWire bases body binding.field node (descriptors.take (arity binding.field)) observed)
      (rest : FirstFieldFailure body (position + 1) bindings nodes (descriptors.drop (arity binding.field)) error) :
      FirstFieldFailure body position (binding :: bindings) (node :: nodes) descriptors error
  | missingNode {position binding bindings descriptors} :
      FirstFieldFailure body position (binding :: bindings) [] descriptors (.column position (.malformed .batchLayout))
  | extraNode {position node nodes descriptors} :
      FirstFieldFailure body position [] (node :: nodes) descriptors (.column position (.malformed .batchLayout))
  | extraBuffer {position buffer buffers} :
      FirstFieldFailure body position [] [] (buffer :: buffers) (.column position (.malformed .batchLayout))

/-- Read flat V5 streams with per-field signed or unsigned dictionary
indices. One full Utf8 base per ID precedes records, and EOS is exact. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith readIntegerMixedFields dictionaryFields limits input
  return Internal.readAfterSchema limits input fields cursor

open Signed.Internal (RecordStep fail finish)

def RecordStepWire (limits : Stream.Limits) (input : KBytes) (fields : List IntegerMixedField)
    (bases : Many.Bases) (perRow : Nat) (cursor : Cursor) (rows : Nat) (accepted : RecordStep) : Prop :=
  ∃ size message, MessageWire limits input cursor.offset size message ∧ message.kind = .record ∧
    RecordWire input (cursor.offset + 8 + size) fields bases message accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    recordFrameWork limits.ipc.fields + perRow * message.metadata.rowCount ≤ cursor.work ∧
    accepted.next = cursor.advance size message.bodyLength
      (recordFrameWork limits.ipc.fields + perRow * message.metadata.rowCount)

inductive RecordsWire (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) (perRow : Nat) : Nat → Nat → Cursor → List Batch → Termination → Prop
  | failed {fuel rows cursor cause}
      (failure : Internal.nextRecord limits input bindings perRow fuel rows cursor = .error cause) :
      RecordsWire limits input bindings perRow fuel rows cursor [] (fail cursor cause)
  | marker {fuel rows cursor} (wire : EnvelopeWire limits.ipc input.toList cursor.offset .eos) :
      RecordsWire limits input bindings perRow fuel rows cursor [] (finish input cursor)
  | record {fuel rows cursor accepted batches stop}
      (original : RecordStepWire limits input (bindings.map Binding.field) bases perRow cursor rows accepted)
      (rest : RecordsWire limits input bindings perRow fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits input bindings perRow (fuel + 1) rows cursor (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List IntegerMixedField)
    (pass : BasePass) (batches : List Batch) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = fail pass.cursor (.stream cause)
  | none =>
    match Internal.prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = fail pass.cursor (.stream cause)
    | .ok (bindings, next) =>
      RecordsWire (forWidth limits fields.length) input bindings.val (rowWork fields) limits.stream.ipc.batches
        limits.stream.totalRows next batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readIntegerMixedFields limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.work ∧
    Many.BasesWire (forWidth limits trace.fields.length) input (dictionaryFields trace.fields)
      (dictionaryFields trace.fields).length limits.stream.entries
      ⟨0, 8 + size, limits.work - schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer

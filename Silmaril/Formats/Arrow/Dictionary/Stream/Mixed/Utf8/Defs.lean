module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8

abbrev Limits := Many.Limits

inductive ObservedColumn where
  | plain (values : Column)
  | dictionary (batch : Stream.Batch)
  deriving DecidableEq, Repr

abbrev Batch := List ObservedColumn

inductive Error where
  | stream (cause : Many.Error)
  | column (field : Nat) (cause : Arrow.Error)
  | index (field : Nat) (id : Int) (cause : Stream.Error)
  deriving DecidableEq, Repr

/-- Failures retain the post-Schema frame ordinal and absolute frame offset.
Column and index errors also identify the zero-based schema position. -/
inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List MixedFlatField
  bases : Many.Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

def dictionaryFields (fields : List MixedFlatField) : List Field :=
  fields.filterMap MixedFlatField.dictionary?

def arity (field : MixedFlatField) : Nat := field.physical.type.bufferCount

def bufferIndex : List MixedFlatField → Nat → Nat
  | field :: rest, index + 1 => arity field + bufferIndex rest index
  | _, _ => 0

def ColumnWire (bases : Many.Bases) (field : MixedFlatField) (node : FieldNode)
    (buffers : Body.ColumnBuffers) (observed : ObservedColumn) : Prop :=
  match field, observed with
  | .plain _, .plain values => Body.ColumnWire node buffers values
  | .dictionary field, .dictionary batch =>
    ∃ physical base, Body.ColumnWire node buffers physical ∧ batch.indices = physical.map int32? ∧
      bases.lookup field.id = some base ∧ referenceExpand base batch.indices = some batch.values
  | _, _ => False

/-- A field consumes one node and exactly its schema's consecutive buffers.
The list ends only when the nodes, buffers and columns are all exhausted. -/
inductive ColumnsWire (bases : Many.Bases) (body : KBytes) :
    List MixedFlatField → List FieldNode → List Buffer → Batch → Prop
  | nil : ColumnsWire bases body [] [] [] []
  | cons {field fields node nodes descriptors buffers observed columns}
      (span : Body.nextColumn body field.physical.type (descriptors.take (arity field)) = some (buffers, []))
      (column : ColumnWire bases field node buffers observed)
      (rest : ColumnsWire bases body fields nodes (descriptors.drop (arity field)) columns) :
      ColumnsWire bases body (field :: fields) (node :: nodes) descriptors (observed :: columns)

def RecordWire (input : KBytes) (start : Nat) (fields : List MixedFlatField) (bases : Many.Bases)
    (message : BatchMessage) (batch : Batch) : Prop :=
  ∃ body, body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits (fields.map MixedFlatField.physical) body.len ∧
    ColumnsWire bases body fields message.metadata.nodes message.metadata.buffers batch

namespace Internal

open Many.Internal (BasePass Cursor bindingWork forWidth nextRecordFrame readBases recordFrameWork)

def Cursor.fail (cursor : Cursor) (cause : Error) : Termination :=
  .failed cursor.ordinal cursor.offset cause

def finish (input : KBytes) (cursor : Cursor) : Termination :=
  if cursor.offset + 8 = input.len then .eos cursor.offset
  else Cursor.fail cursor (.stream (.frame .trailingBytes))

inductive Binding (bases : Many.Bases) where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (entries : Array (Option String))
      (lookup : bases.lookup field.id = some entries.toList)

def Binding.field {bases : Many.Bases} : Binding bases → MixedFlatField
  | .plain field => .plain field
  | .dictionary field .. => .dictionary field

def bindField (bases : Many.Bases) (field : MixedFlatField) :
    Except Many.Error {binding : Binding bases // binding.field = field} :=
  match field with
  | .plain field => .ok ⟨.plain field, rfl⟩
  | .dictionary field =>
    match found : bases.lookup field.id with
    | none => .error (.missingBase field.id)
    | some cells => .ok ⟨.dictionary field cells.toArray (by simpa only [List.toList_toArray] using found), rfl⟩

def bindFields (bases : Many.Bases) : (fields : List MixedFlatField) →
    Except Many.Error {bindings : List (Binding bases) // bindings.map Binding.field = fields}
  | [] => .ok ⟨[], rfl⟩
  | field :: fields => do
    let binding ← bindField bases field
    let rest ← bindFields bases fields
    return ⟨binding.val :: rest.val, by simp [binding.property, rest.property]⟩

def prepare (fields : List MixedFlatField) (bases : Many.Bases) (cursor : Cursor) (entriesUsed : Nat) :
    Except Many.Error ({bindings : List (Binding bases) // bindings.map Binding.field = fields} × Cursor) := do
  let work := bindingWork fields.length entriesUsed
  if work > cursor.work then throw .workLimit
  return (← bindFields bases fields, { cursor with work := cursor.work - work })

def route {bases : Many.Bases} (binding : Binding bases) (position : Nat) (physical : Column) :
    Except Error ObservedColumn :=
  match binding with
  | .plain _ => .ok (.plain physical)
  | .dictionary field entries _ => do
    let indices := physical.map int32?
    let values ← (Stream.Internal.expandFrom entries indices 0).mapError (.index position field.id)
    return .dictionary ⟨indices, values⟩

def readColumns {bases : Many.Bases} (body : KBytes) :
    Nat → List (Binding bases) → List FieldNode → List Buffer → Except Error Batch
  | _, [], [], [] => .ok []
  | position, binding :: bindings, node :: nodes, descriptors => do
    let field := binding.field
    let count := arity field
    let some (buffers, []) := Body.nextColumn body field.physical.type (descriptors.take count)
      | throw (.column position (.malformed .batchLayout))
    let physical ← (Body.readColumn node buffers).mapError (.column position)
    let column ← route binding position physical
    let columns ← readColumns body (position + 1) bindings nodes (descriptors.drop count)
    return column :: columns
  | position, _, _, _ => .error (.column position (.malformed .batchLayout))

def decodeRecord (limits : Stream.Limits) (input : KBytes) (start : Nat) {bases : Many.Bases}
    (bindings : List (Binding bases)) (message : BatchMessage) : Except Error Batch := do
  let body ← (readBody limits.ipc input start message.bodyLength).mapError (.stream ∘ .frame ∘ .body)
  let fields := bindings.map fun binding => binding.field.physical
  let frame ← (validateBatch fields message.metadata body).mapError (.stream ∘ .frame ∘ .body)
  readColumns body 0 bindings frame.metadata.nodes frame.metadata.buffers

structure RecordStep where
  batch : Batch
  rows : Nat
  next : Cursor

def nextRecord (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) (fuel rows : Nat) (cursor : Cursor) :
    Except Error (Option RecordStep) := do
  let some (size, message) ← (nextRecordFrame limits input bases fuel cursor).mapError .stream
    | return none
  let count := message.metadata.rowCount
  let width := limits.ipc.fields
  let work := recordFrameWork width + width * count
  if count > rows then throw (.stream (.frame .rowLimit))
  if work > cursor.work then throw (.stream .workLimit)
  let batch ← decodeRecord limits input (cursor.offset + 8 + size) bindings message
  return some ⟨batch, rows - count, cursor.advance size message.bodyLength work⟩

def readRecords (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) : Nat → Nat → Cursor → List Batch × Termination
  | fuel, rows, cursor =>
    match nextRecord limits input bindings fuel rows cursor with
    | .error cause => ([], Cursor.fail cursor cause)
    | .ok none => ([], finish input cursor)
    | .ok (some accepted) =>
      match fuel with
      | 0 => ([], Cursor.fail cursor (.stream (.frame .batchLimit)))
      | more + 1 =>
        let (batches, stop) := readRecords limits input bindings more accepted.rows accepted.next
        (accepted.batch :: batches, stop)

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedFlatField) (pass : BasePass) :
    List Batch × Termination :=
  match pass.failure with
  | some cause => ([], Cursor.fail pass.cursor (.stream cause))
  | none =>
    match prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => ([], Cursor.fail pass.cursor (.stream cause))
    | .ok (bindings, next) =>
      readRecords (forWidth limits fields.length) input bindings.val
        limits.stream.ipc.batches limits.stream.totalRows next

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List MixedFlatField) (cursor : Cursor) : Trace :=
  let dictionaries := dictionaryFields fields
  let pass := readBases (forWidth limits fields.length) input dictionaries dictionaries.length
    limits.stream.entries cursor []
  let (batches, stop) := afterBases limits input fields pass
  ⟨fields, pass.seen.reverse, batches, stop⟩

end Internal

/-- Read mixed flat value and dictionary fields, full bases, and records
through exact EOS. A failed frame retains the completed prefix. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith readMixedFlatFields dictionaryFields limits input
  return Internal.readAfterSchema limits input fields cursor

open Many.Internal (BasePass Cursor forWidth recordFrameWork schemaWork)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Internal (Binding RecordStep)

def RecordStepWire (limits : Stream.Limits) (input : KBytes) (fields : List MixedFlatField)
    (bases : Many.Bases) (cursor : Cursor) (rows : Nat) (accepted : RecordStep) : Prop :=
  ∃ size message, MessageWire limits input cursor.offset size message ∧ message.kind = .record ∧
    RecordWire input (cursor.offset + 8 + size) fields bases message accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    recordFrameWork limits.ipc.fields + limits.ipc.fields * message.metadata.rowCount ≤ cursor.work ∧
    accepted.next = cursor.advance size message.bodyLength
      (recordFrameWork limits.ipc.fields + limits.ipc.fields * message.metadata.rowCount)

inductive RecordsWire (limits : Stream.Limits) (input : KBytes) {bases : Many.Bases}
    (bindings : List (Binding bases)) : Nat → Nat → Cursor → List Batch → Termination → Prop
  | failed {fuel rows cursor cause}
      (failure : Internal.nextRecord limits input bindings fuel rows cursor = .error cause) :
      RecordsWire limits input bindings fuel rows cursor [] (Internal.Cursor.fail cursor cause)
  | marker {fuel rows cursor} (wire : EnvelopeWire limits.ipc input.toList cursor.offset .eos) :
      RecordsWire limits input bindings fuel rows cursor [] (Internal.finish input cursor)
  | record {fuel rows cursor accepted batches stop}
      (original : RecordStepWire limits input (bindings.map Binding.field) bases cursor rows accepted)
      (rest : RecordsWire limits input bindings fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits input bindings (fuel + 1) rows cursor (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedFlatField)
    (pass : BasePass) (batches : List Batch) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = Internal.Cursor.fail pass.cursor (.stream cause)
  | none =>
    match Internal.prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = Internal.Cursor.fail pass.cursor (.stream cause)
    | .ok (bindings, next) =>
      RecordsWire (forWidth limits fields.length) input bindings.val limits.stream.ipc.batches
        limits.stream.totalRows next batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readMixedFlatFields limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.work ∧
    Many.BasesWire (forWidth limits trace.fields.length) input (dictionaryFields trace.fields)
      (dictionaryFields trace.fields).length limits.stream.entries
      ⟨0, 8 + size, limits.work - schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8

module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed

abbrev Limits := Many.Limits

inductive ObservedColumn where
  | int32 (values : List (Option Int32))
  | dictionary (batch : Stream.Batch)
  deriving DecidableEq, Repr

abbrev Batch := List ObservedColumn

structure Trace where
  fields : List MixedField
  bases : Many.Bases
  batches : List Batch
  termination : Many.Termination
  deriving DecidableEq, Repr

def dictionaryFields (fields : List MixedField) : List Field :=
  fields.filterMap MixedField.dictionary?

/-- Reify every physical Int32 column, retaining its exact null slots.
Dictionary indices additionally expand against the declared schema ID. -/
def Routed (bases : Many.Bases) : List MixedField → List Column → Batch → Prop
  | [], [], [] => True
  | .int32 .. :: fields, column :: columns, .int32 values :: batch =>
    column = values.map (Option.map Value.int32) ∧ Routed bases fields columns batch
  | .dictionary field :: fields, column :: columns, .dictionary decoded :: batch =>
    ∃ values, bases.lookup field.id = some values ∧
      column = decoded.indices.map (Option.map Value.int32) ∧
      referenceExpand values decoded.indices = some decoded.values ∧ Routed bases fields columns batch
  | _, _, _ => False

def RecordWire (input : KBytes) (start : Nat) (fields : List MixedField) (bases : Many.Bases)
    (message : BatchMessage) (batch : Batch) : Prop :=
  ∃ body columns,
    body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits (fields.map MixedField.physical) body.len ∧
    Body.ColumnsWire body (fields.map MixedField.physical) message.metadata.nodes
      message.metadata.buffers columns ∧ Routed bases fields columns batch

namespace Internal

open Many.Internal (BasePass Cursor bindingWork finish forWidth nextRecordFrame readBases
  readPhysicalColumns recordFrameWork schemaWork)

inductive Binding where
  | int32
  | dictionary (id : Int) (values : Array (Option String))

def BindingsMatch (bases : Many.Bases) : List MixedField → List Binding → Prop
  | [], [] => True
  | .int32 .. :: fields, .int32 :: bindings => BindingsMatch bases fields bindings
  | .dictionary field :: fields, .dictionary id values :: bindings =>
    id = field.id ∧ bases.lookup field.id = some values.toList ∧ BindingsMatch bases fields bindings
  | _, _ => False

def openSchemaAs {α β : Type} (parse : Arrow.Limits → KBytes → Except Arrow.Error α)
    (fieldsOf : α → List β) (dictionaries : List β → List Field) (limits : Limits) (input : KBytes) :
    Except Many.OpenError (α × Cursor) :=
  if limits.work = 0 then .error .workLimit
  else do
    let (size, schema) ← (Stream.Internal.openWith parse limits.stream input).mapError .frame
    let fields := fieldsOf schema
    if schemaWork fields.length > limits.work then .error .workLimit
    else if ((dictionaries fields).map (·.id)).Nodup then
      .ok (schema, ⟨0, 8 + size, limits.work - schemaWork fields.length⟩)
    else .error .duplicateId

def openSchemaWith {α : Type} (parse : Arrow.Limits → KBytes → Except Arrow.Error (List α))
    (dictionaries : List α → List Field) (limits : Limits) (input : KBytes) :
    Except Many.OpenError (List α × Cursor) :=
  openSchemaAs parse id dictionaries limits input

def openSchema (limits : Limits) (input : KBytes) : Except Many.OpenError (List MixedField × Cursor) :=
  openSchemaWith readMixedFields dictionaryFields limits input

def bindFields (bases : Many.Bases) : List MixedField → Except Many.Error (List Binding)
  | [] => .ok []
  | .int32 .. :: rest => (bindFields bases rest).map (.int32 :: ·)
  | .dictionary field :: rest => do
    let some values := bases.lookup field.id | throw (.missingBase field.id)
    return .dictionary field.id values.toArray :: (← bindFields bases rest)

def prepare (fields : List MixedField) (bases : Many.Bases) (cursor : Cursor) (entriesUsed : Nat) :
    Except Many.Error (List Binding × Cursor) := do
  let work := bindingWork fields.length entriesUsed
  if work > cursor.work then throw .workLimit
  return (← bindFields bases fields, { cursor with work := cursor.work - work })

def routeColumn (column : Column) : Binding → Except Many.Error ObservedColumn
  | .int32 => .ok (.int32 (column.map int32?))
  | .dictionary id values => do
    let indices := column.map int32?
    let decoded ← (Stream.Internal.expandFrom values indices 0).mapError (.recordColumn id)
    return .dictionary ⟨indices, decoded⟩

def routeColumns : List Binding → List Column → Except Many.Error Batch
  | [], [] => .ok []
  | binding :: bindings, column :: columns => do
    return (← routeColumn column binding) :: (← routeColumns bindings columns)
  | _, _ => .error (.frame (.body (.malformed .batchLayout)))

structure RecordStep where
  batch : Batch
  rows : Nat
  next : Cursor

def nextRecord (limits : Stream.Limits) (input : KBytes) (physical : List Arrow.Field)
    (bases : Many.Bases) (bindings : List Binding) (fuel rows : Nat) (cursor : Cursor) :
    Except Many.Error (Option RecordStep) := do
  let some (size, message) ← nextRecordFrame limits input bases fuel cursor | return none
  let count := message.metadata.rowCount
  let width := limits.ipc.fields
  let work := recordFrameWork width + width * count
  if count > rows then throw (.frame .rowLimit)
  if work > cursor.work then throw .workLimit
  let columns ← readPhysicalColumns limits input (cursor.offset + 8 + size) physical message
  let batch ← routeColumns bindings columns
  return some ⟨batch, rows - count, cursor.advance size message.bodyLength work⟩

def readRecords (limits : Stream.Limits) (input : KBytes) (physical : List Arrow.Field)
    (bases : Many.Bases) (bindings : List Binding) : Nat → Nat → Cursor → List Batch × Many.Termination
  | fuel, rows, cursor =>
    match nextRecord limits input physical bases bindings fuel rows cursor with
    | .error cause => ([], cursor.fail cause)
    | .ok none => ([], finish input cursor)
    | .ok (some accepted) =>
      match fuel with
      | 0 => ([], cursor.fail (.frame .batchLimit))
      | more + 1 =>
        let (batches, stop) := readRecords limits input physical bases bindings more accepted.rows accepted.next
        (accepted.batch :: batches, stop)

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedField) (pass : BasePass) :
    List Batch × Many.Termination :=
  match pass.failure with
  | some cause => ([], pass.cursor.fail cause)
  | none =>
    let bases := pass.seen.reverse
    match prepare fields bases pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => ([], pass.cursor.fail cause)
    | .ok (bindings, next) =>
      readRecords (forWidth limits fields.length) input (fields.map MixedField.physical) bases bindings
        limits.stream.ipc.batches limits.stream.totalRows next

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List MixedField) (cursor : Cursor) : Trace :=
  let dictionaries := dictionaryFields fields
  let pass := readBases (forWidth limits fields.length) input dictionaries dictionaries.length
    limits.stream.entries cursor []
  let (batches, stop) := afterBases limits input fields pass
  ⟨fields, pass.seen.reverse, batches, stop⟩

end Internal

/-- Read the mixed schema, all its full dictionary bases in any arrival
order, and then records through exact EOS. Retain the completed prefix. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Internal.openSchema limits input
  return Internal.readAfterSchema limits input fields cursor

open Many.Internal (BasePass Cursor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Internal (Binding RecordStep)

structure RecordStepWire (limits : Stream.Limits) (input : KBytes)
    (fields : List MixedField) (bases : Many.Bases) (cursor : Cursor) (rows : Nat)
    (accepted : RecordStep) : Prop where
  frame : ∃ size message,
    MessageWire limits input cursor.offset size message ∧ message.kind = .record ∧
    RecordWire input (cursor.offset + 8 + size) fields bases message accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    Many.Internal.recordFrameWork limits.ipc.fields + limits.ipc.fields * message.metadata.rowCount ≤
      cursor.work ∧
    accepted.next = cursor.advance size message.bodyLength
      (Many.Internal.recordFrameWork limits.ipc.fields + limits.ipc.fields * message.metadata.rowCount)

inductive RecordsWire (limits : Stream.Limits) (input : KBytes) (fields : List MixedField)
    (bases : Many.Bases) (bindings : List Binding) : Nat → Nat → Cursor → List Batch → Many.Termination → Prop
  | failed {fuel rows cursor cause}
      (failure : Internal.nextRecord limits input (fields.map MixedField.physical) bases bindings fuel rows cursor =
        .error cause) :
      RecordsWire limits input fields bases bindings fuel rows cursor [] (cursor.fail cause)
  | marker {fuel rows cursor} (wire : EnvelopeWire limits.ipc input.toList cursor.offset .eos) :
      RecordsWire limits input fields bases bindings fuel rows cursor [] (Many.Internal.finish input cursor)
  | record {fuel rows cursor accepted batches stop}
      (original : RecordStepWire limits input fields bases cursor rows accepted)
      (rest : RecordsWire limits input fields bases bindings fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits input fields bases bindings (fuel + 1) rows cursor (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedField)
    (pass : BasePass) (batches : List Batch) (stop : Many.Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = pass.cursor.fail cause
  | none =>
    let bases := pass.seen.reverse
    match Internal.prepare fields bases pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = pass.cursor.fail cause
    | .ok (bindings, next) =>
      Internal.BindingsMatch bases fields bindings ∧
      RecordsWire (Many.Internal.forWidth limits fields.length) input fields bases bindings
        limits.stream.ipc.batches limits.stream.totalRows next batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readMixedFields limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    Many.Internal.schemaWork trace.fields.length ≤ limits.work ∧
    Many.BasesWire (Many.Internal.forWidth limits trace.fields.length) input (dictionaryFields trace.fields)
      (dictionaryFields trace.fields).length limits.stream.entries
      ⟨0, 8 + size, limits.work - Many.Internal.schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧ AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed

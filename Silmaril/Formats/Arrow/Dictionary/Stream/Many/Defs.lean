module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many

structure Limits where
  stream : Stream.Limits := {}
  work : Nat := 8 * 1024 * 1024
  deriving Repr

abbrev Bases := List (Int × DictionaryValues)
abbrev Batch := List Stream.Batch

inductive OpenError where
  | frame (cause : Stream.OpenError)
  | workLimit
  | duplicateId
  deriving DecidableEq, Repr

inductive Error where
  | frame (cause : Stream.Error)
  | unknownId (id : Int)
  | duplicateBase (id : Int)
  | missingBases (count : Nat)
  | missingBase (id : Int)
  | recordColumn (id : Int) (cause : Stream.Error)
  | workLimit
  deriving DecidableEq, Repr

/-- Ordinals count complete post-Schema frames and byte offsets are absolute. -/
inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List Field
  bases : Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

namespace Internal

open Stream.Internal (expandFrom indexField openWith readColumn readNext valueField)

structure Cursor where
  ordinal : Nat
  offset : Nat
  work : Nat

def Cursor.advance (cursor : Cursor) (metadata body work : Nat) : Cursor :=
  ⟨cursor.ordinal + 1, cursor.offset + 8 + metadata + body, cursor.work - work⟩

def Cursor.fail (cursor : Cursor) (cause : Error) : Termination :=
  .failed cursor.ordinal cursor.offset cause

def schemaWork (width : Nat) : Nat := 1 + width + width * width
def baseFrameWork (width : Nat) : Nat := 1 + 6 * width
def bindingWork (width entries : Nat) : Nat := width + width * width + entries
def recordFrameWork (width : Nat) : Nat := 1 + 5 * width

/-- Bound each post-Schema metadata vector by the actual width, even if the
caller configured a larger maximum. Dictionary payloads are single-column. -/
def forWidth (limits : Limits) (width : Nat) : Stream.Limits :=
  { limits.stream with ipc.fields := width }

def openSchema (limits : Limits) (input : KBytes) :
    Except OpenError (List Field × Cursor) :=
  if limits.work = 0 then .error .workLimit
  else do
    let (size, fields) ← (openWith readDictionaryFields limits.stream input).mapError .frame
    if schemaWork fields.length > limits.work then .error .workLimit
    else if (fields.map (·.id)).Nodup then
      .ok (fields, ⟨0, 8 + size, limits.work - schemaWork fields.length⟩)
    else .error .duplicateId

structure BaseStep (α : Type := DictionaryValues) (σ : Type := Cursor) where
  id : Int
  values : α
  entries : Nat
  next : σ

def readBaseBodyWith {α : Type} (limits : Stream.Limits) (cursor : Cursor)
    (entries size : Nat) (message : BatchMessage) (id : Int) (delta : Bool)
    (decode : Nat → Except Stream.Error α) : Except Error (BaseStep α) :=
  let count := message.metadata.rowCount
  let work := baseFrameWork limits.ipc.fields + count
  if delta then .error (.frame .delta)
  else if count > entries then .error (.frame .entryLimit)
  else if work > cursor.work then .error .workLimit
  else do
    let values ← (decode (cursor.offset + 8 + size)).mapError .frame
    return ⟨id, values, entries - count, cursor.advance size message.bodyLength work⟩

def readBaseBody (limits : Stream.Limits) (input : KBytes) (cursor : Cursor)
    (entries size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) : Except Error BaseStep :=
  readBaseBodyWith limits cursor entries size message id delta fun offset =>
    (readColumn limits input offset message valueField).map (·.map utf8?)

def nextBaseWith {α β γ : Type} (limits : Stream.Limits) (input : KBytes) (fields : List α)
    (fieldId : α → Int) (seen : List (Int × β)) (missing : Nat) (cursor : Cursor)
    (readBase : α → Nat → BatchMessage → Int → Bool → Except Error γ)
    (readFrame : Nat → Except Stream.Error (Option (Nat × BatchMessage)) := readNext limits input) :
    Except Error γ :=
  if baseFrameWork limits.ipc.fields > cursor.work then .error .workLimit
  else do
    let some (size, message) ← (readFrame cursor.offset).mapError .frame
      | throw (.missingBases missing)
    let .dictionary id delta := message.kind | throw (.missingBases missing)
    let some field := fields.find? (fun field => fieldId field == id) | throw (.unknownId id)
    if (seen.lookup id).isSome then .error (if delta then .frame .delta else .duplicateBase id)
    else readBase field size message id delta

def nextBase (limits : Stream.Limits) (input : KBytes) (fields : List Field) (seen : Bases)
    (missing entries : Nat) (cursor : Cursor) : Except Error BaseStep :=
  nextBaseWith limits input fields (·.id) seen missing cursor fun _ =>
    readBaseBody limits input cursor entries

structure BasePass (α : Type := DictionaryValues) (σ : Type := Cursor) (ε : Type := Error) where
  seen : List (Int × α)
  cursor : σ
  entries : Nat
  failure : Option ε

def readBasesWith {α σ ε : Type}
    (next : List (Int × α) → Nat → Nat → σ → Except ε (BaseStep α σ)) :
    Nat → Nat → σ → List (Int × α) → BasePass α σ ε
  | 0, entries, cursor, seen => ⟨seen, cursor, entries, none⟩
  | more + 1, entries, cursor, seen =>
    match next seen (more + 1) entries cursor with
    | .error cause => ⟨seen, cursor, entries, some cause⟩
    | .ok accepted => readBasesWith next more accepted.entries accepted.next
        ((accepted.id, accepted.values) :: seen)

def readBases (limits : Stream.Limits) (input : KBytes) (fields : List Field) :=
  readBasesWith (nextBase limits input fields)

abbrev Bindings := List (Field × Array (Option String))

def bindFields (bases : Bases) : List Field → Except Error Bindings
  | [] => .ok []
  | field :: fields => do
    let some values := bases.lookup field.id | throw (.missingBase field.id)
    let rest ← bindFields bases fields
    return (field, values.toArray) :: rest

def expandColumns : Bindings → List Column → Except Error Batch
  | [], [] => .ok []
  | (field, values) :: bindings, column :: columns => do
    let indices := column.map int32?
    let decoded ← (expandFrom values indices 0).mapError (.recordColumn field.id)
    let rest ← expandColumns bindings columns
    return ⟨indices, decoded⟩ :: rest
  | _, _ => .error (.frame (.body (.malformed .batchLayout)))

def readPhysicalColumns (limits : Stream.Limits) (input : KBytes) (start : Nat)
    (physical : List Arrow.Field) (message : BatchMessage) : Except Error (List Column) := do
  let body ← (readBody limits.ipc input start message.bodyLength).mapError (.frame ∘ .body)
  let frame ← (validateBatch physical message.metadata body).mapError (.frame ∘ .body)
  (Body.readColumns body physical frame.metadata.nodes frame.metadata.buffers).mapError (.frame ∘ .column)

def readColumns (limits : Stream.Limits) (input : KBytes) (start : Nat)
    (fields : List Field) (message : BatchMessage) : Except Error (List Column) :=
  readPhysicalColumns limits input start (fields.map indexField) message

def decodeRecord (limits : Stream.Limits) (input : KBytes) (start : Nat)
    (fields : List Field) (bindings : Bindings) (message : BatchMessage) : Except Error Batch := do
  let columns ← readColumns limits input start fields message
  expandColumns bindings columns

structure RecordStep where
  batch : Batch
  rows : Nat
  next : Cursor

def readRecordBody (limits : Stream.Limits) (input : KBytes) (fields : List Field)
    (bindings : Bindings) (cursor : Cursor) (rows size : Nat) (message : BatchMessage) :
    Except Error (Option RecordStep) :=
  let count := message.metadata.rowCount
  let width := limits.ipc.fields
  let work := recordFrameWork width + width * count
  if count > rows then .error (.frame .rowLimit)
  else if work > cursor.work then .error .workLimit
  else do
    let batch ← decodeRecord limits input (cursor.offset + 8 + size) fields bindings message
    return some ⟨batch, rows - count, cursor.advance size message.bodyLength work⟩

def nextRecordFrame {α : Type} (limits : Stream.Limits) (input : KBytes) (bases : List (Int × α))
    (fuel : Nat) (cursor : Cursor)
    (readFrame : Nat → Except Stream.Error (Option (Nat × BatchMessage)) := readNext limits input) :
    Except Error (Option (Nat × BatchMessage)) :=
  if recordFrameWork limits.ipc.fields > cursor.work then .error .workLimit
  else do
    match ← (readFrame cursor.offset).mapError .frame with
    | none => return none
    | some (size, message) =>
      match message.kind with
      | .dictionary id delta =>
        if !(bases.lookup id).isSome then .error (.unknownId id)
        else if delta then .error (.frame .delta)
        else .error (.duplicateBase id)
      | .record =>
        if fuel = 0 then .error (.frame .batchLimit)
        else return some (size, message)

def nextRecord (limits : Stream.Limits) (input : KBytes) (fields : List Field)
    (bases : Bases) (bindings : Bindings) (fuel rows : Nat) (cursor : Cursor) :
    Except Error (Option RecordStep) := do
  let some (size, message) ← nextRecordFrame limits input bases fuel cursor | return none
  readRecordBody limits input fields bindings cursor rows size message

def finish (input : KBytes) (cursor : Cursor) : Termination :=
  if cursor.offset + 8 = input.len then .eos cursor.offset
  else cursor.fail (.frame .trailingBytes)

def readRecords (limits : Stream.Limits) (input : KBytes) (fields : List Field)
    (bases : Bases) (bindings : Bindings) : Nat → Nat → Cursor → List Batch × Termination
  | fuel, rows, cursor =>
    match nextRecord limits input fields bases bindings fuel rows cursor with
    | .error cause => ([], cursor.fail cause)
    | .ok none => ([], finish input cursor)
    | .ok (some accepted) =>
      match fuel with
      | 0 => ([], cursor.fail (.frame .batchLimit))
      | more + 1 =>
        let (batches, stop) := readRecords limits input fields bases bindings more accepted.rows accepted.next
        (accepted.batch :: batches, stop)

def prepare (fields : List Field) (bases : Bases) (cursor : Cursor) (entriesUsed : Nat) :
    Except Error (Bindings × Cursor) := do
  let work := bindingWork fields.length entriesUsed
  if work > cursor.work then .error .workLimit
  else do
    let bindings ← bindFields bases fields
    return (bindings, { cursor with work := cursor.work - work })

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List Field) (cursor : Cursor) : Trace :=
  let narrow := forWidth limits fields.length
  let pass := readBases narrow input fields fields.length limits.stream.entries cursor []
  let bases := pass.seen.reverse
  let result := match pass.failure with
    | some cause => ([], pass.cursor.fail cause)
    | none =>
      match prepare fields bases pass.cursor (limits.stream.entries - pass.entries) with
      | .error cause => ([], pass.cursor.fail cause)
      | .ok (bindings, next) =>
        readRecords narrow input fields bases bindings narrow.ipc.batches limits.stream.totalRows next
  ⟨fields, bases, result.1, result.2⟩

end Internal

/-- Read full bases in any order, followed by records in wire order and
exact EOS. The trace lists completed bases in arrival order. Record columns
follow the schema, including when the bases arrived in a different order. -/
def read (limits : Limits) (input : KBytes) : Except OpenError Trace := do
  let (fields, cursor) ← Internal.openSchema limits input
  return Internal.readAfterSchema limits input fields cursor

open Many.Internal (BasePass BaseStep Bindings Cursor RecordStep)

/-- Successful base lookup uses the signed ID declared by the field at the
same position as the physical index column. The retained indices still
distinguish absent indices from present indices that select null cells. -/
def ExpandedById (bases : Bases) : List Field → List Column → Batch → Prop
  | [], [], [] => True
  | field :: fields, column :: columns, batch :: batches =>
    ∃ values, bases.lookup field.id = some values ∧ batch.indices = column.map int32? ∧
      referenceExpand values batch.indices = some batch.values ∧
      ExpandedById bases fields columns batches
  | _, _, _ => False

def BindingsMatch (bases : Bases) : List Field → Bindings → Prop
  | [], [] => True
  | field :: fields, (bound, values) :: bindings =>
    bound = field ∧ bases.lookup field.id = some values.toList ∧ BindingsMatch bases fields bindings
  | _, _ => False

structure BaseWire (limits : Stream.Limits) (input : KBytes) (fields : List Field) (seen : Bases)
    (cursor : Cursor) (entries : Nat) (base : BaseStep) : Prop where
  declared : ∃ field ∈ fields, field.id = base.id
  fresh : seen.lookup base.id = none
  frame : ∃ size message column,
    MessageWire limits input cursor.offset size message ∧
    message.kind = .dictionary base.id false ∧
    ColumnWire input (cursor.offset + 8 + size) message Internal.valueField column ∧
    base.values = column.map utf8? ∧
    message.metadata.rowCount ≤ entries ∧ base.entries = entries - message.metadata.rowCount ∧
    Internal.baseFrameWork limits.ipc.fields + message.metadata.rowCount ≤ cursor.work ∧
    base.next = cursor.advance size message.bodyLength
      (Internal.baseFrameWork limits.ipc.fields + message.metadata.rowCount)

inductive BasesWire (limits : Stream.Limits) (input : KBytes) (fields : List Field) :
    Nat → Nat → Cursor → Bases → BasePass → Prop
  | complete {entries cursor seen} :
      BasesWire limits input fields 0 entries cursor seen ⟨seen, cursor, entries, none⟩
  | failed {fuel entries cursor seen cause}
      (failure : Internal.nextBase limits input fields seen (fuel + 1) entries cursor = .error cause) :
      BasesWire limits input fields (fuel + 1) entries cursor seen ⟨seen, cursor, entries, some cause⟩
  | base {fuel entries cursor seen accepted pass}
      (original : BaseWire limits input fields seen cursor entries accepted)
      (rest : BasesWire limits input fields fuel accepted.entries accepted.next
        ((accepted.id, accepted.values) :: seen) pass) :
      BasesWire limits input fields (fuel + 1) entries cursor seen pass

/-- The shared record body contains one node and two buffers per field.
Its interpreted columns consume them in schema order. -/
def RecordWire (input : KBytes) (start : Nat) (fields : List Field) (bases : Bases)
    (message : BatchMessage) (batch : Batch) : Prop :=
  ∃ body columns,
    body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits (fields.map Internal.indexField) body.len ∧
    Body.ColumnsWire body (fields.map Internal.indexField) message.metadata.nodes
      message.metadata.buffers columns ∧
    ExpandedById bases fields columns batch

structure RecordStepWire (limits : Stream.Limits) (input : KBytes)
    (fields : List Field) (bases : Bases) (cursor : Cursor) (rows : Nat)
    (accepted : RecordStep) : Prop where
  frame : ∃ size message,
    MessageWire limits input cursor.offset size message ∧ message.kind = .record ∧
    RecordWire input (cursor.offset + 8 + size) fields bases message accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    Internal.recordFrameWork limits.ipc.fields + limits.ipc.fields * message.metadata.rowCount ≤
      cursor.work ∧
    accepted.next = cursor.advance size message.bodyLength
      (Internal.recordFrameWork limits.ipc.fields + limits.ipc.fields * message.metadata.rowCount)

inductive RecordsWire (limits : Stream.Limits) (input : KBytes) (fields : List Field)
    (bases : Bases) (bindings : Bindings) : Nat → Nat → Cursor → List Batch → Termination → Prop
  | failed {fuel rows cursor cause}
      (failure : Internal.nextRecord limits input fields bases bindings fuel rows cursor = .error cause) :
      RecordsWire limits input fields bases bindings fuel rows cursor [] (cursor.fail cause)
  | marker {fuel rows cursor}
      (wire : EnvelopeWire limits.ipc input.toList cursor.offset .eos) :
      RecordsWire limits input fields bases bindings fuel rows cursor [] (Internal.finish input cursor)
  | record {fuel rows cursor accepted batches stop}
      (original : RecordStepWire limits input fields bases cursor rows accepted)
      (rest : RecordsWire limits input fields bases bindings fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits input fields bases bindings (fuel + 1) rows cursor (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List Field)
    (pass : BasePass) (batches : List Batch) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = pass.cursor.fail cause
  | none =>
    let bases := pass.seen.reverse
    match Internal.prepare fields bases pass.cursor (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = pass.cursor.fail cause
    | .ok (bindings, next) =>
      BindingsMatch bases fields bindings ∧
      RecordsWire (Internal.forWidth limits fields.length) input fields bases bindings
        limits.stream.ipc.batches limits.stream.totalRows next batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.stream.wireBytes
  source : input.wf = true
  distinct : (trace.fields.map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readDictionaryFields limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    Internal.schemaWork trace.fields.length ≤ limits.work ∧
    BasesWire (Internal.forWidth limits trace.fields.length) input trace.fields trace.fields.length
      limits.stream.entries ⟨0, 8 + size, limits.work - Internal.schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧ AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Many

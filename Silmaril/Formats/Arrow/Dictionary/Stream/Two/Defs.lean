module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Two

abbrev Fields := Dictionary.Field × Dictionary.Field
abbrev Dictionaries := DictionaryValues × DictionaryValues
abbrev Batch := Stream.Batch × Stream.Batch

inductive OpenError where
  | frame (cause : Stream.OpenError)
  | duplicateId (id : Int)
  deriving DecidableEq, Repr

inductive Error where
  | frame (cause : Stream.Error)
  | wrongId (actual : Int)
  | duplicateBase (id : Int)
  | missingBase (id : Option Int)
  | recordColumn (id : Int) (cause : Stream.Error)
  deriving DecidableEq, Repr

/-- Ordinals count all complete post-Schema frames. Offsets are absolute. -/
inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : Fields
  dictionaries : Option DictionaryValues × Option DictionaryValues
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

inductive Side where
  | first
  | second
  deriving DecidableEq, Repr

def Side.other : Side → Side
  | .first => .second
  | .second => .first

def Side.field : Side → Fields → Dictionary.Field
  | .first, fields => fields.1
  | .second, fields => fields.2

/-- Arrange the two observations in schema order, with the first argument
belonging to this side. -/
def Side.inSchemaOrder {α : Type} : Side → α → α → α × α
  | .first, here, there => (here, there)
  | .second, here, there => (there, here)

namespace Internal

open Stream.Internal (expandFrom indexField openWith readDictionary readNext)

structure Base where
  side : Side
  values : DictionaryValues
  next : Nat

def route (fields : Fields) (id : Int) : Except Error Side :=
  if id = fields.1.id then .ok .first
  else if id = fields.2.id then .ok .second
  else .error (.wrongId id)

def loadBase (limits : Limits) (input : KBytes) (fields : Fields) (previous : Option Side)
    (offset : Nat) : Except Error Base := do
  let missing := Error.missingBase (previous.map fun side => (side.other.field fields).id)
  let some (size, message) ← (readNext limits input offset).mapError .frame | throw missing
  let .dictionary id delta := message.kind | throw missing
  let side ← route fields id
  if delta then .error (.frame .delta)
  else if previous = some side then .error (.duplicateBase id)
  else
    let start := offset + 8 + size
    let values ← (readDictionary limits input start (side.field fields) message).mapError .frame
    return ⟨side, values, start + message.bodyLength⟩

def readIndices (limits : Limits) (input : KBytes) (offset : Nat) (fields : Fields)
    (message : BatchMessage) : Except Error (Column × Column) := do
  let physical := [indexField fields.1, indexField fields.2]
  let body ← (readBody limits.ipc input offset message.bodyLength).mapError (.frame ∘ .body)
  let frame ← (validateBatch physical message.metadata body).mapError (.frame ∘ .body)
  let [first, second] ←
    (Body.readColumns body physical frame.metadata.nodes frame.metadata.buffers).mapError
      (.frame ∘ .column)
    | throw (.frame (.body (.malformed .batchLayout)))
  return (first, second)

def readRecord (limits : Limits) (input : KBytes) (offset : Nat) (fields : Fields)
    (first second : Array (Option String)) (rows : Nat) (message : BatchMessage) :
    Except Error Batch := do
  if message.metadata.rowCount > rows then throw (.frame .rowLimit)
  let columns ← readIndices limits input offset fields message
  let firstIndices := columns.1.map int32?
  let secondIndices := columns.2.map int32?
  let firstValues ← (expandFrom first firstIndices 0).mapError (.recordColumn fields.1.id)
  let secondValues ← (expandFrom second secondIndices 0).mapError (.recordColumn fields.2.id)
  return (⟨firstIndices, firstValues⟩, ⟨secondIndices, secondValues⟩)

def afterBases (fields : Fields) (id : Int) (delta : Bool) : Error :=
  match route fields id with
  | .error cause => cause
  | .ok _ => if delta then .frame .delta else .duplicateBase id

def finish (input : KBytes) (ordinal offset : Nat) : Termination :=
  if offset + 8 = input.len then .eos offset else .failed ordinal offset (.frame .trailingBytes)

def readRecords (limits : Limits) (input : KBytes) (fields : Fields)
    (first second : Array (Option String)) :
    Nat → Nat → Nat → Nat → List Batch × Termination
  | fuel, ordinal, offset, rows =>
    match readNext limits input offset with
    | .error cause => ([], .failed ordinal offset (.frame cause))
    | .ok none => ([], finish input ordinal offset)
    | .ok (some (size, message)) =>
      match message.kind with
      | .dictionary id delta => ([], .failed ordinal offset (afterBases fields id delta))
      | .record =>
        match fuel with
        | 0 => ([], .failed ordinal offset (.frame .batchLimit))
        | more + 1 =>
          let start := offset + 8 + size
          match readRecord limits input start fields first second rows message with
          | .error cause => ([], .failed ordinal offset cause)
          | .ok batch =>
            let (rest, stop) := readRecords limits input fields first second more (ordinal + 1)
              (start + message.bodyLength) (rows - message.metadata.rowCount)
            (batch :: rest, stop)

def readAfterSchema (limits : Limits) (input : KBytes) (fields : Fields) (offset : Nat) : Trace :=
  let outcome : (Option DictionaryValues × Option DictionaryValues) × (List Batch × Termination) :=
    match loadBase limits input fields none offset with
    | .error cause => ((none, none), [], .failed 0 offset cause)
    | .ok first =>
      let remaining := { limits with entries := limits.entries - first.values.length }
      match loadBase remaining input fields (some first.side) first.next with
      | .error cause =>
        (first.side.inSchemaOrder (some first.values) none, [], .failed 1 first.next cause)
      | .ok second =>
        let ordered := first.side.inSchemaOrder first.values second.values
        (first.side.inSchemaOrder (some first.values) (some second.values),
          readRecords limits input fields ordered.1.toArray ordered.2.toArray
            limits.ipc.batches 2 second.next limits.totalRows)
  ⟨fields, outcome.1, outcome.2.1, outcome.2.2⟩

end Internal

/-- Read two distinct dictionary fields. Both full bases precede the first
record (or EOS) and can arrive in either order. A post-Schema refusal retains
the completed prefix. The entry budget is shared by both dictionaries and the
row and batch budgets are shared by the full record suffix. -/
def read (limits : Limits) (input : KBytes) : Except OpenError Trace := do
  let (size, fields) ← (Stream.Internal.openWith readTwoFieldSchema limits input).mapError .frame
  if fields.1.id = fields.2.id then .error (.duplicateId fields.1.id)
  else .ok (Internal.readAfterSchema limits input fields (8 + size))

/-- A full base from an original frame, identified by the declared ID. -/
structure BaseWire (limits : Limits) (input : KBytes) (id : Int) (offset next : Nat)
    (values : DictionaryValues) : Prop where
  frame : ∃ size message,
    MessageWire limits input offset size message ∧
    message.kind = .dictionary id false ∧
    message.metadata.rowCount ≤ limits.entries ∧
    next = offset + 8 + size + message.bodyLength ∧
    ∃ column, ColumnWire input (offset + 8 + size) message Stream.Internal.valueField column ∧
      values = column.map utf8?

/-- Both physical index columns come from the same checked body span.
ColumnsWire consumes the nodes and buffers in schema order. -/
def IndicesWire (input : KBytes) (start : Nat) (fields : Fields) (message : BatchMessage)
    (columns : Column × Column) : Prop :=
  let physical := [Stream.Internal.indexField fields.1, Stream.Internal.indexField fields.2]
  ∃ body : KBytes,
    body.len = message.bodyLength ∧
    body.toList = (input.toList.drop start).take message.bodyLength ∧
    message.metadata.Fits physical body.len ∧
    Body.ColumnsWire body physical message.metadata.nodes message.metadata.buffers
      [columns.1, columns.2]

structure RecordWire (input : KBytes) (start : Nat) (fields : Fields)
    (dictionaries : Dictionaries) (message : BatchMessage) (batch : Batch) : Prop where
  indices : ∃ columns, IndicesWire input start fields message columns ∧
    batch.1.indices = columns.1.map int32? ∧ batch.2.indices = columns.2.map int32?
  first : referenceExpand dictionaries.1 batch.1.indices = some batch.1.values
  second : referenceExpand dictionaries.2 batch.2.indices = some batch.2.values

inductive StopsAt (limits : Limits) (input : KBytes) (ordinal offset : Nat) : Termination → Prop
  | eos (envelope : EnvelopeWire limits.ipc input.toList offset .eos)
      (endOfInput : offset + 8 = input.len) : StopsAt limits input ordinal offset (.eos offset)
  | failed (cause : Error) : StopsAt limits input ordinal offset (.failed ordinal offset cause)

inductive RecordsWire (limits : Limits) (input : KBytes) (fields : Fields)
    (dictionaries : Dictionaries) : Nat → Nat → Nat → Nat → List Batch → Termination → Prop
  | stop {fuel ordinal offset rows termination}
      (stop : StopsAt limits input ordinal offset termination) :
      RecordsWire limits input fields dictionaries fuel ordinal offset rows [] termination
  | record {fuel ordinal offset rows size message batch rest stop}
      (wire : MessageWire limits input offset size message)
      (kind : message.kind = .record)
      (rowBound : message.metadata.rowCount ≤ rows)
      (observation : RecordWire input (offset + 8 + size) fields dictionaries message batch)
      (suffix : RecordsWire limits input fields dictionaries fuel (ordinal + 1)
        (offset + 8 + size + message.bodyLength) (rows - message.metadata.rowCount) rest stop) :
      RecordsWire limits input fields dictionaries (fuel + 1) ordinal offset rows (batch :: rest) stop

inductive SuffixWire (limits : Limits) (input : KBytes) (fields : Fields) (offset : Nat) :
    Option DictionaryValues × Option DictionaryValues → List Batch → Termination → Prop
  | none (cause : Error) : SuffixWire limits input fields offset (none, none) [] (.failed 0 offset cause)
  | one {side : Side} {values next cause}
      (base : BaseWire limits input (side.field fields).id offset next values) :
      SuffixWire limits input fields offset (side.inSchemaOrder (some values) none) []
        (.failed 1 next cause)
  | two {side : Side} {first second middle next batches stop}
      (base : BaseWire limits input (side.field fields).id offset middle first)
      (other : BaseWire { limits with entries := limits.entries - first.length } input
        (side.other.field fields).id middle next second)
      (records : RecordsWire limits input fields (side.inSchemaOrder first second)
        limits.ipc.batches 2 next limits.totalRows batches stop) :
      SuffixWire limits input fields offset
        (side.inSchemaOrder (some first) (some second)) batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.wireBytes
  source : input.wf = true
  distinct : trace.fields.1.id ≠ trace.fields.2.id
  schema : ∃ size,
    EnvelopeWire limits.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readTwoFieldSchema limits.ipc (input.slice 8 size) = .ok trace.fields ∧
    SuffixWire limits input trace.fields (8 + size) trace.dictionaries trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Two

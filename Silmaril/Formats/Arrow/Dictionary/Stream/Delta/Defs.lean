module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs

/-! Opt-in DictionaryBatch delta append for the single Utf8/Int32 stream.
Events retain the dictionary additions and each record's expanded values at
its own wire position. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Delta

structure Limits where
  stream : Stream.Limits := {}
  deltas : Nat := 4096
  /-- Cumulative dictionary slot charge. The base charges its entry count.
  A delta charges the current size plus its new entries, allowing for a copy
  of the current array on append. The stream wire limit also bounds Utf8 bytes. -/
  dictionaryWork : Nat := 8 * 1024 * 1024
  deriving Repr

inductive Error where
  | stream (cause : Stream.Error)
  | deltaWithoutBase
  | deltaLimit
  | dictionaryWorkLimit
  deriving DecidableEq, Repr

/-- Ordinals count all completed messages after Schema, including the base
and every delta. Offsets are in the original carrier. -/
inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

inductive Event where
  | append (entries : DictionaryValues)
  | record (batch : Batch)
  deriving DecidableEq, Repr

structure Trace where
  field : Field
  base : Option DictionaryValues
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

namespace Internal

structure Cursor where
  dictionary : Array (Option String)
  ordinal : Nat
  offset : Nat
  records : Nat
  deltas : Nat
  rows : Nat
  work : Nat

def Cursor.fuel (cursor : Cursor) : Nat := cursor.records + cursor.deltas

def Cursor.advance (cursor : Cursor) (size bodyLength : Nat) : Cursor :=
  { cursor with ordinal := cursor.ordinal + 1, offset := cursor.offset + 8 + size + bodyLength }

inductive Step (before : Cursor) where
  | stop (termination : Termination)
  | next (event : Event) (after : Cursor) (decreases : after.fuel < before.fuel)

def finish (input : KBytes) (ordinal offset : Nat) : Termination :=
  match Stream.Internal.finish input ordinal offset with
  | .eos pos => .eos pos
  | .failed ordinal pos cause => .failed ordinal pos (.stream cause)

def checkValueBudget (limits : Limits) (current work entries : Nat) : Except Error Unit :=
  let size := current + entries
  if size > limits.stream.entries then .error (.stream .entryLimit)
  else if size > work then .error .dictionaryWorkLimit
  else .ok ()

def readValues (limits : Limits) (input : KBytes) (bodyStart : Nat)
    (message : BatchMessage) (current work : Nat) : Except Error DictionaryValues := do
  checkValueBudget limits current work message.metadata.rowCount
  let cells ← (Stream.Internal.readColumn limits.stream input bodyStart message
    Stream.Internal.valueField).mapError .stream
  return cells.map utf8?

def loadBase (limits : Limits) (input : KBytes) (bodyStart : Nat)
    (field : Field) (message : BatchMessage) : Except Error DictionaryValues :=
  match message.kind with
  | .record => .error (.stream .missingDictionary)
  | .dictionary id delta =>
    if field.id ≠ id then .error (.stream (.wrongId field.id id))
    else if delta then .error .deltaWithoutBase
    else readValues limits input bodyStart message 0 limits.dictionaryWork

def readBase (limits : Limits) (input : KBytes) (field : Field) (offset : Nat) :
    Except Error (Option (Nat × BatchMessage × DictionaryValues)) := do
  match ← (Stream.Internal.readNext limits.stream input offset).mapError .stream with
  | none => return none
  | some (size, message) =>
    let entries ← loadBase limits input (offset + 8 + size) field message
    return some (size, message, entries)

def baseCursor (limits : Limits) (offset size : Nat) (message : BatchMessage)
    (entries : DictionaryValues) : Cursor :=
  ⟨entries.toArray, 1, offset + 8 + size + message.bodyLength, limits.stream.ipc.batches,
    limits.deltas, limits.stream.totalRows, limits.dictionaryWork - message.metadata.rowCount⟩

def step (limits : Limits) (input : KBytes) (field : Field) (cursor : Cursor) : Step cursor :=
  let fail := fun cause => Step.stop (.failed cursor.ordinal cursor.offset cause)
  match Stream.Internal.readNext limits.stream input cursor.offset with
  | .error cause => fail (.stream cause)
  | .ok none => .stop (finish input cursor.ordinal cursor.offset)
  | .ok (some (size, message)) =>
    let bodyStart := cursor.offset + 8 + size
    let next := cursor.advance size message.bodyLength
    match message.kind with
    | .record =>
      match count : cursor.records with
      | 0 => fail (.stream .batchLimit)
      | more + 1 =>
        match Stream.Internal.readRecord limits.stream input bodyStart field cursor.dictionary
            cursor.rows message with
        | .error cause => fail (.stream cause)
        | .ok batch =>
          .next (.record batch) { next with records := more, rows := cursor.rows - message.metadata.rowCount }
            (by simp [Cursor.fuel, Cursor.advance, next, count])
    | .dictionary id delta =>
      if field.id ≠ id then fail (.stream (.wrongId field.id id))
      else if !delta then fail (.stream .replacement)
      else
        match count : cursor.deltas with
        | 0 => fail .deltaLimit
        | more + 1 =>
          match readValues limits input bodyStart message cursor.dictionary.size cursor.work with
          | .error cause => fail cause
          | .ok entries =>
            let charge := cursor.dictionary.size + message.metadata.rowCount
            .next (.append entries) { next with
              dictionary := cursor.dictionary ++ entries
              deltas := more, work := cursor.work - charge }
              (by simp [Cursor.fuel, Cursor.advance, next, count])

def readTail (limits : Limits) (input : KBytes) (field : Field) (cursor : Cursor)
    (reversed : List Event) : List Event × Termination :=
  match step limits input field cursor with
  | .stop termination => (reversed.reverse, termination)
  | .next event after _ => readTail limits input field after (event :: reversed)
termination_by cursor.fuel

def readAfterSchema (limits : Limits) (input : KBytes) (field : Field) (offset : Nat) : Trace :=
  let result : Option DictionaryValues × (List Event × Termination) :=
    match readBase limits input field offset with
    | .error cause => (none, [], .failed 0 offset cause)
    | .ok none => (none, [], finish input 0 offset)
    | .ok (some (size, message, entries)) =>
      (some entries, readTail limits input field (baseCursor limits offset size message entries) [])
  ⟨field, result.1, result.2.1, result.2.2⟩

end Internal

/-- Read the same profile as `Stream.read`, with DictionaryBatch deltas
enabled after the base. A refused message leaves only the completed prefix. -/
def read (limits : Limits) (input : KBytes) : Except OpenError Trace := do
  let (size, field) ← Stream.Internal.openSchema limits.stream input
  return Internal.readAfterSchema limits input field (8 + size)

/-- Reference interpretation of the ordered prefix. An append changes the
dictionary used by subsequent records. -/
def ReferencePrefix (dictionary : DictionaryValues) : List Event → Prop
  | [] => True
  | .append entries :: rest => ReferencePrefix (dictionary ++ entries) rest
  | .record batch :: rest =>
    referenceExpand dictionary batch.indices = some batch.values ∧ ReferencePrefix dictionary rest

/-- Entry count after replaying the completed events. -/
def entryCount (current : Nat) : List Event → Nat
  | [] => current
  | .append entries :: rest => entryCount (current + entries.length) rest
  | .record _ :: rest => entryCount current rest

/-- The reference work charge of the completed deltas, excluding the base. -/
def appendWork (current : Nat) : List Event → Nat
  | [] => 0
  | .append entries :: rest =>
    let size := current + entries.length
    size + appendWork size rest
  | .record _ :: rest => appendWork current rest

def Termination.AtOrdinal (termination : Termination) (expected : Nat) : Prop :=
  match termination with
  | .eos _ => True
  | .failed ordinal _ _ => ordinal = expected

def StopWire (limits : Limits) (input : KBytes) (ordinal offset : Nat) : Termination → Prop
  | .eos marker => marker = offset ∧ offset + 8 = input.len ∧
    EnvelopeWire limits.stream.ipc input.toList offset .eos
  | .failed index start _ => index = ordinal ∧ start = offset

structure ValuesWire (limits : Limits) (input : KBytes) (bodyStart : Nat)
    (message : BatchMessage) (current work : Nat) (entries : DictionaryValues) : Prop where
  entryBound : current + message.metadata.rowCount ≤ limits.stream.entries
  workBound : current + message.metadata.rowCount ≤ work
  values : ∃ column, ColumnWire input bodyStart message Stream.Internal.valueField column ∧
    entries = column.map utf8?

/-- Each successful step is contiguous with the preceding accepted frame. The
cursor records the actual dictionary and budgets at this frame. -/
inductive EventWire (limits : Limits) (input : KBytes) (field : Field) (before : Internal.Cursor) :
    Event → Internal.Cursor → Prop
  | record {size message batch more}
      (wire : MessageWire limits.stream input before.offset size message)
      (kind : message.kind = .record) (count : before.records = more + 1)
      (rowBound : message.metadata.rowCount ≤ before.rows)
      (indices : ∃ column, ColumnWire input (before.offset + 8 + size) message
        (Stream.Internal.indexField field) column ∧ batch.indices = column.map int32?)
      (expanded : referenceExpand before.dictionary.toList batch.indices = some batch.values) :
      EventWire limits input field before (.record batch)
        { before.advance size message.bodyLength with
          records := more, rows := before.rows - message.metadata.rowCount }
  | append {size message entries more}
      (wire : MessageWire limits.stream input before.offset size message)
      (kind : message.kind = .dictionary field.id true) (count : before.deltas = more + 1)
      (values : ValuesWire limits input (before.offset + 8 + size) message
        before.dictionary.size before.work entries) :
      EventWire limits input field before (.append entries)
        { before.advance size message.bodyLength with
          dictionary := before.dictionary ++ entries
          deltas := more, work := before.work - (before.dictionary.size + message.metadata.rowCount) }

inductive TailWire (limits : Limits) (input : KBytes) (field : Field) :
    Internal.Cursor → List Event → Termination → Prop
  | stop {cursor termination}
      (stopped : Internal.step limits input field cursor = .stop termination)
      (wire : StopWire limits input cursor.ordinal cursor.offset termination) :
      TailWire limits input field cursor [] termination
  | next {before after event events termination decreases}
      (stepped : Internal.step limits input field before = .next event after decreases)
      (wire : EventWire limits input field before event after)
      (rest : TailWire limits input field after events termination) :
      TailWire limits input field before (event :: events) termination

inductive SuffixWire (limits : Limits) (input : KBytes) (field : Field) (offset : Nat) :
    Option DictionaryValues → List Event → Termination → Prop
  | refused {cause} (failed : Internal.readBase limits input field offset = .error cause) :
      SuffixWire limits input field offset none [] (.failed 0 offset cause)
  | schemaOnly (empty : Internal.readBase limits input field offset = .ok none)
      (wire : StopWire limits input 0 offset (Internal.finish input 0 offset)) :
      SuffixWire limits input field offset none [] (Internal.finish input 0 offset)
  | loaded {size message entries events termination}
      (wire : MessageWire limits.stream input offset size message)
      (kind : message.kind = .dictionary field.id false)
      (values : ValuesWire limits input (offset + 8 + size) message 0 limits.dictionaryWork entries)
      (suffix : TailWire limits input field (Internal.baseCursor limits offset size message entries)
        events termination) :
      SuffixWire limits input field offset (some entries) events termination

def TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop :=
  ∃ size, SchemaWire limits.stream input size trace.field ∧
    SuffixWire limits input trace.field (8 + size) trace.base trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Delta

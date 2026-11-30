module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs

/-! Opt-in replacement and delta append in the single Utf8/Int32 IPC stream.
Replacement starts a new dictionary generation. Append extends the current one. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Replacement

structure Limits where
  stream : Stream.Limits := {}
  /-- Post-base dictionary messages, including empty updates. -/
  updates : Nat := 4096
  /-- Total entries decoded from the base and all updates. -/
  decodedEntries : Nat := 1024 * 1024
  /-- Base entries plus the old and new slot counts charged at each update.
  This allows for copying or releasing the old array. The wire cap bounds Utf8 bytes. -/
  dictionaryWork : Nat := 8 * 1024 * 1024
  deriving Repr

inductive Error where
  | stream (cause : Stream.Error)
  | deltaWithoutBase
  | updateLimit
  | decodedEntriesLimit
  | dictionaryWorkLimit
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

inductive Update where
  | append | replace
  deriving DecidableEq, Repr

def Update.ofDelta (delta : Bool) : Update :=
  if delta then .append else .replace

def Update.generation : Update → Nat → Nat
  | .append, generation => generation
  | .replace, generation => generation + 1

def Update.retained : Update → Nat → Nat
  | .append, count => count
  | .replace, _ => 0

def Update.values : Update → DictionaryValues → DictionaryValues → DictionaryValues
  | .append, current, added => current ++ added
  | .replace, _, entries => entries

def Update.apply : Update → Array (Option String) → DictionaryValues → Array (Option String)
  | .append, current, added => current ++ added
  | .replace, _, entries => entries.toArray

inductive Event where
  | dictionary (update : Update) (entries : DictionaryValues)
  | record (generation : Nat) (batch : Batch)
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
  generation : Nat
  ordinal : Nat
  offset : Nat
  records : Nat
  updates : Nat
  rows : Nat
  decoded : Nat
  work : Nat

def Cursor.fuel (cursor : Cursor) : Nat := cursor.records + cursor.updates

def Cursor.advance (cursor : Cursor) (size bodyLength : Nat) : Cursor :=
  { cursor with ordinal := cursor.ordinal + 1, offset := cursor.offset + 8 + size + bodyLength }

def Cursor.update (cursor : Cursor) (size : Nat) (message : BatchMessage) (update : Update)
    (entries : DictionaryValues) (remaining : Nat) : Cursor :=
  { cursor.advance size message.bodyLength with
    dictionary := update.apply cursor.dictionary entries
    generation := update.generation cursor.generation
    updates := remaining
    decoded := cursor.decoded - message.metadata.rowCount
    work := cursor.work - (cursor.dictionary.size + message.metadata.rowCount) }

inductive Step (before : Cursor) where
  | stop (termination : Termination)
  | next (event : Event) (after : Cursor) (decreases : after.fuel < before.fuel)

def finish (input : KBytes) (ordinal offset : Nat) : Termination :=
  match Stream.Internal.finish input ordinal offset with
  | .eos pos => .eos pos
  | .failed ordinal pos cause => .failed ordinal pos (.stream cause)

/-- Preflight uses the declared row count before decoding or allocating dictionary entries. -/
def checkValueBudget (limits : Limits) (retained current decoded work count : Nat) : Except Error Unit :=
  if retained + count > limits.stream.entries then .error (.stream .entryLimit)
  else if count > decoded then .error .decodedEntriesLimit
  else if current + count > work then .error .dictionaryWorkLimit
  else .ok ()

def readValues (limits : Limits) (input : KBytes) (bodyStart : Nat)
    (message : BatchMessage) (retained current decoded work : Nat) : Except Error DictionaryValues := do
  checkValueBudget limits retained current decoded work message.metadata.rowCount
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
    else readValues limits input bodyStart message 0 0 limits.decodedEntries limits.dictionaryWork

def readBase (limits : Limits) (input : KBytes) (field : Field) (offset : Nat) :
    Except Error (Option (Nat × BatchMessage × DictionaryValues)) := do
  match ← (Stream.Internal.readNext limits.stream input offset).mapError .stream with
  | none => return none
  | some (size, message) =>
    let entries ← loadBase limits input (offset + 8 + size) field message
    return some (size, message, entries)

def baseCursor (limits : Limits) (offset size : Nat) (message : BatchMessage)
    (entries : DictionaryValues) : Cursor :=
  ⟨entries.toArray, 0, 1, offset + 8 + size + message.bodyLength, limits.stream.ipc.batches,
    limits.updates, limits.stream.totalRows, limits.decodedEntries - message.metadata.rowCount,
    limits.dictionaryWork - message.metadata.rowCount⟩

def step (limits : Limits) (input : KBytes) (field : Field) (cursor : Cursor) : Step cursor :=
  let fail := fun cause => Step.stop (.failed cursor.ordinal cursor.offset cause)
  match Stream.Internal.readNext limits.stream input cursor.offset with
  | .error cause => fail (.stream cause)
  | .ok none => .stop (finish input cursor.ordinal cursor.offset)
  | .ok (some (size, message)) =>
    let bodyStart := cursor.offset + 8 + size
    match message.kind with
    | .record =>
      match count : cursor.records with
      | 0 => fail (.stream .batchLimit)
      | more + 1 =>
        match Stream.Internal.readRecord limits.stream input bodyStart field cursor.dictionary
            cursor.rows message with
        | .error cause => fail (.stream cause)
        | .ok batch =>
          .next (.record cursor.generation batch)
            { cursor.advance size message.bodyLength with
              records := more, rows := cursor.rows - message.metadata.rowCount }
            (by simp [Cursor.fuel, Cursor.advance, count])
    | .dictionary id delta =>
      if field.id ≠ id then fail (.stream (.wrongId field.id id))
      else
        match count : cursor.updates with
        | 0 => fail .updateLimit
        | more + 1 =>
          let update := Update.ofDelta delta
          match readValues limits input bodyStart message (update.retained cursor.dictionary.size)
              cursor.dictionary.size cursor.decoded cursor.work with
          | .error cause => fail cause
          | .ok entries =>
            .next (.dictionary update entries) (cursor.update size message update entries more)
              (by simp [Cursor.fuel, Cursor.update, Cursor.advance, count])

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

/-- Read replacements and delta appends for one dictionary ID. Generation 0
is the base. Each completed replacement advances the generation. -/
def read (limits : Limits) (input : KBytes) : Except OpenError Trace := do
  let (size, field) ← Stream.Internal.openSchemaFor true limits.stream input
  return Internal.readAfterSchema limits input field (8 + size)

/-- Replay dictionary changes through a chosen event prefix. -/
def replay (generation : Nat) (dictionary : DictionaryValues) : List Event → Nat × DictionaryValues
  | [] => (generation, dictionary)
  | .dictionary update entries :: rest =>
    replay (update.generation generation) (update.values dictionary entries) rest
  | .record _ _ :: rest => replay generation dictionary rest

def ReferencePrefix (generation : Nat) (dictionary : DictionaryValues) : List Event → Prop
  | [] => True
  | .dictionary update entries :: rest =>
    ReferencePrefix (update.generation generation) (update.values dictionary entries) rest
  | .record observed batch :: rest =>
    observed = generation ∧ referenceExpand dictionary batch.indices = some batch.values ∧
      ReferencePrefix generation dictionary rest

def decodedEntries : List Event → Nat
  | [] => 0
  | .dictionary _ entries :: rest => entries.length + decodedEntries rest
  | .record _ _ :: rest => decodedEntries rest

def dictionaryWork (current : Nat) : List Event → Nat
  | [] => 0
  | .dictionary update entries :: rest =>
    current + entries.length + dictionaryWork (update.retained current + entries.length) rest
  | .record _ _ :: rest => dictionaryWork current rest

def Termination.AtOrdinal (termination : Termination) (expected : Nat) : Prop :=
  match termination with
  | .eos _ => True
  | .failed ordinal _ _ => ordinal = expected

def StopWire (limits : Limits) (input : KBytes) (ordinal offset : Nat) : Termination → Prop
  | .eos marker => marker = offset ∧ offset + 8 = input.len ∧
    EnvelopeWire limits.stream.ipc input.toList offset .eos
  | .failed index start _ => index = ordinal ∧ start = offset

structure ValuesWire (limits : Limits) (input : KBytes) (bodyStart : Nat)
    (message : BatchMessage) (retained current decoded work : Nat) (entries : DictionaryValues) :
    Prop where
  entryBound : retained + message.metadata.rowCount ≤ limits.stream.entries
  decodeBound : message.metadata.rowCount ≤ decoded
  workBound : current + message.metadata.rowCount ≤ work
  values : ∃ column, ColumnWire input bodyStart message Stream.Internal.valueField column ∧
    entries = column.map utf8?

inductive EventWire (limits : Limits) (input : KBytes) (field : Field) (before : Internal.Cursor) :
    Event → Internal.Cursor → Prop
  | record {size message batch more}
      (wire : MessageWire limits.stream input before.offset size message)
      (kind : message.kind = .record) (count : before.records = more + 1)
      (rowBound : message.metadata.rowCount ≤ before.rows)
      (indices : ∃ column, ColumnWire input (before.offset + 8 + size) message
        (Stream.Internal.indexField field) column ∧ batch.indices = column.map int32?)
      (expanded : referenceExpand before.dictionary.toList batch.indices = some batch.values) :
      EventWire limits input field before (.record before.generation batch)
        { before.advance size message.bodyLength with
          records := more, rows := before.rows - message.metadata.rowCount }
  | dictionary {size message delta entries more}
      (wire : MessageWire limits.stream input before.offset size message)
      (kind : message.kind = .dictionary field.id delta) (count : before.updates = more + 1)
      (values : ValuesWire limits input (before.offset + 8 + size) message
        ((Update.ofDelta delta).retained before.dictionary.size) before.dictionary.size
        before.decoded before.work entries) :
      EventWire limits input field before (.dictionary (Update.ofDelta delta) entries)
        (before.update size message (Update.ofDelta delta) entries more)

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
      (values : ValuesWire limits input (offset + 8 + size) message
        0 0 limits.decodedEntries limits.dictionaryWork entries)
      (suffix : TailWire limits input field (Internal.baseCursor limits offset size message entries)
        events termination) :
      SuffixWire limits input field offset (some entries) events termination

def TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop :=
  ∃ size, SchemaWire limits.stream input size trace.field true ∧
    SuffixWire limits input trace.field (8 + size) trace.base trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Replacement

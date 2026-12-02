module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement

abbrev Update := Stream.Replacement.Update

structure Limits where
  many : Many.Limits := {}
  updates : Nat := 4096
  decodedEntries : Nat := 1024 * 1024
  /-- Highest generation number for each ID. Generation zero is its base. -/
  generations : Nat := 4096
  deriving Repr

inductive Error where
  | stream (cause : Many.Error)
  | baseDecodeLimit
  | replacementFeature (id : Int)
  | generationLimit (id : Int)
  | updateLimit
  | values (id : Int) (cause : Stream.Replacement.Error)
  deriving DecidableEq, Repr

inductive Event where
  | dictionary (id : Int) (update : Update) (values : DictionaryValues)
  | record (generations : List Nat) (batch : Many.Batch)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  advertised : Bool
  fields : List Field
  bases : Bases
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

abbrev Dictionaries := Int → Option (Nat × DictionaryValues)

def updateAt (active : Dictionaries) (id : Int) (update : Update)
    (entries : DictionaryValues) : Dictionaries :=
  fun query =>
    if query = id then
      (active id).map fun (generation, values) =>
        (update.generation generation, update.values values entries)
    else active query

/-- Generations, indices and typed values follow the schema order. -/
def RecordAt (active : Dictionaries) : List Field → List Nat → Many.Batch → Prop
  | [], [], [] => True
  | field :: fields, generation :: generations, batch :: batches =>
    ∃ values, active field.id = some (generation, values) ∧
      referenceExpand values batch.indices = some batch.values ∧ RecordAt active fields generations batches
  | _, _, _ => False

def baseSnapshot (bases : Bases) : Dictionaries :=
  fun id => (bases.lookup id).map (0, ·)

def replay (active : Dictionaries) : List Event → Dictionaries
  | [] => active
  | .dictionary id update entries :: rest => replay (updateAt active id update entries) rest
  | .record _ _ :: rest => replay active rest

def ReferencePrefix (fields : List Field) (active : Dictionaries) : List Event → Prop
  | [] => True
  | .dictionary id update values :: rest => (active id).isSome ∧
      ReferencePrefix fields (updateAt active id update values) rest
  | .record generations batch :: rest => RecordAt active fields generations batch ∧
      ReferencePrefix fields active rest

namespace Internal

open Many.Internal (Bindings BasePass baseFrameWork forWidth prepare readBases readRecordBody
  recordFrameWork schemaWork)

structure Slot where
  field : Field
  generation : Nat
  values : Array (Option String)

def initialSlots (bindings : Bindings) : List Slot :=
  bindings.map fun (field, values) => ⟨field, 0, values⟩

def bindings (active : List Slot) : Bindings :=
  active.map fun slot => (slot.field, slot.values)

def generations (active : List Slot) : List Nat := active.map Slot.generation

def lookup (id : Int) : List Slot → Option Slot
  | [] => none
  | slot :: rest => if id = slot.field.id then some slot else lookup id rest

def updateSlots (id : Int) (update : Update) (entries : DictionaryValues) : List Slot → List Slot
  | [] => []
  | slot :: rest =>
    if id = slot.field.id then
      { slot with
        generation := update.generation slot.generation
        values := update.apply slot.values entries } :: rest
    else slot :: updateSlots id update entries rest

structure Cursor where
  active : List Slot
  wire : Many.Internal.Cursor
  entries : Nat
  decoded : Nat
  records : Nat
  updates : Nat
  rows : Nat

def Cursor.fuel (cursor : Cursor) : Nat := cursor.records + cursor.updates

def fail (wire : Many.Internal.Cursor) (cause : Error) : Termination :=
  .failed wire.ordinal wire.offset cause

def recordPreparation (width : Nat) : Nat := 2 * width

def recordCursor (limits : Stream.Limits) (before : Cursor) : Many.Internal.Cursor :=
  { before.wire with work := before.wire.work - recordPreparation limits.ipc.fields }

def Cursor.afterRecord (before : Cursor) (accepted : Many.Internal.RecordStep) (more : Nat) : Cursor :=
  { before with wire := accepted.next, records := more, rows := accepted.rows }

/-- Only the updated ID can release active capacity. Decode and work
balances receive no credit when a replacement retires entries. -/
def valueLimitsFor (limits : Stream.Limits) (entries current : Nat) : Stream.Replacement.Limits :=
  { stream := { limits with entries := entries + current } }

def valueLimits (limits : Stream.Limits) (before : Cursor) (current : Nat) : Stream.Replacement.Limits :=
  valueLimitsFor limits before.entries current

def valueWork (limits : Stream.Limits) (before : Cursor) : Nat :=
  before.wire.work - baseFrameWork limits.ipc.fields

def remainingEntries (update : Update) (entries current count : Nat) : Nat :=
  entries + current - (update.retained current + count)

def updateWork (width current count : Nat) : Nat := baseFrameWork width + current + count

def featureRequired (delta advertised : Bool) : Bool := !delta && !advertised

def generationExhausted (delta : Bool) (current highest : Nat) : Bool :=
  !delta && decide (current ≥ highest)

def Cursor.updated (before : Cursor) (limits : Stream.Limits) (id : Int) (update : Update)
    (values : DictionaryValues) (current more size bodyLength count : Nat) : Cursor :=
  { before with
    active := updateSlots id update values before.active
    wire := before.wire.advance size bodyLength (updateWork limits.ipc.fields current count)
    entries := remainingEntries update before.entries current count
    decoded := before.decoded - count
    updates := more }

def Cursor.afterUpdate (before : Cursor) (limits : Stream.Limits) (id : Int) (update : Update)
    (values : DictionaryValues) (current more size : Nat) (message : BatchMessage) : Cursor :=
  before.updated limits id update values current more size message.bodyLength message.metadata.rowCount

inductive Step (before : Cursor) where
  | refused (cause : Error)
  | marker
  | next (event : Event) (after : Cursor) (decreases : after.fuel < before.fuel)

def updateStep (limits : Stream.Limits) (input : KBytes) (advertised : Bool) (highest : Nat)
    (before : Cursor) (size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) : Step before :=
  match lookup id before.active with
  | none => .refused (.stream (.unknownId id))
  | some slot =>
    if featureRequired delta advertised then .refused (.replacementFeature id)
    else if generationExhausted delta slot.generation highest then .refused (.generationLimit id)
    else if baseFrameWork limits.ipc.fields > before.wire.work then .refused (.stream .workLimit)
    else
      match count : before.updates with
      | 0 => .refused .updateLimit
      | more + 1 =>
        let update := Stream.Replacement.Update.ofDelta delta
        let current := slot.values.size
        match Stream.Replacement.Internal.readValues (valueLimits limits before current) input
            (before.wire.offset + 8 + size) message (update.retained current)
            current before.decoded (valueWork limits before) with
        | .error cause => .refused (.values id cause)
        | .ok entries =>
          .next (.dictionary id update entries) (before.afterUpdate limits id update entries current more size message)
            (by simp [Cursor.fuel, Cursor.afterUpdate, Cursor.updated, count])

def recordStep (limits : Stream.Limits) (input : KBytes) (fields : List Field) (before : Cursor)
    (size : Nat) (message : BatchMessage) : Step before :=
  if recordPreparation limits.ipc.fields > before.wire.work then .refused (.stream .workLimit)
  else
    match count : before.records with
    | 0 => .refused (.stream (.frame .batchLimit))
    | more + 1 =>
      match readRecordBody limits input fields (bindings before.active) (recordCursor limits before)
          before.rows size message with
      | .error cause => .refused (.stream cause)
      | .ok none => .refused (.stream (.frame (.body (.malformed .batchLayout))))
      | .ok (some accepted) =>
        .next (.record (generations before.active) accepted.batch) (before.afterRecord accepted more)
          (by simp [Cursor.fuel, Cursor.afterRecord, count])

def step (limits : Stream.Limits) (input : KBytes) (fields : List Field) (advertised : Bool)
    (highest : Nat) (before : Cursor) : Step before :=
  if recordFrameWork limits.ipc.fields > before.wire.work then .refused (.stream .workLimit)
  else
    match Stream.Internal.readNext limits input before.wire.offset with
    | .error cause => .refused (.stream (.frame cause))
    | .ok none => .marker
    | .ok (some (size, message)) =>
      match message.kind with
      | .dictionary id delta => updateStep limits input advertised highest before size message id delta
      | .record => recordStep limits input fields before size message

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination :=
  if wire.offset + 8 = input.len then .eos wire.offset
  else fail wire (.stream (.frame .trailingBytes))

def readTail (limits : Stream.Limits) (input : KBytes) (fields : List Field) (advertised : Bool)
    (highest : Nat) (cursor : Cursor) (reversed : List Event) : List Event × Termination :=
  match step limits input fields advertised highest cursor with
  | .refused cause => (reversed.reverse, fail cursor.wire cause)
  | .marker => (reversed.reverse, finish input cursor.wire)
  | .next event after _ => readTail limits input fields advertised highest after (event :: reversed)
termination_by cursor.fuel

def baseCapacity (limits : Limits) : Nat := min limits.many.stream.entries limits.decodedEntries

def entriesUsedWith {α σ ε : Type} (limits : Limits) (pass : BasePass α σ ε) : Nat :=
  baseCapacity limits - pass.entries

def entriesUsed {α : Type} (limits : Limits) (pass : BasePass α) : Nat :=
  entriesUsedWith limits pass

def baseError (limits : Limits) (cause : Many.Error) : Error :=
  if cause = .frame .entryLimit && limits.decodedEntries < limits.many.stream.entries then .baseDecodeLimit
  else .stream cause

def initialCursor (limits : Limits) (pass : BasePass) (ready : Bindings)
    (wire : Many.Internal.Cursor) : Cursor :=
  let used := entriesUsed limits pass
  ⟨initialSlots ready, wire, limits.many.stream.entries - used, limits.decodedEntries - used,
    limits.many.stream.ipc.batches, limits.updates, limits.many.stream.totalRows⟩

def afterBases (limits : Limits) (input : KBytes) (fields : List Field) (advertised : Bool)
    (pass : BasePass) : List Event × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor (baseError limits cause))
  | none =>
    match prepare fields pass.seen.reverse pass.cursor (entriesUsed limits pass) with
    | .error cause => ([], fail pass.cursor (.stream cause))
    | .ok (ready, wire) =>
      readTail (forWidth limits.many fields.length) input fields advertised limits.generations
        (initialCursor limits pass ready wire) []

def openSchema (limits : Limits) (input : KBytes) :
    Except Many.OpenError (Bool × List Field × Many.Internal.Cursor) :=
  if limits.many.work = 0 then .error .workLimit
  else do
    let (size, advertised, fields) ←
      (Stream.Internal.openWith (readDictionaryFieldsFor true) limits.many.stream input).mapError .frame
    if schemaWork fields.length > limits.many.work then .error .workLimit
    else if (fields.map (·.id)).Nodup then
      .ok (advertised, fields, ⟨0, 8 + size, limits.many.work - schemaWork fields.length⟩)
    else .error .duplicateId

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List Field) (advertised : Bool)
    (cursor : Many.Internal.Cursor) : Trace :=
  let narrow := forWidth limits.many fields.length
  let pass := readBases narrow input fields fields.length (baseCapacity limits) cursor []
  let result := afterBases limits input fields advertised pass
  ⟨advertised, fields, pass.seen.reverse, result.1, result.2⟩

end Internal

/-- Read one full base per declared dictionary and then interleaved records,
appends and advertised replacements. Each record retains its generations. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (advertised, fields, cursor) ← Internal.openSchema limits input
  return Internal.readAfterSchema limits input fields advertised cursor

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Internal (Cursor)

/-- Each accepted event is tied to the original frame, active generations
and exact budget transitions. -/
inductive EventWire (limits : Stream.Limits) (input : KBytes) (fields : List Field)
    (advertised : Bool) (highest : Nat) (before : Cursor) : Event → Cursor → Prop
  | record {accepted more}
      (count : before.records = more + 1)
      (preparation : Internal.recordPreparation limits.ipc.fields ≤ before.wire.work)
      (wire : Many.RecordStepWire limits input fields
        (Many.Delta.Internal.snapshot (Internal.bindings before.active))
        (Internal.recordCursor limits before) before.rows accepted) :
      EventWire limits input fields advertised highest before
        (.record (Internal.generations before.active) accepted.batch) (before.afterRecord accepted more)
  | dictionary {size message id delta values slot more}
      (frame : MessageWire limits input before.wire.offset size message)
      (kind : message.kind = .dictionary id delta)
      (found : Internal.lookup id before.active = some slot)
      (feature : delta = false → advertised = true)
      (generation : delta = false → slot.generation < highest)
      (count : before.updates = more + 1)
      (frameWork : Many.Internal.baseFrameWork limits.ipc.fields ≤ before.wire.work)
      (wire : Stream.Replacement.ValuesWire (Internal.valueLimits limits before slot.values.size) input
        (before.wire.offset + 8 + size) message
        ((Stream.Replacement.Update.ofDelta delta).retained slot.values.size)
        slot.values.size before.decoded (Internal.valueWork limits before) values) :
      EventWire limits input fields advertised highest before
        (.dictionary id (Stream.Replacement.Update.ofDelta delta) values)
        (before.afterUpdate limits id (Stream.Replacement.Update.ofDelta delta) values
          slot.values.size more size message)

inductive TailWire (limits : Stream.Limits) (input : KBytes) (fields : List Field) (advertised : Bool)
    (highest : Nat) : Cursor → List Event → Termination → Prop
  | refused {before cause}
      (failed : Internal.step limits input fields advertised highest before = .refused cause) :
      TailWire limits input fields advertised highest before [] (Internal.fail before.wire cause)
  | marker {before} (envelope : EnvelopeWire limits.ipc input.toList before.wire.offset .eos) :
      TailWire limits input fields advertised highest before [] (Internal.finish input before.wire)
  | next {before after event events stop}
      (wire : EventWire limits input fields advertised highest before event after)
      (rest : TailWire limits input fields advertised highest after events stop) :
      TailWire limits input fields advertised highest before (event :: events) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List Field) (advertised : Bool)
    (pass : Many.Internal.BasePass) (events : List Event) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = Internal.fail pass.cursor (Internal.baseError limits cause)
  | none =>
    match Many.Internal.prepare fields pass.seen.reverse pass.cursor (Internal.entriesUsed limits pass) with
    | .error cause => events = [] ∧ stop = Internal.fail pass.cursor (.stream cause)
    | .ok (ready, wire) =>
      Many.BindingsMatch pass.seen.reverse fields ready ∧
      TailWire (Many.Internal.forWidth limits.many fields.length) input fields advertised limits.generations
        (Internal.initialCursor limits pass ready wire) events stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.many.stream.wireBytes
  source : input.wf = true
  distinct : (trace.fields.map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.many.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readDictionaryFieldsFor true limits.many.stream.ipc (input.slice 8 size) =
      .ok (trace.advertised, trace.fields) ∧
    Many.Internal.schemaWork trace.fields.length ≤ limits.many.work ∧
    Many.BasesWire (Many.Internal.forWidth limits.many trace.fields.length) input trace.fields
      trace.fields.length (Internal.baseCapacity limits)
      ⟨0, 8 + size, limits.many.work - Many.Internal.schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields trace.advertised pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement

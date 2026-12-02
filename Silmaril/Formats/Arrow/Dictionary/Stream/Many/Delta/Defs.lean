module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta

structure Limits where
  many : Many.Limits := {}
  deltas : Nat := 4096
  deriving Repr

inductive Error where
  | stream (cause : Many.Error)
  | values (id : Int) (cause : Stream.Delta.Error)
  | replacement (id : Int)
  | deltaLimit
  deriving DecidableEq, Repr

inductive Event where
  | append (id : Int) (values : DictionaryValues)
  | record (batch : Many.Batch)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List Field
  bases : Bases
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

abbrev Dictionaries := Int → Option DictionaryValues

/-- An append changes the named dictionary and preserves all other lookups. -/
def appendAt (active : Dictionaries) (id : Int) (entries : DictionaryValues) : Dictionaries :=
  fun query => if query = id then (active id).map (· ++ entries) else active query

/-- The typed observation of one record at a supplied dictionary snapshot. -/
def BatchAt (active : Dictionaries) : List Field → Many.Batch → Prop
  | [], [] => True
  | field :: fields, batch :: batches =>
    ∃ values, active field.id = some values ∧
      referenceExpand values batch.indices = some batch.values ∧ BatchAt active fields batches
  | _, _ => False

def replay (active : Dictionaries) : List Event → Dictionaries
  | [] => active
  | .append id entries :: rest => replay (appendAt active id entries) rest
  | .record _ :: rest => replay active rest

def ReferencePrefix (fields : List Field) (active : Dictionaries) : List Event → Prop
  | [] => True
  | .append id values :: rest => (active id).isSome ∧
      ReferencePrefix fields (appendAt active id values) rest
  | .record batch :: rest => BatchAt active fields batch ∧ ReferencePrefix fields active rest

namespace Internal

open Many.Internal (Bindings BasePass baseFrameWork forWidth prepare readBases readRecordBody recordFrameWork)

def snapshot (bindings : Bindings) : Bases :=
  bindings.map fun (field, values) => (field.id, values.toList)

def lookupBinding (id : Int) : Bindings → Option (Array (Option String))
  | [] => none
  | (field, values) :: rest => if id = field.id then some values else lookupBinding id rest

def appendBinding (id : Int) (entries : DictionaryValues) : Bindings → Bindings
  | [] => []
  | (field, values) :: rest =>
    if id = field.id then (field, values ++ entries) :: rest
    else (field, values) :: appendBinding id entries rest

structure Cursor (α : Type := Bindings) where
  bindings : α
  wire : Many.Internal.Cursor
  entries : Nat
  records : Nat
  deltas : Nat
  rows : Nat

def Cursor.fuel {α : Type} (cursor : Cursor α) : Nat := cursor.records + cursor.deltas

def Cursor.fail (cursor : Many.Internal.Cursor) (cause : Error) : Termination :=
  .failed cursor.ordinal cursor.offset cause

def Cursor.consumeRecord {α : Type} (before : Cursor α) (next : Many.Internal.Cursor)
    (rows more : Nat) : Cursor α :=
  { before with wire := next, records := more, rows }

def Cursor.afterRecord (before : Cursor) (accepted : Many.Internal.RecordStep) (more : Nat) : Cursor :=
  before.consumeRecord accepted.next accepted.rows more

/-- Present the remaining global entry capacity as a limit on the size of
this one dictionary. The single-ID decoder also checks copy work. -/
def valueLimits {α : Type} (limits : Stream.Limits) (before : Cursor α) (current : Nat) : Stream.Delta.Limits :=
  { stream := { limits with entries := current + before.entries } }

def valueWork {α : Type} (limits : Stream.Limits) (before : Cursor α) : Nat :=
  before.wire.work - baseFrameWork limits.ipc.fields

def appendWork (width current added : Nat) : Nat := baseFrameWork width + current + added

def Cursor.consumeAppend {α : Type} (before : Cursor α) (bindings : α)
    (work more size : Nat) (message : BatchMessage) : Cursor α :=
  { before with
    bindings
    wire := before.wire.advance size message.bodyLength work
    entries := before.entries - message.metadata.rowCount
    deltas := more }

def Cursor.afterAppend (before : Cursor) (limits : Stream.Limits) (id : Int)
    (values : DictionaryValues) (current more size : Nat) (message : BatchMessage) : Cursor :=
  before.consumeAppend (appendBinding id values before.bindings)
    (appendWork limits.ipc.fields current message.metadata.rowCount) more size message

inductive Step {α : Type} (before : Cursor α) (γ : Type := Event) (ε : Type := Error) where
  | refused (cause : ε)
  | marker
  | next (event : γ) (after : Cursor α) (decreases : after.fuel < before.fuel)

def appendStep (limits : Stream.Limits) (input : KBytes) (before : Cursor)
    (size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) : Step before :=
  match lookupBinding id before.bindings with
  | none => .refused (.stream (.unknownId id))
  | some active =>
    if !delta then .refused (.replacement id)
    else if baseFrameWork limits.ipc.fields > before.wire.work then .refused (.stream .workLimit)
    else
      match count : before.deltas with
      | 0 => .refused .deltaLimit
      | more + 1 =>
        match Stream.Delta.Internal.readValues (valueLimits limits before active.size) input
            (before.wire.offset + 8 + size) message active.size (valueWork limits before) with
        | .error cause => .refused (.values id cause)
        | .ok entries =>
          .next (.append id entries) (before.afterAppend limits id entries active.size more size message)
            (by simp [Cursor.fuel, Cursor.afterAppend, Cursor.consumeAppend, count])

def recordStep (limits : Stream.Limits) (input : KBytes) (fields : List Field) (before : Cursor)
    (size : Nat) (message : BatchMessage) : Step before :=
  match count : before.records with
  | 0 => .refused (.stream (.frame .batchLimit))
  | more + 1 =>
    match readRecordBody limits input fields before.bindings before.wire before.rows size message with
    | .error cause => .refused (.stream cause)
    | .ok none => .refused (.stream (.frame (.body (.malformed .batchLayout))))
    | .ok (some accepted) => .next (.record accepted.batch) (before.afterRecord accepted more)
        (by simp [Cursor.fuel, Cursor.afterRecord, Cursor.consumeRecord, count])

/-- Dispatch one original frame after debiting the metadata inspection bound.
The profile supplies the body decoders and active dictionary transition. -/
def stepUsing {α γ ε : Type} (limits : Stream.Limits) (before : Cursor α)
    (openFrame : Nat → Except Stream.Error (Option (Nat × BatchMessage)))
    (refuse : Many.Error → ε)
    (append : Nat → BatchMessage → Int → Bool → Step before γ ε)
    (record : Nat → BatchMessage → Step before γ ε) : Step before γ ε :=
  if recordFrameWork limits.ipc.fields > before.wire.work then .refused (refuse .workLimit)
  else
    match openFrame before.wire.offset with
    | .error cause => .refused (refuse (.frame cause))
    | .ok none => .marker
    | .ok (some (size, message)) =>
      match message.kind with
      | .dictionary id delta => append size message id delta
      | .record => record size message

def stepWith {α γ ε : Type} (limits : Stream.Limits) (input : KBytes) (before : Cursor α)
    (refuse : Many.Error → ε)
    (append : Nat → BatchMessage → Int → Bool → Step before γ ε)
    (record : Nat → BatchMessage → Step before γ ε) : Step before γ ε :=
  stepUsing limits before (Stream.Internal.readNext limits input) refuse append record

def step (limits : Stream.Limits) (input : KBytes) (fields : List Field) (before : Cursor) : Step before :=
  stepWith limits input before .stream (appendStep limits input before) (recordStep limits input fields before)

def finishWith {τ : Type} (input : KBytes) (wire : Many.Internal.Cursor)
    (eos : Nat → τ) (trailing : τ) : τ :=
  if wire.offset + 8 = input.len then eos wire.offset else trailing

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination :=
  finishWith input wire .eos (Cursor.fail wire (.stream (.frame .trailingBytes)))

def readTailWith {α γ ε τ : Type} (fail : Many.Internal.Cursor → ε → τ)
    (finish : Many.Internal.Cursor → τ) (step : (cursor : Cursor α) → Step cursor γ ε)
    (cursor : Cursor α) (reversed : List γ) : List γ × τ :=
  match step cursor with
  | .refused cause => (reversed.reverse, fail cursor.wire cause)
  | .marker => (reversed.reverse, finish cursor.wire)
  | .next event after _ => readTailWith fail finish step after (event :: reversed)
termination_by cursor.fuel

def readTail (limits : Stream.Limits) (input : KBytes) (fields : List Field) (cursor : Cursor)
    (reversed : List Event) : List Event × Termination :=
  readTailWith Cursor.fail (finish input) (step limits input fields) cursor reversed

def initialCursorWith {α β : Type} (limits : Limits) (pass : BasePass β) (bindings : α)
    (wire : Many.Internal.Cursor) : Cursor α :=
  ⟨bindings, wire, pass.entries, limits.many.stream.ipc.batches, limits.deltas, limits.many.stream.totalRows⟩

def initialCursor (limits : Limits) (pass : BasePass) (bindings : Bindings)
    (wire : Many.Internal.Cursor) : Cursor :=
  initialCursorWith limits pass bindings wire

def afterBases (limits : Limits) (input : KBytes) (fields : List Field) (pass : BasePass) :
    List Event × Termination :=
  match pass.failure with
  | some cause => ([], Cursor.fail pass.cursor (.stream cause))
  | none =>
    match prepare fields pass.seen.reverse pass.cursor (limits.many.stream.entries - pass.entries) with
    | .error cause => ([], Cursor.fail pass.cursor (.stream cause))
    | .ok (bindings, wire) =>
      readTail (forWidth limits.many fields.length) input fields (initialCursor limits pass bindings wire) []

def readAfterSchema (limits : Limits) (input : KBytes) (fields : List Field)
    (cursor : Many.Internal.Cursor) : Trace :=
  let narrow := forWidth limits.many fields.length
  let pass := readBases narrow input fields fields.length limits.many.stream.entries cursor []
  let result := afterBases limits input fields pass
  ⟨fields, pass.seen.reverse, result.1, result.2⟩

end Internal

/-- Read a full base for every declared ID, then allow only append updates.
Each record is interpreted with the active dictionaries at its own frame. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Many.Internal.openSchema limits.many input
  return Internal.readAfterSchema limits input fields cursor

open Many.Delta.Internal (Cursor Step)

/-- Every successful event refers to its original frame and the exact
dictionaries and budgets available at that byte boundary. -/
inductive EventWire (limits : Stream.Limits) (input : KBytes) (fields : List Field) (before : Cursor) :
    Event → Cursor → Prop
  | record {accepted more}
      (count : before.records = more + 1)
      (wire : Many.RecordStepWire limits input fields (Internal.snapshot before.bindings)
        before.wire before.rows accepted) :
      EventWire limits input fields before (.record accepted.batch) (before.afterRecord accepted more)
  | append {size message id values active more}
      (frame : MessageWire limits input before.wire.offset size message)
      (kind : message.kind = .dictionary id true)
      (found : Internal.lookupBinding id before.bindings = some active)
      (count : before.deltas = more + 1)
      (frameWork : Many.Internal.baseFrameWork limits.ipc.fields ≤ before.wire.work)
      (wire : Stream.Delta.ValuesWire (Internal.valueLimits limits before active.size) input
        (before.wire.offset + 8 + size) message active.size (Internal.valueWork limits before) values) :
      EventWire limits input fields before (.append id values)
        (before.afterAppend limits id values active.size more size message)

inductive TailWire (limits : Stream.Limits) (input : KBytes) (fields : List Field) :
    Cursor → List Event → Termination → Prop
  | refused {before cause} (failed : Internal.step limits input fields before = .refused cause) :
      TailWire limits input fields before [] (Cursor.fail before.wire cause)
  | marker {before} (envelope : EnvelopeWire limits.ipc input.toList before.wire.offset .eos) :
      TailWire limits input fields before [] (Internal.finish input before.wire)
  | next {before after event events stop}
      (wire : EventWire limits input fields before event after)
      (rest : TailWire limits input fields after events stop) :
      TailWire limits input fields before (event :: events) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List Field)
    (pass : Many.Internal.BasePass) (events : List Event) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = Cursor.fail pass.cursor (.stream cause)
  | none =>
    match Many.Internal.prepare fields pass.seen.reverse pass.cursor (limits.many.stream.entries - pass.entries) with
    | .error cause => events = [] ∧ stop = Cursor.fail pass.cursor (.stream cause)
    | .ok (bindings, wire) =>
      Many.BindingsMatch pass.seen.reverse fields bindings ∧
      TailWire (Many.Internal.forWidth limits.many fields.length) input fields
        (Internal.initialCursor limits pass bindings wire) events stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.many.stream.wireBytes
  source : input.wf = true
  distinct : (trace.fields.map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.many.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readDictionaryFields limits.many.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    Many.Internal.schemaWork trace.fields.length ≤ limits.many.work ∧
    Many.BasesWire (Many.Internal.forWidth limits.many trace.fields.length) input trace.fields
      trace.fields.length limits.many.stream.entries
      ⟨0, 8 + size, limits.many.work - Many.Internal.schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧ AfterBasesWire limits input trace.fields pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta

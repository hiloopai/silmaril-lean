module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta

open Many.Internal (BasePass bindingWork baseFrameWork forWidth readBasesWith recordFrameWork schemaWork)

abbrev Limits := Many.Delta.Limits

inductive Error where
  | stream (cause : Many.Error)
  | values (id : Int) (cause : Stream.Delta.Error)
  | mixed (cause : Values.Error)
  | replacement (id : Int)
  | deltaLimit
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

inductive Event where
  | append (id : Int) (values : TypedColumn)
  | record (batch : Batch)
  deriving DecidableEq, Repr

structure Trace where
  fields : List MixedValueField
  bases : Bases
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

def appendBases (id : Int) (added : Column) : Bases → Bases
  | [] => []
  | (key, values) :: rest =>
    if id = key then (key, { values with cells := values.cells ++ added }) :: rest
    else (key, values) :: appendBases id added rest

/-- Replay in stream order, retaining each dictionary's declared value type. -/
def replay (bases : Bases) : List Event → Bases
  | [] => bases
  | .append id values :: rest => replay (appendBases id values.cells bases) rest
  | .record _ :: rest => replay bases rest

namespace Internal

open Values.Internal (Binding)
open Many.Delta.Internal (Cursor Step appendWork finishWith initialCursorWith readTailWith stepWith valueLimits valueWork)

structure Active (fields : List MixedValueField) where
  bases : Bases
  bindings : {items : List (Binding bases) // items.map Binding.field = fields}

structure Slot where
  kind : Arrow.FieldType
  cells : Array (Option Value)

def activeAt {bases : Bases} (id : Int) :
    List (Binding bases) → Option {slot : Slot // bases.lookup id = some ⟨slot.kind, slot.cells.toList⟩}
  | [] => none
  | .plain _ :: rest => activeAt id rest
  | .dictionary field kind _ cells lookup :: rest =>
    if same : id = field.id then some ⟨⟨kind, cells⟩, same.symm ▸ lookup⟩
    else activeAt id rest

def bindAppend {fields : List MixedValueField} (before : Active fields) (id : Int) (values : TypedColumn) :
    Except Values.Error {after : Active fields // after.bases = appendBases id values.cells before.bases} := do
  let next := appendBases id values.cells before.bases
  let bindings ← Values.Internal.bindFields next fields
  return ⟨⟨next, bindings⟩, rfl⟩

/-- Work to refresh the typed bindings after an append. The named base's
copy work is charged separately. -/
def rebindWorkFor (width used added : Nat) : Nat := bindingWork width (used + added)

def rebindWorkUsing {α : Type} (limits : Stream.Limits) (before : Cursor α) (added : Nat) : Nat :=
  rebindWorkFor limits.ipc.fields (limits.entries - before.entries) added

def rebindWork {fields : List MixedValueField} (limits : Stream.Limits) (before : Cursor (Active fields))
    (added : Nat) : Nat :=
  rebindWorkUsing limits before added

/-- Admission for the shared typed transition. Copy and rebind work is
reserved before either body decoder expands the append. -/
structure AppendPlan {α : Type} (limits : Stream.Limits) (before : Cursor α) {fields : List MixedValueField}
    (active : Active fields) (id : Int) (delta : Bool) (added : Nat) where
  slot : {slot : Slot // active.bases.lookup id = some ⟨slot.kind, slot.cells.toList⟩}
  more : Nat
  count : before.deltas = more + 1
  isDelta : delta = true
  frameFits : baseFrameWork limits.ipc.fields ≤ before.wire.work
  rebindFits : rebindWorkUsing limits before added ≤ valueWork limits before
  valuesFit : Stream.Delta.Internal.checkValueBudget (valueLimits limits before slot.val.cells.size)
    slot.val.cells.size (valueWork limits before - rebindWorkUsing limits before added) added = .ok ()

def AppendPlan.work {α : Type} {limits : Stream.Limits} {before : Cursor α} {fields : List MixedValueField}
    {active : Active fields} {id : Int} {delta : Bool} {added : Nat}
    (plan : AppendPlan limits before active id delta added) : Nat :=
  appendWork limits.ipc.fields plan.slot.val.cells.size added + rebindWorkUsing limits before added

def checkAppend {α : Type} (limits : Stream.Limits) (before : Cursor α) {fields : List MixedValueField}
    (active : Active fields) (id : Int) (delta : Bool) (added : Nat) :
    Except Error (AppendPlan limits before active id delta added) := do
  let some slot := activeAt id active.bindings.val | throw (.stream (.unknownId id))
  if append : delta = true then
    if frameFits : baseFrameWork limits.ipc.fields ≤ before.wire.work then
      match count : before.deltas with
      | 0 => throw .deltaLimit
      | more + 1 =>
        if rebindFits : rebindWorkUsing limits before added ≤ valueWork limits before then
          match valuesFit : Stream.Delta.Internal.checkValueBudget (valueLimits limits before slot.val.cells.size)
              slot.val.cells.size (valueWork limits before - rebindWorkUsing limits before added) added with
          | .error cause => throw (.values id cause)
          | .ok () => return ⟨slot, more, count, append, frameFits, rebindFits, valuesFit⟩
        else throw (.stream .workLimit)
    else throw (.stream .workLimit)
  else throw (.replacement id)

def appendStep (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (before : Cursor (Active fields)) (size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) :
    Step before Event Error :=
  match checkAppend limits before before.bindings id delta message.metadata.rowCount with
  | .error cause => .refused cause
  | .ok plan =>
    match Values.Internal.readBase limits input (before.wire.offset + 8 + size) message plan.slot.val.kind with
    | .error cause => .refused (.values id (.stream cause))
    | .ok values =>
      match bindAppend before.bindings id values with
      | .error cause => .refused (.mixed cause)
      | .ok next =>
        .next (.append id values) (before.consumeAppend next.val plan.work plan.more size message)
          (by simp [Cursor.fuel, Cursor.consumeAppend, plan.count])

def recordStep (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (before : Cursor (Active fields)) (size : Nat) (message : BatchMessage) : Step before Event Error :=
  match count : before.records with
  | 0 => .refused (.stream (.frame .batchLimit))
  | more + 1 =>
    let rows := message.metadata.rowCount
    let work := recordFrameWork limits.ipc.fields + rowWork fields * rows
    if rows > before.rows then .refused (.stream (.frame .rowLimit))
    else if work > before.wire.work then .refused (.stream .workLimit)
    else
      match Values.Internal.decodeRecord limits input (before.wire.offset + 8 + size)
          before.bindings.bindings.val message with
      | .error cause => .refused (.mixed cause)
      | .ok batch =>
        let wire := before.wire.advance size message.bodyLength work
        .next (.record batch) (before.consumeRecord wire (before.rows - rows) more)
          (by simp [Cursor.fuel, Cursor.consumeRecord, count])

def step (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (before : Cursor (Active fields)) : Step before Event Error :=
  stepWith limits input before .stream (appendStep limits input before) (recordStep limits input before)

def fail (wire : Many.Internal.Cursor) (cause : Error) : Termination :=
  .failed wire.ordinal wire.offset cause

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination :=
  finishWith input wire .eos (fail wire (.stream (.frame .trailingBytes)))

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn) : List Event × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor (.stream cause))
  | none =>
    let bases := pass.seen.reverse
    match Values.Internal.prepare fields bases pass.cursor (limits.many.stream.entries - pass.entries) with
    | .error cause => ([], fail pass.cursor (.mixed cause))
    | .ok (bindings, wire) =>
      readTailWith fail (finish input) (step (forWidth limits.many fields.length) input)
        (initialCursorWith limits pass (Active.mk bases bindings) wire) []

end Internal

/-- Read one full typed base per schema ID, then append-only updates and
records in wire order. Each batch retains its original optional indices. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith readMixedValueFields dictionaryFields limits.many input
  let pass := readBasesWith (Values.Internal.nextBase (forWidth limits.many fields.length) input fields)
    (dictionaryFields fields).length limits.many.stream.entries cursor []
  let (events, stop) := Internal.afterBases limits input fields pass
  return ⟨fields, pass.seen.reverse, events, stop⟩

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Internal (Active)
open Many.Delta.Internal (Cursor appendWork initialCursorWith)

/-- Successful events retain their original bytes, active dictionaries, and
budget debits at the frame boundary. -/
inductive EventWire (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (before : Cursor (Active fields)) : Event → Cursor (Active fields) → Prop
  | record {size message batch more}
      (frame : MessageWire limits input before.wire.offset size message)
      (kind : message.kind = .record)
      (original : RecordWire input (before.wire.offset + 8 + size) fields before.bindings.bases message batch)
      (count : before.records = more + 1)
      (rows : message.metadata.rowCount ≤ before.rows)
      (work : recordFrameWork limits.ipc.fields + rowWork fields * message.metadata.rowCount ≤ before.wire.work) :
      EventWire limits input before (.record batch)
        (before.consumeRecord (before.wire.advance size message.bodyLength
          (recordFrameWork limits.ipc.fields + rowWork fields * message.metadata.rowCount))
          (before.rows - message.metadata.rowCount) more)
  | append {size message id values active more} {next : Active fields}
      (frame : MessageWire limits input before.wire.offset size message)
      (kind : message.kind = .dictionary id true)
      (found : before.bindings.bases.lookup id = some active)
      (same : values.kind = active.kind)
      (original : Stream.ColumnWire input (before.wire.offset + 8 + size) message (baseField active.kind) values.cells)
      (count : before.deltas = more + 1)
      (entries : message.metadata.rowCount ≤ before.entries)
      (work : appendWork limits.ipc.fields active.cells.length message.metadata.rowCount +
        Internal.rebindWork limits before message.metadata.rowCount ≤ before.wire.work)
      (updated : next.bases = appendBases id values.cells before.bindings.bases) :
      EventWire limits input before (.append id values)
        (before.consumeAppend next (appendWork limits.ipc.fields active.cells.length message.metadata.rowCount +
          Internal.rebindWork limits before message.metadata.rowCount) more size message)

inductive TailWire (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField} :
    Cursor (Active fields) → List Event → Termination → Prop
  | refused {before cause} (failed : Internal.step limits input before = .refused cause) :
      TailWire limits input before [] (Internal.fail before.wire cause)
  | marker {before} (marker : EnvelopeWire limits.ipc input.toList before.wire.offset .eos) :
      TailWire limits input before [] (Internal.finish input before.wire)
  | next {before after event events stop} (wire : EventWire limits input before event after)
      (rest : TailWire limits input after events stop) :
      TailWire limits input before (event :: events) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn) (events : List Event) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = Internal.fail pass.cursor (.stream cause)
  | none =>
    let bases := pass.seen.reverse
    match Values.Internal.prepare fields bases pass.cursor (limits.many.stream.entries - pass.entries) with
    | .error cause => events = [] ∧ stop = Internal.fail pass.cursor (.mixed cause)
    | .ok (bindings, wire) =>
      TailWire (forWidth limits.many fields.length) input
        (initialCursorWith limits pass (Active.mk bases bindings) wire) events stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.many.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.many.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readMixedValueFields limits.many.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.many.work ∧
    BasesWire (forWidth limits.many trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length limits.many.stream.entries
      ⟨0, 8 + size, limits.many.work - schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧ AfterBasesWire limits input trace.fields pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta

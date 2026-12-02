module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement

open Many.Internal (BasePass baseFrameWork bindingWork forWidth readBasesWith recordFrameWork schemaWork)

abbrev Limits := Many.Replacement.Limits
abbrev Update := Many.Replacement.Update

inductive Error where
  | lifecycle (cause : Many.Replacement.Error)
  | mixed (cause : Values.Error)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

abbrev Generations := List (Int × Nat)

inductive Event where
  | dictionary (id : Int) (update : Update) (values : TypedColumn)
  | record (generations : Generations) (batch : Batch)
  deriving DecidableEq, Repr

structure Trace where
  advertised : Bool
  fields : List MixedValueField
  bases : Bases
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

structure Snapshot where
  bases : Bases
  generations : Generations

def modifyId {α : Type} (id : Int) (f : α → α) : List (Int × α) → List (Int × α)
  | [] => []
  | (key, value) :: rest =>
    if id = key then (key, f value) :: rest else (key, value) :: modifyId id f rest

def Snapshot.advance (snapshot : Snapshot) (id : Int) (update : Update) (values : TypedColumn) : Snapshot :=
  ⟨modifyId id (fun base => { base with cells := update.values base.cells values.cells }) snapshot.bases,
   modifyId id update.generation snapshot.generations⟩

def Snapshot.generation (snapshot : Snapshot) (id : Int) : Nat :=
  (snapshot.generations.lookup id).getD 0

def initial (fields : List MixedValueField) (bases : Bases) : Snapshot :=
  ⟨bases, (dictionaryFields fields).map (fun field => (field.id, 0))⟩

/-- Replay dictionary updates in wire order. A completed record does not
change the dictionaries or their generation tags. -/
def replay (snapshot : Snapshot) : List Event → Snapshot
  | [] => snapshot
  | .dictionary id update values :: rest => replay (snapshot.advance id update values) rest
  | .record _ _ :: rest => replay snapshot rest

namespace Internal

open Values.Internal (Binding)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Internal (Slot activeAt)
open Many.Delta.Internal (Cursor Step finishWith readTailWith stepWith)
open Many.Replacement.Internal (baseCapacity baseError entriesUsed featureRequired generationExhausted
  remainingEntries updateWork valueLimitsFor)

structure Active (fields : List MixedValueField) where
  snapshot : Snapshot
  bindings : {items : List (Binding snapshot.bases) // items.map Binding.field = fields}
  decoded : Nat

def bindUpdate {fields : List MixedValueField} (before : Active fields) (id : Int)
    (update : Update) (values : TypedColumn) (count : Nat) :
    Except Values.Error {after : Active fields // after.snapshot = before.snapshot.advance id update values ∧
      after.decoded = before.decoded - count} := do
  let snapshot := before.snapshot.advance id update values
  let bindings ← Values.Internal.bindFields snapshot.bases fields
  return ⟨⟨snapshot, bindings, before.decoded - count⟩, rfl, rfl⟩

def initialCursor {fields : List MixedValueField} (limits : Limits) (pass : BasePass TypedColumn)
    (bindings : {items : List (Binding pass.seen.reverse) // items.map Binding.field = fields})
    (wire : Many.Internal.Cursor) : Cursor (Active fields) :=
  let used := entriesUsed limits pass
  let active : Active fields := ⟨initial fields pass.seen.reverse, bindings, limits.decodedEntries - used⟩
  ⟨active, wire, limits.many.stream.entries - used, limits.many.stream.ipc.batches,
    limits.updates, limits.many.stream.totalRows⟩

def rebindWorkFor (limits : Stream.Limits) (entries : Nat) (update : Update) (current count : Nat) : Nat :=
  bindingWork limits.ipc.fields (limits.entries - remainingEntries update entries current count)

def rebindWork {fields : List MixedValueField} (limits : Stream.Limits) (before : Cursor (Active fields))
    (update : Update) (current count : Nat) : Nat :=
  rebindWorkFor limits before.entries update current count

def consumeUpdate {fields : List MixedValueField} (limits : Stream.Limits)
    (before : Cursor (Active fields)) (after : Active fields) (update : Update)
    (current more size : Nat) (message : BatchMessage) : Cursor (Active fields) :=
  let count := message.metadata.rowCount
  { before with
    bindings := after
    wire := before.wire.advance size message.bodyLength
      (updateWork limits.ipc.fields current count + rebindWork limits before update current count)
    entries := remainingEntries update before.entries current count
    deltas := more }

/-- Admit a typed update before reading its body. Only active entry capacity
can be reclaimed when a full replacement retires slots. -/
structure UpdatePlan {α : Type} (limits : Stream.Limits) (before : Cursor α)
    {fields : List MixedValueField} (active : Active fields) (advertised : Bool)
    (highest : Nat) (id : Int) (delta : Bool) (added : Nat) where
  slot : {slot : Slot // active.snapshot.bases.lookup id = some ⟨slot.kind, slot.cells.toList⟩}
  more : Nat
  count : before.deltas = more + 1
  feature : featureRequired delta advertised = false
  generation : generationExhausted delta (active.snapshot.generation id) highest = false
  frameFits : baseFrameWork limits.ipc.fields ≤ before.wire.work
  rebindFits : rebindWorkFor limits before.entries (Stream.Replacement.Update.ofDelta delta) slot.val.cells.size added ≤
    before.wire.work - baseFrameWork limits.ipc.fields
  valuesFit : Stream.Replacement.Internal.checkValueBudget (valueLimitsFor limits before.entries slot.val.cells.size)
    ((Stream.Replacement.Update.ofDelta delta).retained slot.val.cells.size) slot.val.cells.size active.decoded
    (before.wire.work - baseFrameWork limits.ipc.fields -
      rebindWorkFor limits before.entries (Stream.Replacement.Update.ofDelta delta) slot.val.cells.size added) added = .ok ()

def UpdatePlan.work {α : Type} {limits : Stream.Limits} {before : Cursor α} {fields : List MixedValueField}
    {active : Active fields} {advertised : Bool} {highest : Nat} {id : Int} {delta : Bool} {added : Nat}
    (plan : UpdatePlan limits before active advertised highest id delta added) : Nat :=
  updateWork limits.ipc.fields plan.slot.val.cells.size added +
    rebindWorkFor limits before.entries (Stream.Replacement.Update.ofDelta delta) plan.slot.val.cells.size added

def checkUpdate {α : Type} (limits : Stream.Limits) (before : Cursor α) {fields : List MixedValueField}
    (active : Active fields) (advertised : Bool) (highest : Nat) (id : Int) (delta : Bool) (added : Nat) :
    Except Many.Replacement.Error (UpdatePlan limits before active advertised highest id delta added) := do
  let some slot := activeAt id active.bindings.val | throw (.stream (.unknownId id))
  if feature : featureRequired delta advertised then throw (.replacementFeature id)
  else if generation : generationExhausted delta (active.snapshot.generation id) highest then
    throw (.generationLimit id)
  else if frameFits : baseFrameWork limits.ipc.fields ≤ before.wire.work then
    match count : before.deltas with
    | 0 => throw .updateLimit
    | more + 1 =>
      let current := slot.val.cells.size
      let update := Stream.Replacement.Update.ofDelta delta
      let reserve := rebindWorkFor limits before.entries update current added
      let available := before.wire.work - baseFrameWork limits.ipc.fields
      if rebindFits : reserve ≤ available then
        match valuesFit : Stream.Replacement.Internal.checkValueBudget (valueLimitsFor limits before.entries current)
            (update.retained current) current active.decoded (available - reserve) added with
        | .error cause => throw (.values id cause)
        | .ok () => return ⟨slot, more, count, Bool.eq_false_iff.mpr feature, Bool.eq_false_iff.mpr generation,
            frameFits, rebindFits, valuesFit⟩
      else throw (.stream .workLimit)
  else throw (.stream .workLimit)

def updateStep (limits : Stream.Limits) (input : KBytes) (advertised : Bool) (highest : Nat)
    {fields : List MixedValueField} (before : Cursor (Active fields))
    (size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) : Step before Event Error :=
  match checkUpdate limits before before.bindings advertised highest id delta message.metadata.rowCount with
  | .error cause => .refused (.lifecycle cause)
  | .ok plan =>
    let update := Stream.Replacement.Update.ofDelta delta
    match Values.Internal.readBase limits input (before.wire.offset + 8 + size) message plan.slot.val.kind with
    | .error cause => .refused (.lifecycle (.values id (.stream cause)))
    | .ok values =>
      match bindUpdate before.bindings id update values message.metadata.rowCount with
      | .error cause => .refused (.mixed cause)
      | .ok next =>
        .next (.dictionary id update values)
          (consumeUpdate limits before next.val update plan.slot.val.cells.size plan.more size message)
          (by simp [Cursor.fuel, consumeUpdate, plan.count])

def recordStep (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (before : Cursor (Active fields)) (size : Nat) (message : BatchMessage) : Step before Event Error :=
  match count : before.records with
  | 0 => .refused (.lifecycle (.stream (.frame .batchLimit)))
  | more + 1 =>
    let rows := message.metadata.rowCount
    let work := recordFrameWork limits.ipc.fields + rowWork fields * rows
    if rows > before.rows then .refused (.lifecycle (.stream (.frame .rowLimit)))
    else if work > before.wire.work then .refused (.lifecycle (.stream .workLimit))
    else
      match Values.Internal.decodeRecord limits input (before.wire.offset + 8 + size)
          before.bindings.bindings.val message with
      | .error cause => .refused (.mixed cause)
      | .ok batch =>
        let wire := before.wire.advance size message.bodyLength work
        .next (.record before.bindings.snapshot.generations batch)
          (before.consumeRecord wire (before.rows - rows) more)
          (by simp [Cursor.fuel, Cursor.consumeRecord, count])

def step (limits : Stream.Limits) (input : KBytes) (advertised : Bool) (highest : Nat)
    {fields : List MixedValueField} (before : Cursor (Active fields)) : Step before Event Error :=
  stepWith limits input before (.lifecycle ∘ .stream) (updateStep limits input advertised highest before)
    (recordStep limits input before)

def fail (wire : Many.Internal.Cursor) (cause : Error) : Termination :=
  .failed wire.ordinal wire.offset cause

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination :=
  finishWith input wire .eos (fail wire (.lifecycle (.stream (.frame .trailingBytes))))

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedValueField) (advertised : Bool)
    (pass : BasePass TypedColumn) : List Event × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor (.lifecycle (baseError limits cause)))
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse pass.cursor (entriesUsed limits pass) with
    | .error cause => ([], fail pass.cursor (.mixed cause))
    | .ok (bindings, wire) =>
      readTailWith fail (finish input) (step (forWidth limits.many fields.length) input advertised limits.generations)
        (initialCursor limits pass bindings wire) []

end Internal

/-- Read full typed bases before any record or update. A full update requires
the Schema replacement feature and advances only the named generation. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let ((advertised, fields), cursor) ← Mixed.Internal.openSchemaAs (readMixedValueFieldsFor true) Prod.snd
    dictionaryFields limits.many input
  let pass := readBasesWith (Values.Internal.nextBase (forWidth limits.many fields.length) input fields)
    (dictionaryFields fields).length (Many.Replacement.Internal.baseCapacity limits) cursor []
  let (events, stop) := Internal.afterBases limits input fields advertised pass
  return ⟨advertised, fields, pass.seen.reverse, events, stop⟩

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Internal
  (Active consumeUpdate initialCursor rebindWork)
open Many.Delta.Internal (Cursor)
open Many.Replacement.Internal (baseCapacity baseError entriesUsed updateWork featureRequired generationExhausted)

/-- Each accepted event retains its original frame and active snapshot. -/
inductive EventWire (limits : Stream.Limits) (input : KBytes) (advertised : Bool) (highest : Nat)
    {fields : List MixedValueField} (before : Cursor (Active fields)) : Event → Cursor (Active fields) → Prop
  | record {size message batch more}
      (frame : MessageWire limits input before.wire.offset size message)
      (kind : message.kind = .record)
      (original : RecordWire input (before.wire.offset + 8 + size) fields before.bindings.snapshot.bases message batch)
      (count : before.records = more + 1)
      (rows : message.metadata.rowCount ≤ before.rows)
      (work : recordFrameWork limits.ipc.fields + rowWork fields * message.metadata.rowCount ≤ before.wire.work) :
      EventWire limits input advertised highest before (.record before.bindings.snapshot.generations batch)
        (before.consumeRecord (before.wire.advance size message.bodyLength
          (recordFrameWork limits.ipc.fields + rowWork fields * message.metadata.rowCount))
          (before.rows - message.metadata.rowCount) more)
  | dictionary {size message id delta values active more} {next : Active fields}
      (frame : MessageWire limits input before.wire.offset size message)
      (kind : message.kind = .dictionary id delta)
      (found : before.bindings.snapshot.bases.lookup id = some active)
      (feature : featureRequired delta advertised = false)
      (generation : generationExhausted delta (before.bindings.snapshot.generation id) highest = false)
      (same : values.kind = active.kind)
      (original : Stream.ColumnWire input (before.wire.offset + 8 + size) message (baseField active.kind) values.cells)
      (count : before.deltas = more + 1)
      (entries : (Stream.Replacement.Update.ofDelta delta).retained active.cells.length +
        message.metadata.rowCount ≤ before.entries + active.cells.length)
      (decoded : message.metadata.rowCount ≤ before.bindings.decoded)
      (work : updateWork limits.ipc.fields active.cells.length message.metadata.rowCount +
        rebindWork limits before (Stream.Replacement.Update.ofDelta delta) active.cells.length
          message.metadata.rowCount ≤ before.wire.work)
      (remainingDecode : next.decoded = before.bindings.decoded - message.metadata.rowCount)
      (updated : next.snapshot = before.bindings.snapshot.advance id (Stream.Replacement.Update.ofDelta delta) values) :
      EventWire limits input advertised highest before (.dictionary id (Stream.Replacement.Update.ofDelta delta) values)
        (consumeUpdate limits before next (Stream.Replacement.Update.ofDelta delta) active.cells.length more size message)

inductive TailWire (limits : Stream.Limits) (input : KBytes) (advertised : Bool) (highest : Nat)
    {fields : List MixedValueField} : Cursor (Active fields) → List Event → Termination → Prop
  | refused {before cause} (failed : Internal.step limits input advertised highest before = .refused cause) :
      TailWire limits input advertised highest before [] (Internal.fail before.wire cause)
  | marker {before} (marker : EnvelopeWire limits.ipc input.toList before.wire.offset .eos) :
      TailWire limits input advertised highest before [] (Internal.finish input before.wire)
  | next {before after event events stop} (wire : EventWire limits input advertised highest before event after)
      (rest : TailWire limits input advertised highest after events stop) :
      TailWire limits input advertised highest before (event :: events) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedValueField) (advertised : Bool)
    (pass : BasePass TypedColumn) (events : List Event) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = Internal.fail pass.cursor (.lifecycle (baseError limits cause))
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse pass.cursor (entriesUsed limits pass) with
    | .error cause => events = [] ∧ stop = Internal.fail pass.cursor (.mixed cause)
    | .ok (bindings, wire) =>
      TailWire (forWidth limits.many fields.length) input advertised limits.generations
        (initialCursor limits pass bindings wire) events stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.many.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.many.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readMixedValueFieldsFor true limits.many.stream.ipc (input.slice 8 size) = .ok (trace.advertised, trace.fields) ∧
    schemaWork trace.fields.length ≤ limits.many.work ∧
    BasesWire (forWidth limits.many trace.fields.length) input trace.fields (dictionaryFields trace.fields).length
      (baseCapacity limits) ⟨0, 8 + size, limits.many.work - schemaWork trace.fields.length⟩ [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields trace.advertised pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement

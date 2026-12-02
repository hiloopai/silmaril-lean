module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Defs

/-! Bounded flat typed BUFFER/ZSTD streams with appends and replacements. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement

open Values (Batch Bases TypedColumn baseField dictionaryFields rowWork)
open Values.Replacement (Event initial)
open Values.Replacement.Internal (Active UpdatePlan checkUpdate bindUpdate)
open Many.Internal (BasePass forWidth schemaWork)
open Many.Delta.Internal (Cursor Step finishWith readTailWith)
open Many.Replacement.Internal (baseCapacity baseError entriesUsedWith remainingEntries)
open BodyCompression (ExpandedBuffer)
open BodyCompression.Stream (Budget)

structure Limits where
  zstd : Zstd.Limits := {}
  updates : Nat := 4096
  decodedEntries : Nat := 1024 * 1024
  /-- Highest generation number per ID. Generation zero is the initial full base. -/
  generations : Nat := 4096
  deriving Repr

inductive Error where
  | lifecycle (cause : Many.Replacement.Error)
  | mixed (cause : Values.Error)
  | codec (cause : Zstd.Error)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  advertised : Bool
  compressedBody : Bool
  fields : List MixedValueField
  bases : Bases
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

namespace Internal

open Values.Internal (Binding)
open Compressed.Delta.Internal (prepareBindings readDictionary)
open Zstd.Delta.Internal (codec)

def lifecycle (limits : Limits) : Values.Replacement.Limits :=
  ⟨limits.zstd.typed, limits.updates, limits.decodedEntries, limits.generations⟩

def schema (limits : Limits) := BodyCompression.readMixedValueReplacementSchema limits.zstd.body.schemaNameBytes

structure State (fields : List MixedValueField) where
  active : Active fields
  physical : Nat
  budget : Budget

def State.withCodec {fields : List MixedValueField} (active : Active fields) (next : Zstd.Internal.State) :
    State fields :=
  ⟨active, next.physical, next.budget⟩

def decoder {fields : List MixedValueField} (before : Cursor (State fields)) : Zstd.Internal.State :=
  ⟨before.wire, before.bindings.physical, before.bindings.budget⟩

def commitUpdate {fields : List MixedValueField} (before : Cursor (State fields)) (active : Active fields)
    (next : Zstd.Internal.State) (update : Values.Replacement.Update) (current added more : Nat) :
    Cursor (State fields) :=
  { before with
    bindings := State.withCodec active next
    wire := next.cursor
    entries := remainingEntries update before.entries current added
    deltas := more }

def commitRecord {fields : List MixedValueField} (before : Cursor (State fields)) (next : Zstd.Internal.State)
    (rows more : Nat) : Cursor (State fields) :=
  { before.consumeRecord next.cursor rows more with bindings := State.withCodec before.bindings.active next }

def updateStep (limits : Limits) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State fields)) (size : Nat) (message : BatchMessage)
    (id : Int) (delta : Bool) : Step before Event Error :=
  let added := message.metadata.rowCount
  match checkUpdate ipc before before.bindings.active advertised limits.generations id delta added with
  | .error cause => .refused (.lifecycle cause)
  | .ok plan =>
    let update := Stream.Replacement.Update.ofDelta delta
    match readDictionary (codec limits.zstd) ipc input plan.slot.val.kind (decoder before) plan.work size message with
    | .error cause => .refused (.codec cause)
    | .ok (values, next) =>
      match bindUpdate before.bindings.active id update values added with
      | .error cause => .refused (.mixed cause)
      | .ok active =>
        .next (.dictionary id update values)
          (commitUpdate before active.val next update plan.slot.val.cells.size added plan.more)
          (by simp [Cursor.fuel, commitUpdate, plan.count])

def recordStep (limits : Limits) (ipc : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (State fields)) (size : Nat) (message : BatchMessage) :
    Step before Event Error :=
  match count : before.records with
  | 0 => .refused (.lifecycle (.stream (.frame .batchLimit)))
  | more + 1 =>
    match Compressed.Internal.readRecord (Zstd.Internal.profile limits.zstd) ipc input
        before.bindings.active.bindings.val (rowWork fields) before.rows (decoder before) size message with
    | .error cause => .refused (.codec cause)
    | .ok accepted =>
      .next (.record before.bindings.active.snapshot.generations accepted.batch)
        (commitRecord before accepted.next accepted.rows more)
        (by simp [Cursor.fuel, commitRecord, Cursor.consumeRecord, count])

def step (limits : Limits) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State fields)) : Step before Event Error :=
  Compressed.Delta.Internal.stepWith (codec limits.zstd) ipc input before (.lifecycle ∘ .stream)
    (updateStep limits ipc input advertised before) (recordStep limits ipc input before)

def fail (wire : Many.Internal.Cursor) (cause : Error) : Termination :=
  .failed wire.ordinal wire.offset cause

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination :=
  finishWith input wire .eos (fail wire (.lifecycle (.stream (.frame .trailingBytes))))

def initialTail (limits : Limits) (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error)
    {fields : List MixedValueField}
    (bindings : {items : List (Binding pass.seen.reverse) // items.map Binding.field = fields})
    (wire : Many.Internal.Cursor) : Cursor (State fields) :=
  let used := entriesUsedWith (lifecycle limits) pass
  let active := ⟨initial fields pass.seen.reverse, bindings, limits.decodedEntries - used⟩
  let typed := limits.zstd.typed.stream
  ⟨State.withCodec active pass.cursor, wire, typed.entries - used, typed.ipc.batches, limits.updates, typed.totalRows⟩

def baseFailure (limits : Limits) : Zstd.Error → Error
  | .typed (.stream cause) => .lifecycle (baseError (lifecycle limits) cause)
  | cause => .codec cause

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedValueField) (advertised : Bool)
    (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error) : List Event × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor.cursor (baseFailure limits cause))
  | none =>
    match prepareBindings (codec limits.zstd) fields pass (entriesUsedWith (lifecycle limits) pass) with
    | .error cause => ([], fail pass.cursor.cursor (.mixed cause))
    | .ok (bindings, wire) =>
      readTailWith fail (finish input) (step limits (forWidth limits.zstd.typed fields.length) input advertised)
        (initialTail limits pass bindings wire) []

end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Internal (State decoder commitUpdate commitRecord initialTail lifecycle fail finish baseFailure)
open Compressed.Delta.Internal (prepareBindings)
open Zstd.Delta.Internal (codec)

/-- Decode each record using the active dictionary generation at its frame.
Full updates require DICTIONARY_REPLACEMENT. Appends can be interleaved. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (((advertised, compressed), fields), cursor) ← Mixed.Internal.openSchemaAs (Internal.schema limits)
    Prod.snd dictionaryFields limits.zstd.typed input
  let pass := Compressed.Delta.Internal.readBases (codec limits.zstd) limits.zstd.typed input fields
    (baseCapacity (lifecycle limits)) cursor
  let (events, stop) := Internal.afterBases limits input fields advertised pass
  return ⟨advertised, compressed, fields, pass.seen.reverse, events, stop⟩

/-- An accepted dictionary update or record with its original compressed
wire buffers, snapshot transition and remaining allowance. -/
inductive EventWire (limits : Limits) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State fields)) : Event → Cursor (State fields) → Prop
  | dictionary {size message id delta values logical next active}
      (plan : UpdatePlan ipc before before.bindings.active advertised limits.generations id delta message.metadata.rowCount)
      (frame : Stream.MessageWireUsing readZstdBatchMessage ipc input before.wire.offset size message)
      (kind : message.kind = .dictionary id delta)
      (same : values.kind = plan.slot.val.kind)
      (column : Compressed.BaseColumnWire ExpandedBuffer.bytes values.kind message.metadata.nodes logical values.cells)
      (body : (Zstd.Internal.spec limits.zstd).body input [baseField plan.slot.val.kind]
        (decoder before) plan.work size message logical)
      (advanced : (Zstd.Internal.spec limits.zstd).next input [baseField plan.slot.val.kind]
        (decoder before) plan.work size message logical next)
      (remainingDecode : active.decoded = before.bindings.active.decoded - message.metadata.rowCount)
      (updated : active.snapshot =
        before.bindings.active.snapshot.advance id (Stream.Replacement.Update.ofDelta delta) values) :
      EventWire limits ipc input advertised before (.dictionary id (Stream.Replacement.Update.ofDelta delta) values)
        (commitUpdate before active next (Stream.Replacement.Update.ofDelta delta)
          plan.slot.val.cells.size message.metadata.rowCount plan.more)
  | record {accepted more} (count : before.records = more + 1)
      (original : Compressed.RecordWire (Zstd.Internal.profile limits.zstd) (Zstd.Internal.spec limits.zstd) ipc input
        (before.bindings.active.bindings.val.map Values.Internal.Binding.field) before.bindings.active.snapshot.bases
        (rowWork fields) before.rows (decoder before) accepted) :
      EventWire limits ipc input advertised before (.record before.bindings.active.snapshot.generations accepted.batch)
        (commitRecord before accepted.next accepted.rows more)

inductive TailWire (limits : Limits) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} : Cursor (State fields) → List Event → Termination → Prop
  | refused {before cause} (failed : Internal.step limits ipc input advertised before = .refused cause) :
      TailWire limits ipc input advertised before [] (fail before.wire cause)
  | marker {before} (marker : EnvelopeWire ipc.ipc input.toList before.wire.offset .eos)
      (accepted : Internal.step limits ipc input advertised before = .marker) :
      TailWire limits ipc input advertised before [] (finish input before.wire)
  | next {before after event events stop} (wire : EventWire limits ipc input advertised before event after)
      (rest : TailWire limits ipc input advertised after events stop) :
      TailWire limits ipc input advertised before (event :: events) stop

/-- The last inspected frame either refuses at the current cursor or is EOS
at that cursor. The finish check also refuses bytes after an EOS marker. -/
def EndAt (limits : Limits) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (cursor : Cursor (State fields)) (stop : Termination) : Prop :=
  match Internal.step limits ipc input advertised cursor with
  | .refused cause => stop = fail cursor.wire cause
  | .marker => stop = finish input cursor.wire
  | .next .. => False

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedValueField) (advertised : Bool)
    (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error) (events : List Event) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = fail pass.cursor.cursor (baseFailure limits cause)
  | none =>
    match prepareBindings (codec limits.zstd) fields pass (entriesUsedWith (lifecycle limits) pass) with
    | .error cause => events = [] ∧ stop = fail pass.cursor.cursor (.mixed cause)
    | .ok (bindings, wire) =>
      TailWire limits (forWidth limits.zstd.typed fields.length) input advertised (initialTail limits pass bindings wire)
        events stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.zstd.typed.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.zstd.typed.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    Internal.schema limits limits.zstd.typed.stream.ipc (input.slice 8 size) =
      .ok ((trace.advertised, trace.compressedBody), trace.fields) ∧
    schemaWork trace.fields.length ≤ limits.zstd.typed.work ∧
    Compressed.BasesWire (Zstd.Internal.profile limits.zstd) (Zstd.Internal.spec limits.zstd)
      (forWidth limits.zstd.typed trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length (baseCapacity (lifecycle limits))
      (Zstd.Internal.initial limits.zstd ⟨0, 8 + size, limits.zstd.typed.work - schemaWork trace.fields.length⟩)
      [] pass ∧ trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields trace.advertised pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement

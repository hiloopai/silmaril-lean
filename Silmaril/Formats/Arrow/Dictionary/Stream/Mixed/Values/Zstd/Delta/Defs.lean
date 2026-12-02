module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs

/-! Bounded typed V5 BUFFER/ZSTD streams with full bases and append-only updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

open Values.Delta (Event replay)
open Many.Internal (BasePass BaseStep forWidth readBasesWith schemaWork)
open Many.Delta.Internal (Cursor Step readTailWith stepUsing finishWith)
open Values.Delta.Internal (Active checkAppend bindAppend)
open BodyCompression (ExpandedBuffer)
open BodyCompression.Stream (Budget)

structure Limits where
  zstd : Zstd.Limits := {}
  deltas : Nat := 4096
  deriving Repr

inductive Error where
  | lifecycle (cause : Values.Delta.Error)
  | codec (cause : Zstd.Error)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List MixedValueField
  bases : Bases
  events : List Event
  termination : Termination
  deriving DecidableEq, Repr

namespace Internal

structure ActiveState (fields : List MixedValueField) where
  active : Active fields
  physical : Nat
  budget : Budget

def ActiveState.withCodec {fields : List MixedValueField} (active : Active fields)
    (state : Zstd.Internal.State) : ActiveState fields :=
  ⟨active, state.physical, state.budget⟩

def decoder {fields : List MixedValueField} (before : Cursor (ActiveState fields)) : Zstd.Internal.State :=
  ⟨before.wire, before.bindings.physical, before.bindings.budget⟩

def commitAppend {fields : List MixedValueField} (before : Cursor (ActiveState fields))
    (active : Active fields) (next : Zstd.Internal.State) (added more : Nat) : Cursor (ActiveState fields) :=
  { before with
    bindings := ActiveState.withCodec active next
    wire := next.cursor
    entries := before.entries - added
    deltas := more }

def commitRecord {fields : List MixedValueField} (before : Cursor (ActiveState fields))
    (next : Zstd.Internal.State) (rows more : Nat) : Cursor (ActiveState fields) :=
  { before.consumeRecord next.cursor rows more with bindings := ActiveState.withCodec before.bindings.active next }

def appendStep (limits : Zstd.Limits) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState fields))
    (size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) : Step before Event Error :=
  match checkAppend frameLimits before before.bindings.active id delta message.metadata.rowCount with
  | .error cause => .refused (.lifecycle cause)
  | .ok plan =>
    let kind := plan.slot.val.kind
    match Zstd.Internal.expandStep limits frameLimits.ipc input [baseField kind] (decoder before)
        plan.work size message with
    | .error cause => .refused (.codec cause)
    | .ok (logical, next) =>
      match Compressed.Internal.decodeBase ExpandedBuffer.bytes Zstd.Error.typed
          kind message.metadata.nodes logical with
      | .error cause => .refused (.codec cause)
      | .ok values =>
        match bindAppend before.bindings.active id values with
        | .error cause => .refused (.lifecycle (.mixed cause))
        | .ok active =>
          .next (.append id values) (commitAppend before active.val next message.metadata.rowCount plan.more)
            (by simp [Cursor.fuel, commitAppend, plan.count])

def recordStep (limits : Zstd.Limits) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState fields))
    (size : Nat) (message : BatchMessage) : Step before Event Error :=
  match count : before.records with
  | 0 => .refused (.lifecycle (.stream (.frame .batchLimit)))
  | more + 1 =>
    match Compressed.Internal.readRecord (Zstd.Internal.profile limits) frameLimits input
        before.bindings.active.bindings.val (rowWork fields) before.rows (decoder before) size message with
    | .error cause => .refused (.codec cause)
    | .ok accepted =>
      .next (.record accepted.batch) (commitRecord before accepted.next accepted.rows more)
        (by simp [Cursor.fuel, commitRecord, Cursor.consumeRecord, count])

def step (limits : Zstd.Limits) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState fields)) : Step before Event Error :=
  stepUsing frameLimits before (Stream.Internal.readNextUsing readZstdBatchMessage frameLimits input)
    (.lifecycle ∘ .stream) (appendStep limits frameLimits input before) (recordStep limits frameLimits input before)

def fail (wire : Many.Internal.Cursor) (cause : Error) : Termination :=
  .failed wire.ordinal wire.offset cause

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination :=
  finishWith input wire .eos (fail wire (.lifecycle (.stream (.frame .trailingBytes))))

def initialTail (limits : Limits) (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error)
    {fields : List MixedValueField} (active : Active fields) (wire : Many.Internal.Cursor) :
    Cursor (ActiveState fields) :=
  ⟨ActiveState.withCodec active pass.cursor, wire, pass.entries,
    limits.zstd.typed.stream.ipc.batches, limits.deltas, limits.zstd.typed.stream.totalRows⟩

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error) : List Event × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor.cursor (.codec cause))
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse pass.cursor.cursor
        (limits.zstd.typed.stream.entries - pass.entries) with
    | .error cause => ([], fail pass.cursor.cursor (.lifecycle (.mixed cause)))
    | .ok (bindings, wire) =>
      readTailWith fail (finish input) (step limits.zstd (forWidth limits.zstd.typed fields.length) input)
        (initialTail limits pass ⟨pass.seen.reverse, bindings⟩ wire) []

end Internal

/-- Read one full typed base per declared ID and observe the append/record
prefix with each record interpreted at its own dictionary snapshot. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith (Zstd.Internal.readSchema limits.zstd)
    dictionaryFields limits.zstd.typed input
  let pass := readBasesWith (Compressed.Internal.nextBase (Zstd.Internal.profile limits.zstd)
    (forWidth limits.zstd.typed fields.length) input fields)
    (dictionaryFields fields).length limits.zstd.typed.stream.entries (Zstd.Internal.initial limits.zstd cursor) []
  let (events, stop) := Internal.afterBases limits input fields pass
  return ⟨fields, pass.seen.reverse, events, stop⟩

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Internal
open Values.Delta.Internal (AppendPlan)
open Values.Internal (Binding)

/-- The completed event carries the exact codec and typed dictionary
transition at its own original frame. -/
inductive EventWire (limits : Zstd.Limits) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState fields)) :
    Event → Cursor (ActiveState fields) → Prop
  | append {size message id delta values logical next active}
      (plan : AppendPlan frameLimits before before.bindings.active id delta message.metadata.rowCount)
      (frame : Stream.MessageWireUsing readZstdBatchMessage frameLimits input before.wire.offset size message)
      (kind : message.kind = .dictionary id true)
      (same : values.kind = plan.slot.val.kind)
      (original : Compressed.BaseColumnWire ExpandedBuffer.bytes values.kind message.metadata.nodes logical values.cells)
      (body : (Zstd.Internal.spec limits).body input [baseField plan.slot.val.kind]
        (decoder before) plan.work size message logical)
      (advanced : (Zstd.Internal.spec limits).next input [baseField plan.slot.val.kind]
        (decoder before) plan.work size message logical next)
      (updated : active.bases = Values.Delta.appendBases id values.cells before.bindings.active.bases) :
      EventWire limits frameLimits input before (.append id values)
        (commitAppend before active next message.metadata.rowCount plan.more)
  | record {accepted more} (count : before.records = more + 1)
      (original : Zstd.RecordWire limits frameLimits input
        (before.bindings.active.bindings.val.map Binding.field) before.bindings.active.bases
        (rowWork fields) before.rows (decoder before) accepted) :
      EventWire limits frameLimits input before (.record accepted.batch)
        (commitRecord before accepted.next accepted.rows more)

inductive TailWire (limits : Zstd.Limits) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} : Cursor (ActiveState fields) → List Event → Termination → Prop
  | refused {before cause} (failed : Internal.step limits frameLimits input before = .refused cause) :
      TailWire limits frameLimits input before [] (fail before.wire cause)
  | marker {before} (marker : EnvelopeWire frameLimits.ipc input.toList before.wire.offset .eos) :
      TailWire limits frameLimits input before [] (finish input before.wire)
  | next {before after event events stop} (wire : EventWire limits frameLimits input before event after)
      (rest : TailWire limits frameLimits input after events stop) :
      TailWire limits frameLimits input before (event :: events) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error) (events : List Event) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = fail pass.cursor.cursor (.codec cause)
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse pass.cursor.cursor
        (limits.zstd.typed.stream.entries - pass.entries) with
    | .error cause => events = [] ∧ stop = fail pass.cursor.cursor (.lifecycle (.mixed cause))
    | .ok (bindings, wire) =>
      TailWire limits.zstd (forWidth limits.zstd.typed fields.length) input
        (initialTail limits pass ⟨pass.seen.reverse, bindings⟩ wire) events stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.zstd.typed.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.zstd.typed.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    Zstd.Internal.readSchema limits.zstd limits.zstd.typed.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.zstd.typed.work ∧
    Compressed.BasesWire (Zstd.Internal.profile limits.zstd) (Zstd.Internal.spec limits.zstd)
      (forWidth limits.zstd.typed trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length limits.zstd.typed.stream.entries
      (Zstd.Internal.initial limits.zstd ⟨0, 8 + size, limits.zstd.typed.work - schemaWork trace.fields.length⟩)
      [] pass ∧ trace.bases = pass.seen.reverse ∧ AfterBasesWire limits input trace.fields pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

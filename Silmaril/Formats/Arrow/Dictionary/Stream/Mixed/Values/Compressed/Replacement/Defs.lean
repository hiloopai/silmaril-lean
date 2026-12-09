module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Defs

/-! Shared bounded typed per-buffer compression with appends and replacements. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement

open Values (Batch Bases TypedColumn baseField dictionaryFields rowWork)
open Values.Replacement (Event initial)
open Values.Replacement.Internal (Active UpdatePlan checkUpdate bindUpdate)
open Many.Internal (BasePass forWidth schemaWork)
open Many.Delta.Internal (Cursor Step finishWith readTailWith)
open Many.Replacement.Internal (baseCapacity baseError entriesUsedWith remainingEntries)

structure Profile (σ β ε τ ρ : Type) where
  codec : Compressed.Delta.Codec σ β ε τ ρ
  lifecycle : Values.Replacement.Limits
  schema : Arrow.Limits → KBytes → Except Arrow.Error ((Bool × Bool) × List MixedValueField)
  streamError : ε → Option Many.Error

variable {σ β ε τ ρ : Type}

inductive Error (ε : Type) where
  | lifecycle (cause : Many.Replacement.Error)
  | mixed (cause : Values.Error)
  | codec (cause : ε)
  deriving DecidableEq, Repr

inductive Termination (ε : Type) where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error ε)
  deriving DecidableEq, Repr

structure Trace (ε : Type) where
  advertised : Bool
  compressedBody : Bool
  fields : List MixedValueField
  bases : Bases
  events : List Event
  termination : Termination ε
  deriving DecidableEq, Repr

namespace Internal

open Values.Internal (Binding)
open Compressed.Delta.Internal (prepareBindings readDictionary)
structure State (ρ : Type) (fields : List MixedValueField) where
  active : Active fields
  physical : Nat
  budget : ρ

def State.withCodec (codec : Compressed.Delta.Codec σ β ε τ ρ) {fields : List MixedValueField}
    (active : Active fields) (next : σ) : State ρ fields :=
  ⟨active, codec.physical next, codec.budget next⟩

def decoder (codec : Compressed.Delta.Codec σ β ε τ ρ) {fields : List MixedValueField}
    (before : Cursor (State ρ fields)) : σ :=
  codec.resume before.wire before.bindings.physical before.bindings.budget

def commitUpdate (codec : Compressed.Delta.Codec σ β ε τ ρ) {fields : List MixedValueField}
    (before : Cursor (State ρ fields)) (active : Active fields)
    (next : σ) (update : Values.Replacement.Update) (current added more : Nat) : Cursor (State ρ fields) :=
  { before with
    bindings := State.withCodec codec active next
    wire := codec.profile.cursor next
    entries := remainingEntries update before.entries current added
    deltas := more }

def commitRecord (codec : Compressed.Delta.Codec σ β ε τ ρ) {fields : List MixedValueField}
    (before : Cursor (State ρ fields)) (next : σ) (rows more : Nat) : Cursor (State ρ fields) :=
  { before.consumeRecord (codec.profile.cursor next) rows more with
    bindings := State.withCodec codec before.bindings.active next }

def updateStep (profile : Profile σ β ε τ ρ) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State ρ fields)) (size : Nat) (message : BatchMessage)
    (id : Int) (delta : Bool) : Step before Event (Error ε) :=
  let added := message.metadata.rowCount
  match checkUpdate ipc before before.bindings.active advertised profile.lifecycle.generations id delta added with
  | .error cause => .refused (.lifecycle cause)
  | .ok plan =>
    let update := Stream.Replacement.Update.ofDelta delta
    match readDictionary profile.codec ipc input plan.slot.val.kind (decoder profile.codec before) plan.work size message with
    | .error cause => .refused (.codec cause)
    | .ok (values, next) =>
      match bindUpdate before.bindings.active id update values added with
      | .error cause => .refused (.mixed cause)
      | .ok active =>
        .next (.dictionary id update values)
          (commitUpdate profile.codec before active.val next update plan.slot.val.cells.size added plan.more)
          (by simp [Cursor.fuel, commitUpdate, plan.count])

def recordStep (profile : Profile σ β ε τ ρ) (ipc : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (State ρ fields)) (size : Nat) (message : BatchMessage) :
    Step before Event (Error ε) :=
  match count : before.records with
  | 0 => .refused (.lifecycle (.stream (.frame .batchLimit)))
  | more + 1 =>
    match Compressed.Internal.readRecord profile.codec.profile ipc input
        before.bindings.active.bindings.val (rowWork fields) before.rows (decoder profile.codec before) size message with
    | .error cause => .refused (.codec cause)
    | .ok accepted =>
      .next (.record before.bindings.active.snapshot.generations accepted.batch)
        (commitRecord profile.codec before accepted.next accepted.rows more)
        (by simp [Cursor.fuel, commitRecord, Cursor.consumeRecord, count])

def step (profile : Profile σ β ε τ ρ) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State ρ fields)) : Step before Event (Error ε) :=
  Compressed.Delta.Internal.stepWith profile.codec ipc input before (.lifecycle ∘ .stream)
    (updateStep profile ipc input advertised before) (recordStep profile ipc input before)

def fail (wire : Many.Internal.Cursor) (cause : Error ε) : Termination ε :=
  .failed wire.ordinal wire.offset cause

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination ε :=
  finishWith input wire .eos (fail wire (.lifecycle (.stream (.frame .trailingBytes))))

def initialTail (profile : Profile σ β ε τ ρ) (pass : BasePass TypedColumn σ ε)
    {fields : List MixedValueField}
    (bindings : {items : List (Binding pass.seen.reverse) // items.map Binding.field = fields})
    (wire : Many.Internal.Cursor) : Cursor (State ρ fields) :=
  let used := entriesUsedWith profile.lifecycle pass
  let active := ⟨initial fields pass.seen.reverse, bindings, profile.lifecycle.decodedEntries - used⟩
  let typed := profile.lifecycle.many.stream
  ⟨State.withCodec profile.codec active pass.cursor, wire, typed.entries - used, typed.ipc.batches, profile.lifecycle.updates, typed.totalRows⟩

def baseFailure (profile : Profile σ β ε τ ρ) (cause : ε) : Error ε :=
  match profile.streamError cause with
  | some error => .lifecycle (baseError profile.lifecycle error)
  | none => .codec cause

def afterBases (profile : Profile σ β ε τ ρ) (input : KBytes) (fields : List MixedValueField) (advertised : Bool)
    (pass : BasePass TypedColumn σ ε) : List Event × Termination ε :=
  match pass.failure with
  | some cause => ([], fail (profile.codec.profile.cursor pass.cursor) (baseFailure profile cause))
  | none =>
    match prepareBindings profile.codec fields pass (entriesUsedWith profile.lifecycle pass) with
    | .error cause => ([], fail (profile.codec.profile.cursor pass.cursor) (.mixed cause))
    | .ok (bindings, wire) =>
      readTailWith fail (finish input) (step profile (forWidth profile.lifecycle.many fields.length) input advertised)
        (initialTail profile pass bindings wire) []

end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Internal (State decoder commitUpdate commitRecord initialTail fail finish baseFailure)
open Compressed.Delta.Internal (prepareBindings)

/-- Decode each record using the active dictionary generation at its frame.
Full updates require DICTIONARY_REPLACEMENT. Appends can be interleaved. -/
def read (profile : Profile σ β ε τ ρ) (input : KBytes) : Except Many.OpenError (Trace ε) := do
  let (((advertised, compressed), fields), cursor) ← Mixed.Internal.openSchemaAs profile.schema
    Prod.snd dictionaryFields profile.lifecycle.many input
  let pass := Compressed.Delta.Internal.readBases profile.codec profile.lifecycle.many input fields
    (baseCapacity profile.lifecycle) cursor
  let (events, stop) := Internal.afterBases profile input fields advertised pass
  return ⟨advertised, compressed, fields, pass.seen.reverse, events, stop⟩

/-- An accepted dictionary update or record with its original compressed
wire buffers, snapshot transition and remaining allowance. -/
inductive EventWire (profile : Profile σ β ε τ ρ) (spec : Compressed.WireSpec σ β)
    (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State ρ fields)) : Event → Cursor (State ρ fields) → Prop
  | dictionary {size message id delta values logical next active}
      (plan : UpdatePlan ipc before before.bindings.active advertised profile.lifecycle.generations id delta message.metadata.rowCount)
      (frame : Stream.MessageWireUsing profile.codec.profile.parse ipc input before.wire.offset size message)
      (kind : message.kind = .dictionary id delta)
      (same : values.kind = plan.slot.val.kind)
      (column : Compressed.BaseColumnWire profile.codec.profile.bytes values.kind message.metadata.nodes logical values.cells)
      (body : spec.body input [baseField plan.slot.val.kind]
        (decoder profile.codec before) plan.work size message logical)
      (advanced : spec.next input [baseField plan.slot.val.kind]
        (decoder profile.codec before) plan.work size message logical next)
      (remainingDecode : active.decoded = before.bindings.active.decoded - message.metadata.rowCount)
      (updated : active.snapshot =
        before.bindings.active.snapshot.advance id (Stream.Replacement.Update.ofDelta delta) values) :
      EventWire profile spec ipc input advertised before (.dictionary id (Stream.Replacement.Update.ofDelta delta) values)
        (commitUpdate profile.codec before active next (Stream.Replacement.Update.ofDelta delta)
          plan.slot.val.cells.size message.metadata.rowCount plan.more)
  | record {accepted more} (count : before.records = more + 1)
      (original : Compressed.RecordWire profile.codec.profile spec ipc input
        (before.bindings.active.bindings.val.map Values.Internal.Binding.field) before.bindings.active.snapshot.bases
        (rowWork fields) before.rows (decoder profile.codec before) accepted) :
      EventWire profile spec ipc input advertised before (.record before.bindings.active.snapshot.generations accepted.batch)
        (commitRecord profile.codec before accepted.next accepted.rows more)

inductive TailWire (profile : Profile σ β ε τ ρ) (spec : Compressed.WireSpec σ β)
    (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} : Cursor (State ρ fields) → List Event → Termination ε → Prop
  | refused {before cause} (failed : Internal.step profile ipc input advertised before = .refused cause) :
      TailWire profile spec ipc input advertised before [] (fail before.wire cause)
  | marker {before} (marker : EnvelopeWire ipc.ipc input.toList before.wire.offset .eos)
      (accepted : Internal.step profile ipc input advertised before = .marker) :
      TailWire profile spec ipc input advertised before [] (finish input before.wire)
  | next {before after event events stop} (wire : EventWire profile spec ipc input advertised before event after)
      (rest : TailWire profile spec ipc input advertised after events stop) :
      TailWire profile spec ipc input advertised before (event :: events) stop

/-- The last inspected frame either refuses at the current cursor or is EOS
at that cursor. The finish check also refuses bytes after an EOS marker. -/
def EndAt (profile : Profile σ β ε τ ρ) (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (cursor : Cursor (State ρ fields)) (stop : Termination ε) : Prop :=
  match Internal.step profile ipc input advertised cursor with
  | .refused cause => stop = fail cursor.wire cause
  | .marker => stop = finish input cursor.wire
  | .next .. => False

def AfterBasesWire (profile : Profile σ β ε τ ρ) (spec : Compressed.WireSpec σ β)
    (input : KBytes) (fields : List MixedValueField) (advertised : Bool)
    (pass : BasePass TypedColumn σ ε) (events : List Event) (stop : Termination ε) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = fail (profile.codec.profile.cursor pass.cursor) (baseFailure profile cause)
  | none =>
    match prepareBindings profile.codec fields pass (entriesUsedWith profile.lifecycle pass) with
    | .error cause => events = [] ∧ stop = fail (profile.codec.profile.cursor pass.cursor) (.mixed cause)
    | .ok (bindings, wire) =>
      TailWire profile spec (forWidth profile.lifecycle.many fields.length) input advertised (initialTail profile pass bindings wire)
        events stop

structure TraceWire (profile : Profile σ β ε τ ρ) (spec : Compressed.WireSpec σ β)
    (input : KBytes) (trace : Trace ε) : Prop where
  wireBound : input.len ≤ profile.lifecycle.many.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire profile.lifecycle.many.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    profile.schema profile.lifecycle.many.stream.ipc (input.slice 8 size) =
      .ok ((trace.advertised, trace.compressedBody), trace.fields) ∧
    schemaWork trace.fields.length ≤ profile.lifecycle.many.work ∧
    Compressed.BasesWire profile.codec.profile spec
      (forWidth profile.lifecycle.many trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length (baseCapacity profile.lifecycle)
      (profile.codec.initial ⟨0, 8 + size, profile.lifecycle.many.work - schemaWork trace.fields.length⟩)
      [] pass ∧ trace.bases = pass.seen.reverse ∧
    AfterBasesWire profile spec input trace.fields trace.advertised pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement

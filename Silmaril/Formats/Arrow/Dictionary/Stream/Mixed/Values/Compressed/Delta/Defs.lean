module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs

/-! Shared typed V5 append-only traversal for checked per-buffer codecs. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta

open Values.Delta (Event replay)
open Many.Internal (BasePass BaseStep forWidth readBasesWith schemaWork)
open Many.Delta.Internal (Cursor Step readTailWith finishWith)
open Values.Delta.Internal (Active checkAppend bindAppend)

/-- Bridge the lifecycle cursor and the codec's remaining physical and
expansion allowances. The lifecycle owns the shared wire cursor. -/
structure Codec (σ β ε τ ρ : Type) where
  profile : Compressed.Profile σ β ε τ
  initial : Many.Internal.Cursor → σ
  physical : σ → Nat
  budget : σ → ρ
  resume : Many.Internal.Cursor → Nat → ρ → σ
  cursor_resume : ∀ wire physical budget, profile.cursor (resume wire physical budget) = wire

structure Limits (σ β ε τ ρ : Type) where
  codec : Codec σ β ε τ ρ
  typed : Values.Limits
  deltas : Nat

inductive Error (ε : Type) where
  | lifecycle (cause : Values.Delta.Error)
  | codec (cause : ε)
  deriving DecidableEq, Repr

inductive Termination (ε : Type) where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error ε)
  deriving DecidableEq, Repr

structure Trace (ε : Type) where
  fields : List MixedValueField
  bases : Bases
  events : List Event
  termination : Termination ε
  deriving DecidableEq, Repr

variable {σ β ε τ ρ : Type}

namespace Internal

/-- The codec owns physical and logical accounting. The lifecycle supplies
the typed layout and reserves its structural work before expansion. -/
def readDictionary (codec : Codec σ β ε τ ρ) (frameLimits : Stream.Limits) (input : KBytes)
    (kind : Arrow.FieldType) (state : σ) (work size : Nat) (message : BatchMessage) :
    Except ε (TypedColumn × σ) := do
  let (logical, next) ← codec.profile.expand frameLimits.ipc input [baseField kind] state work size message
  let values ← Compressed.Internal.decodeBase codec.profile.bytes codec.profile.typedError
    kind message.metadata.nodes logical
  return (values, next)

def readBases (codec : Codec σ β ε τ ρ) (typed : Values.Limits) (input : KBytes)
    (fields : List MixedValueField) (entries : Nat) (cursor : Many.Internal.Cursor) :
    BasePass TypedColumn σ ε :=
  readBasesWith (Compressed.Internal.nextBase codec.profile (forWidth typed fields.length) input fields)
    (dictionaryFields fields).length entries (codec.initial cursor) []

def prepareBindings (codec : Codec σ β ε τ ρ) (fields : List MixedValueField)
    (pass : BasePass TypedColumn σ ε) (used : Nat) :=
  Values.Internal.prepare fields pass.seen.reverse (codec.profile.cursor pass.cursor) used

def stepWith {α γ δ : Type} (codec : Codec σ β ε τ ρ) (frameLimits : Stream.Limits) (input : KBytes)
    (before : Cursor α) (refuse : Many.Error → δ)
    (update : Nat → BatchMessage → Int → Bool → Step before γ δ)
    (record : Nat → BatchMessage → Step before γ δ) : Step before γ δ :=
  Many.Delta.Internal.stepUsing frameLimits before
    (Stream.Internal.readNextUsing codec.profile.parse frameLimits input) refuse update record

structure ActiveState (ρ : Type) (fields : List MixedValueField) where
  active : Active fields
  physical : Nat
  budget : ρ

def ActiveState.withCodec (codec : Codec σ β ε τ ρ) {fields : List MixedValueField}
    (active : Active fields) (state : σ) : ActiveState ρ fields :=
  ⟨active, codec.physical state, codec.budget state⟩

def decoder (codec : Codec σ β ε τ ρ) {fields : List MixedValueField}
    (before : Cursor (ActiveState ρ fields)) : σ :=
  codec.resume before.wire before.bindings.physical before.bindings.budget

def commitAppend (codec : Codec σ β ε τ ρ) {fields : List MixedValueField}
    (before : Cursor (ActiveState ρ fields))
    (active : Active fields) (next : σ) (added more : Nat) : Cursor (ActiveState ρ fields) :=
  { before with
    bindings := ActiveState.withCodec codec active next
    wire := codec.profile.cursor next
    entries := before.entries - added
    deltas := more }

def commitRecord (codec : Codec σ β ε τ ρ) {fields : List MixedValueField}
    (before : Cursor (ActiveState ρ fields))
    (next : σ) (rows more : Nat) : Cursor (ActiveState ρ fields) :=
  { before.consumeRecord (codec.profile.cursor next) rows more with
    bindings := ActiveState.withCodec codec before.bindings.active next }

def appendStep (codec : Codec σ β ε τ ρ) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState ρ fields))
    (size : Nat) (message : BatchMessage) (id : Int) (delta : Bool) : Step before Event (Error ε) :=
  match checkAppend frameLimits before before.bindings.active id delta message.metadata.rowCount with
  | .error cause => .refused (.lifecycle cause)
  | .ok plan =>
    match readDictionary codec frameLimits input plan.slot.val.kind (decoder codec before) plan.work size message with
    | .error cause => .refused (.codec cause)
    | .ok (values, next) =>
      match bindAppend before.bindings.active id values with
      | .error cause => .refused (.lifecycle (.mixed cause))
      | .ok active =>
        .next (.append id values) (commitAppend codec before active.val next message.metadata.rowCount plan.more)
          (by simp [Cursor.fuel, commitAppend, plan.count])

def recordStep (codec : Codec σ β ε τ ρ) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState ρ fields))
    (size : Nat) (message : BatchMessage) : Step before Event (Error ε) :=
  match count : before.records with
  | 0 => .refused (.lifecycle (.stream (.frame .batchLimit)))
  | more + 1 =>
    match Compressed.Internal.readRecord codec.profile frameLimits input
        before.bindings.active.bindings.val (rowWork fields) before.rows (decoder codec before) size message with
    | .error cause => .refused (.codec cause)
    | .ok accepted =>
      .next (.record accepted.batch) (commitRecord codec before accepted.next accepted.rows more)
        (by simp [Cursor.fuel, commitRecord, Cursor.consumeRecord, count])

def step (codec : Codec σ β ε τ ρ) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState ρ fields)) : Step before Event (Error ε) :=
  stepWith codec frameLimits input before
    (.lifecycle ∘ .stream) (appendStep codec frameLimits input before) (recordStep codec frameLimits input before)

def fail (wire : Many.Internal.Cursor) (cause : Error ε) : Termination ε :=
  .failed wire.ordinal wire.offset cause

def finish (input : KBytes) (wire : Many.Internal.Cursor) : Termination ε :=
  finishWith input wire .eos (fail wire (.lifecycle (.stream (.frame .trailingBytes))))

def initialTail (limits : Limits σ β ε τ ρ) (pass : BasePass TypedColumn σ ε)
    {fields : List MixedValueField} (active : Active fields) (wire : Many.Internal.Cursor) :
    Cursor (ActiveState ρ fields) :=
  ⟨ActiveState.withCodec limits.codec active pass.cursor, wire, pass.entries,
    limits.typed.stream.ipc.batches, limits.deltas, limits.typed.stream.totalRows⟩

def afterBases (limits : Limits σ β ε τ ρ) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn σ ε) : List Event × Termination ε :=
  match pass.failure with
  | some cause => ([], fail (limits.codec.profile.cursor pass.cursor) (.codec cause))
  | none =>
    match prepareBindings limits.codec fields pass (limits.typed.stream.entries - pass.entries) with
    | .error cause => ([], fail (limits.codec.profile.cursor pass.cursor) (.lifecycle (.mixed cause)))
    | .ok (bindings, wire) =>
      readTailWith fail (finish input) (step limits.codec (forWidth limits.typed fields.length) input)
        (initialTail limits pass ⟨pass.seen.reverse, bindings⟩ wire) []

end Internal

/-- Read one full typed base per declared ID and observe the append/record
prefix with each record interpreted at its own dictionary snapshot. -/
def read (limits : Limits σ β ε τ ρ) (input : KBytes) : Except Many.OpenError (Trace ε) := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith limits.codec.profile.schema
    dictionaryFields limits.typed input
  let pass := Internal.readBases limits.codec limits.typed input fields limits.typed.stream.entries cursor
  let (events, stop) := Internal.afterBases limits input fields pass
  return ⟨fields, pass.seen.reverse, events, stop⟩

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Internal
open Values.Delta.Internal (AppendPlan)
open Values.Internal (Binding)

/-- The completed event carries the exact codec and typed dictionary
transition at its own original frame. -/
inductive EventWire (codec : Codec σ β ε τ ρ) (spec : Compressed.WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState ρ fields)) :
    Event → Cursor (ActiveState ρ fields) → Prop
  | append {size message id delta values logical next active}
      (plan : AppendPlan frameLimits before before.bindings.active id delta message.metadata.rowCount)
      (frame : Stream.MessageWireUsing codec.profile.parse frameLimits input before.wire.offset size message)
      (kind : message.kind = .dictionary id true)
      (same : values.kind = plan.slot.val.kind)
      (original : Compressed.BaseColumnWire codec.profile.bytes values.kind message.metadata.nodes logical values.cells)
      (body : spec.body input [baseField plan.slot.val.kind]
        (decoder codec before) plan.work size message logical)
      (advanced : spec.next input [baseField plan.slot.val.kind]
        (decoder codec before) plan.work size message logical next)
      (updated : active.bases = Values.Delta.appendBases id values.cells before.bindings.active.bases) :
      EventWire codec spec frameLimits input before (.append id values)
        (commitAppend codec before active next message.metadata.rowCount plan.more)
  | record {accepted more} (count : before.records = more + 1)
      (original : Compressed.RecordWire codec.profile spec frameLimits input
        (before.bindings.active.bindings.val.map Binding.field) before.bindings.active.bases
        (rowWork fields) before.rows (decoder codec before) accepted) :
      EventWire codec spec frameLimits input before (.record accepted.batch)
        (commitRecord codec before accepted.next accepted.rows more)

inductive TailWire (codec : Codec σ β ε τ ρ) (spec : Compressed.WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} : Cursor (ActiveState ρ fields) → List Event → Termination ε → Prop
  | refused {before cause} (failed : Internal.step codec frameLimits input before = .refused cause) :
      TailWire codec spec frameLimits input before [] (fail before.wire cause)
  | marker {before} (marker : EnvelopeWire frameLimits.ipc input.toList before.wire.offset .eos) :
      TailWire codec spec frameLimits input before [] (finish input before.wire)
  | next {before after event events stop} (wire : EventWire codec spec frameLimits input before event after)
      (rest : TailWire codec spec frameLimits input after events stop) :
      TailWire codec spec frameLimits input before (event :: events) stop

def AfterBasesWire (limits : Limits σ β ε τ ρ) (spec : Compressed.WireSpec σ β) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn σ ε) (events : List Event) (stop : Termination ε) : Prop :=
  match pass.failure with
  | some cause => events = [] ∧ stop = fail (limits.codec.profile.cursor pass.cursor) (.codec cause)
  | none =>
    match prepareBindings limits.codec fields pass (limits.typed.stream.entries - pass.entries) with
    | .error cause => events = [] ∧ stop = fail (limits.codec.profile.cursor pass.cursor) (.lifecycle (.mixed cause))
    | .ok (bindings, wire) =>
      TailWire limits.codec spec (forWidth limits.typed fields.length) input
        (initialTail limits pass ⟨pass.seen.reverse, bindings⟩ wire) events stop

structure TraceWire (limits : Limits σ β ε τ ρ) (spec : Compressed.WireSpec σ β) (input : KBytes) (trace : Trace ε) : Prop where
  wireBound : input.len ≤ limits.typed.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.typed.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    limits.codec.profile.schema limits.typed.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.typed.work ∧
    Compressed.BasesWire limits.codec.profile spec
      (forWidth limits.typed trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length limits.typed.stream.entries
      (limits.codec.initial ⟨0, 8 + size, limits.typed.work - schemaWork trace.fields.length⟩)
      [] pass ∧ trace.bases = pass.seen.reverse ∧ AfterBasesWire limits spec input trace.fields pass trace.events trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta

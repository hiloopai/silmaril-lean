module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values (Batch Bases TypedColumn baseField rowWork bufferIndex ColumnsWireUsing)
open Stream.Mixed.Values.Delta (Event replay)
open Stream.Mixed.Values.Zstd.Delta
open Stream.Mixed.Values.Zstd.Delta.Internal
open Stream.Many.Internal (BasePass forWidth recordFrameWork)
open Stream.Many.Delta.Internal (Cursor Step stepUsing readTailWith)
open Stream.Mixed.Values.Zstd (BodyWire)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open BodyCompression (ExpandedBuffer)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (IndexCellWireWith)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private def StepWire (limits : Stream.Mixed.Values.Zstd.Limits) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState fields)) : Step before Event Error → Prop
  | .refused _ => True
  | .marker => EnvelopeWire frameLimits.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire limits frameLimits input before event after

private theorem append_step_wire {limits : Stream.Mixed.Values.Zstd.Limits} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {before : Cursor (ActiveState fields)}
    {size : Nat} {message : BatchMessage} {id : Int} {delta : Bool}
    (wf : input.wf = true)
    (frame : Stream.MessageWireUsing readZstdBatchMessage frameLimits input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire limits frameLimits input before (appendStep limits frameLimits input before size message id delta) := by
  unfold appendStep
  split
  · trivial
  rename_i plan _
  have originalKind := plan.isDelta ▸ kind
  dsimp only
  split
  · trivial
  rename_i logical next expanded
  split
  · trivial
  rename_i values decoded
  split
  · trivial
  rename_i active _
  obtain ⟨body, advanced⟩ := Stream.Mixed.Values.Zstd.Internal.expand_sound limits wf expanded
  obtain ⟨same, column⟩ := Stream.Mixed.Values.Compressed.decode_base_wire decoded
  exact .append plan frame originalKind same (same.symm ▸ column) body advanced active.property

private theorem record_step_wire {limits : Stream.Mixed.Values.Zstd.Limits} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {before : Cursor (ActiveState fields)}
    {size : Nat} {message : BatchMessage} (wf : input.wf = true)
    (frame : Stream.MessageWireUsing readZstdBatchMessage frameLimits input before.wire.offset size message)
    (kind : message.kind = .record) :
    StepWire limits frameLimits input before (recordStep limits frameLimits input before size message) := by
  unfold recordStep
  split
  · trivial
  rename_i more count
  split
  · trivial
  rename_i accepted decoded
  exact .record count (Stream.Mixed.Values.Compressed.read_record_wire
    (Stream.Mixed.Values.Zstd.Internal.expand_sound limits) wf frame kind decoded)

private theorem step_wire {limits : Stream.Mixed.Values.Zstd.Limits} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {before : Cursor (ActiveState fields)} (wf : input.wf = true) :
    StepWire limits frameLimits input before (step limits frameLimits input before) := by
  unfold step stepUsing
  split
  · trivial
  split
  · trivial
  · rename_i opened
    exact Stream.Internal.eos_using_wire wf opened
  · rename_i size message opened
    have source := Stream.Internal.next_using_wire wf opened
    split
    · rename_i kind
      exact append_step_wire wf source kind
    · rename_i kind
      exact record_step_wire wf source kind

private theorem tail_wire {limits : Stream.Mixed.Values.Zstd.Limits} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} (wf : input.wf = true)
    (before : Cursor (ActiveState fields)) (reversed : List Event) :
    let result := readTailWith fail (finish input) (step limits frameLimits input) before reversed
    ∃ events, result.1 = reversed.reverse ++ events ∧ TailWire limits frameLimits input before events result.2 := by
  dsimp only
  rw [readTailWith]
  have wire := step_wire (limits := limits) (frameLimits := frameLimits) (before := before) wf
  cases stepped : step limits frameLimits input before with
  | refused cause => exact ⟨[], by simp, .refused stepped⟩
  | marker =>
    rw [stepped] at wire
    exact ⟨[], by simp, .marker wire⟩
  | next event after smaller =>
    rw [stepped] at wire
    obtain ⟨events, order, rest⟩ := tail_wire wf after (event :: reversed)
    exact ⟨event :: events, by simpa [List.append_assoc] using order, .next wire rest⟩
termination_by before.fuel

private theorem after_bases_wire {limits : Limits} {input : KBytes} {fields : List MixedValueField}
    {pass : BasePass TypedColumn Stream.Mixed.Values.Zstd.Internal.State Stream.Mixed.Values.Zstd.Error}
    (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : Stream.Mixed.Values.Internal.prepare fields pass.seen.reverse pass.cursor.cursor
        (limits.zstd.typed.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      obtain ⟨events, order, tail⟩ := tail_wire (limits := limits.zstd)
        (frameLimits := forWidth limits.zstd.typed fields.length) wf
        (initialTail limits pass ⟨pass.seen.reverse, bindings⟩ cursor) []
      simpa [order] using tail

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Stream.Mixed.Values.Zstd.Delta.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Stream.Mixed.Values.Zstd.Delta.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Stream.Mixed.Internal.open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Stream.Mixed.Values.Compressed.bases_wire (Stream.Mixed.Values.Zstd.Internal.expand_sound limits.zstd)
      wf _ _ _ _, rfl, after_bases_wire wf⟩

private theorem event_after {limits : Stream.Mixed.Values.Zstd.Limits} {frameLimits : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {before after : Cursor (ActiveState fields)} {event : Event}
    (wire : EventWire limits frameLimits input before event after) :
    after.bindings.active.bases = replay before.bindings.active.bases [event] := by
  cases wire with
  | record => rfl
  | append _ _ _ _ _ _ _ updated => exact updated

private theorem tail_event {limits : Stream.Mixed.Values.Zstd.Limits} {frameLimits : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {initial : Cursor (ActiveState fields)}
    {earlier later : List Event} {event : Event} {stop : Termination}
    (wire : TailWire limits frameLimits input initial (earlier ++ event :: later) stop) :
    ∃ (before after : Cursor (ActiveState fields)), before.bindings.active.bases = replay initial.bindings.active.bases earlier ∧
      EventWire limits frameLimits input before event after := by
  induction earlier generalizing initial with
  | nil =>
    cases wire with
    | next event _ => exact ⟨_, _, rfl, event⟩
  | cons first rest ih =>
    cases wire with
    | next accepted suffix =>
      obtain ⟨before, after, snapshot, event⟩ := ih suffix
      have transition := event_after accepted
      exact ⟨before, after, by cases first <;> simpa only [transition, replay] using snapshot, event⟩

theorem event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.zstd (forWidth limits.zstd.typed trace.fields.length) input before event after := by
  obtain ⟨_, pass, _, _, _, _, _, bases, after⟩ := wire.schema
  unfold AfterBasesWire at after
  split at after
  · rw [after.1] at events
    simp at events
  · cases prepared : Stream.Mixed.Values.Internal.prepare trace.fields pass.seen.reverse pass.cursor.cursor
        (limits.zstd.typed.stream.entries - pass.entries) with
    | error cause =>
      rw [prepared] at after
      rw [after.1] at events
      simp at events
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      rw [prepared, events] at after
      have original := tail_event after
      simpa only [initialTail, ActiveState.withCodec, ← bases] using original

theorem base_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Zstd.BaseWire limits.zstd (forWidth limits.zstd.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values := by
  obtain ⟨_, pass, _, _, _, _, bases, exactBases, _⟩ := wire.schema
  exact Stream.Mixed.Values.Compressed.base_member bases
    (by simpa only [exactBases, List.mem_reverse] using member) (by simp)

theorem record_preserved {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ (state : Stream.Mixed.Values.Zstd.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List ExpandedBuffer) (charge : BodyCompression.Stream.Budget),
      Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
        input state.cursor.offset size message ∧ message.kind = .record ∧
      BodyWire limits.zstd input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical charge ∧
      ColumnsWireUsing (replay trace.bases earlier) ExpandedBuffer.bytes trace.fields
        message.metadata.nodes logical batch ∧
      ColumnsWireUsing (replay trace.bases trace.events) ExpandedBuffer.bytes trace.fields
        message.metadata.nodes logical batch := by
  obtain ⟨before, after, snapshot, event⟩ := event_at wire events
  cases event with
  | record _ original =>
    obtain ⟨size, message, logical, frame, kind, ⟨charge, body⟩, columns, _, _, _⟩ := original
    rw [before.bindings.active.bindings.property] at body columns
    rw [snapshot] at columns
    refine ⟨decoder before, size, message, logical, charge, frame, kind, body, columns, ?_⟩
    rw [events, Stream.Mixed.Values.Delta.replay_append]
    exact Stream.Mixed.Values.Delta.columns_using_after_replay columns (.record _ :: later)

theorem record_slot {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later)
    {position row : Nat} {field : Silmaril.Formats.Arrow.Dictionary.Field} {kind : Silmaril.Formats.Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values))
    (selected : indices[row]? = some slot) :
    ∃ (state : Stream.Mixed.Values.Zstd.Internal.State) (size : Nat) (message : BatchMessage)
        (logical : List ExpandedBuffer) (charge : BodyCompression.Stream.Budget)
        (bitmap data : ExpandedBuffer) (cells : Silmaril.Formats.Arrow.Column) (output : Option Silmaril.Formats.Arrow.Value),
      Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
        input state.cursor.offset size message ∧
      BodyWire limits.zstd input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical charge ∧
      (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
      (replay trace.bases earlier).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
      values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output := by
  obtain ⟨state, size, message, logical, charge, frame, _, body, columns, _⟩ := record_preserved wire events
  obtain ⟨_, _, _, _, fits, _, _, _⟩ := body.original
  have fieldCount : message.metadata.nodes.length = trace.fields.length := by
    simpa only [layoutFields, List.length_map] using fits.1
  have nodeBound : position < message.metadata.nodes.length := by
    rw [fieldCount]
    exact (List.getElem?_eq_some_iff.mp fieldAt).1
  have nodeAt := List.getElem?_eq_getElem nodeBound
  obtain ⟨bitmap, data, cells, output, extent, lookup, original, returned, expanded⟩ :=
    Stream.Mixed.Values.Compressed.dictionary_slot (columns.field_at fieldAt nodeAt columnAt) selected
  exact ⟨state, size, message, logical, charge, bitmap, data, cells, output, frame, body, extent,
    lookup, original, returned, expanded⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

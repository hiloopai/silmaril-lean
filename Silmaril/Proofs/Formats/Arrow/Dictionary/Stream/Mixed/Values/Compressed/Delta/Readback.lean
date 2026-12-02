module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values (Batch Bases TypedColumn baseField rowWork bufferIndex ColumnsWireUsing)
open Stream.Mixed.Values.Delta (Event replay)
open Stream.Mixed.Values.Compressed.Delta
open Stream.Mixed.Values.Compressed.Delta.Internal
open Stream.Many.Internal (BasePass forWidth recordFrameWork)
open Stream.Many.Delta.Internal (Cursor Step stepUsing readTailWith)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (IndexCellWireWith)

variable {σ β ε τ ρ : Type} {spec : Stream.Mixed.Values.Compressed.WireSpec σ β}

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

theorem read_dictionary_wire {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits}
    {input : KBytes} {kind : Silmaril.Formats.Arrow.FieldType} {state next : σ} {work size : Nat}
    {message : BatchMessage} {values : TypedColumn}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound codec.profile spec) (wf : input.wf = true)
    (decoded : readDictionary codec frameLimits input kind state work size message = .ok (values, next)) :
    ∃ logical, (spec.body input [baseField kind] state work size message logical ∧
      spec.next input [baseField kind] state work size message logical next) ∧
      values.kind = kind ∧ Stream.Mixed.Values.Compressed.BaseColumnWire codec.profile.bytes kind
        message.metadata.nodes logical values.cells := by
  unfold readDictionary at decoded
  obtain ⟨⟨logical, advanced⟩, expanded, decoded⟩ := bind_ok decoded
  obtain ⟨column, parsed, exactResult⟩ := bind_ok decoded
  cases exactResult
  exact ⟨logical, sound wf expanded, Stream.Mixed.Values.Compressed.decode_base_wire parsed⟩

private def StepWire (codec : Codec σ β ε τ ρ) (spec : Stream.Mixed.Values.Compressed.WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes)
    {fields : List MixedValueField} (before : Cursor (ActiveState ρ fields)) : Step before Event (Error ε) → Prop
  | .refused _ => True
  | .marker => EnvelopeWire frameLimits.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire codec spec frameLimits input before event after

private theorem append_step_wire {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {before : Cursor (ActiveState ρ fields)}
    {size : Nat} {message : BatchMessage} {id : Int} {delta : Bool}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound codec.profile spec)
    (wf : input.wf = true)
    (frame : Stream.MessageWireUsing codec.profile.parse frameLimits input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire codec spec frameLimits input before (appendStep codec frameLimits input before size message id delta) := by
  unfold appendStep
  split
  · trivial
  rename_i plan _
  have originalKind := plan.isDelta ▸ kind
  split
  · trivial
  rename_i values next decoded
  split
  · trivial
  rename_i active _
  obtain ⟨logical, expanded, column⟩ := read_dictionary_wire sound wf decoded
  exact .append plan frame originalKind column.1 (column.1.symm ▸ column.2)
    expanded.1 expanded.2 active.property

private theorem record_step_wire {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {before : Cursor (ActiveState ρ fields)}
    {size : Nat} {message : BatchMessage} (sound : Stream.Mixed.Values.Compressed.ExpandSound codec.profile spec)
    (wf : input.wf = true)
    (frame : Stream.MessageWireUsing codec.profile.parse frameLimits input before.wire.offset size message)
    (kind : message.kind = .record) :
    StepWire codec spec frameLimits input before (recordStep codec frameLimits input before size message) := by
  unfold recordStep
  split
  · trivial
  rename_i more count
  split
  · trivial
  rename_i accepted decoded
  exact .record count (Stream.Mixed.Values.Compressed.read_record_wire
    sound wf (by simpa only [decoder, codec.cursor_resume] using frame) kind decoded)

private theorem step_wire {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} {before : Cursor (ActiveState ρ fields)} (sound : Stream.Mixed.Values.Compressed.ExpandSound codec.profile spec)
    (wf : input.wf = true) :
    StepWire codec spec frameLimits input before (step codec frameLimits input before) := by
  unfold step stepWith stepUsing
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
      exact append_step_wire sound wf source kind
    · rename_i kind
      exact record_step_wire sound wf source kind

private theorem tail_wire {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits}
    {input : KBytes} {fields : List MixedValueField} (sound : Stream.Mixed.Values.Compressed.ExpandSound codec.profile spec)
    (wf : input.wf = true)
    (before : Cursor (ActiveState ρ fields)) (reversed : List Event) :
    let result := readTailWith fail (finish input) (step codec frameLimits input) before reversed
    ∃ events, result.1 = reversed.reverse ++ events ∧ TailWire codec spec frameLimits input before events result.2 := by
  dsimp only
  rw [readTailWith]
  have wire := step_wire (frameLimits := frameLimits) (before := before) sound wf
  cases stepped : step codec frameLimits input before with
  | refused cause => exact ⟨[], by simp, .refused stepped⟩
  | marker =>
    rw [stepped] at wire
    exact ⟨[], by simp, .marker wire⟩
  | next event after smaller =>
    rw [stepped] at wire
    obtain ⟨events, order, rest⟩ := tail_wire sound wf after (event :: reversed)
    exact ⟨event :: events, by simpa [List.append_assoc] using order, .next wire rest⟩
termination_by before.fuel

private theorem after_bases_wire {limits : Limits σ β ε τ ρ} {input : KBytes} {fields : List MixedValueField}
    {pass : BasePass TypedColumn σ ε}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound limits.codec.profile spec) (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits spec input fields pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases, prepareBindings]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : Stream.Mixed.Values.Internal.prepare fields pass.seen.reverse (limits.codec.profile.cursor pass.cursor)
        (limits.typed.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      obtain ⟨events, order, tail⟩ := tail_wire (codec := limits.codec)
        (frameLimits := forWidth limits.typed fields.length) sound wf
        (initialTail limits pass ⟨pass.seen.reverse, bindings⟩ cursor) []
      simpa [order] using tail

theorem read_wire {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound limits.codec.profile spec)
    (success : Stream.Mixed.Values.Compressed.Delta.read limits input = .ok trace) : TraceWire limits spec input trace := by
  unfold Stream.Mixed.Values.Compressed.Delta.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Stream.Mixed.Internal.open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Stream.Mixed.Values.Compressed.bases_wire sound
      wf _ _ _ _, rfl, after_bases_wire sound wf⟩

private theorem event_after {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {before after : Cursor (ActiveState ρ fields)} {event : Event}
    (wire : EventWire codec spec frameLimits input before event after) :
    after.bindings.active.bases = replay before.bindings.active.bases [event] := by
  cases wire with
  | record => rfl
  | append _ _ _ _ _ _ _ updated => exact updated

private theorem tail_event {codec : Codec σ β ε τ ρ} {frameLimits : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {initial : Cursor (ActiveState ρ fields)}
    {earlier later : List Event} {event : Event} {stop : Termination ε}
    (wire : TailWire codec spec frameLimits input initial (earlier ++ event :: later) stop) :
    ∃ (before after : Cursor (ActiveState ρ fields)), before.bindings.active.bases = replay initial.bindings.active.bases earlier ∧
      EventWire codec spec frameLimits input before event after := by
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

theorem event_at {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState ρ trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.codec spec (forWidth limits.typed trace.fields.length) input before event after := by
  obtain ⟨_, pass, _, _, _, _, _, bases, after⟩ := wire.schema
  unfold AfterBasesWire prepareBindings at after
  split at after
  · rw [after.1] at events
    simp at events
  · cases prepared : Stream.Mixed.Values.Internal.prepare trace.fields pass.seen.reverse (limits.codec.profile.cursor pass.cursor)
        (limits.typed.stream.entries - pass.entries) with
    | error cause =>
      rw [prepared] at after
      rw [after.1] at events
      simp at events
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      rw [prepared, events] at after
      have original := tail_event after
      simpa only [initialTail, ActiveState.withCodec, ← bases] using original

theorem base_at {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Compressed.BaseWire limits.codec.profile spec (forWidth limits.typed trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values := by
  obtain ⟨_, pass, _, _, _, _, bases, exactBases, _⟩ := wire.schema
  exact Stream.Mixed.Values.Compressed.base_member bases
    (by simpa only [exactBases, List.mem_reverse] using member) (by simp)

theorem record_preserved {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ (state : σ) (size : Nat) (message : BatchMessage)
        (logical : List β),
      Stream.MessageWireUsing limits.codec.profile.parse (forWidth limits.typed trace.fields.length)
        input (limits.codec.profile.cursor state).offset size message ∧ message.kind = .record ∧
      spec.body input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical ∧
      ColumnsWireUsing (replay trace.bases earlier) limits.codec.profile.bytes trace.fields
        message.metadata.nodes logical batch ∧
      ColumnsWireUsing (replay trace.bases trace.events) limits.codec.profile.bytes trace.fields
        message.metadata.nodes logical batch := by
  obtain ⟨before, after, snapshot, event⟩ := event_at wire events
  cases event with
  | record _ original =>
    obtain ⟨size, message, logical, frame, kind, body, columns, _, _, _⟩ := original
    rw [before.bindings.active.bindings.property] at body columns
    rw [snapshot] at columns
    refine ⟨decoder limits.codec before, size, message, logical, frame, kind, body, columns, ?_⟩
    rw [events, Stream.Mixed.Values.Delta.replay_append]
    exact Stream.Mixed.Values.Delta.columns_using_after_replay columns (.record _ :: later)

private theorem node_count {bases : Bases} {bytes : β → KBytes} {fields : List MixedValueField}
    {nodes : List FieldNode} {logical : List β} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes logical batch) : nodes.length = fields.length := by
  induction wire with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem record_slot {limits : Limits σ β ε τ ρ} {input : KBytes} {trace : Trace ε}
    (wire : TraceWire limits spec input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later)
    {position row : Nat} {field : Silmaril.Formats.Arrow.Dictionary.Field} {kind : Silmaril.Formats.Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values))
    (selected : indices[row]? = some slot) :
    ∃ (state : σ) (size : Nat) (message : BatchMessage)
        (logical : List β)
        (bitmap data : β) (cells : Silmaril.Formats.Arrow.Column) (output : Option Silmaril.Formats.Arrow.Value),
      Stream.MessageWireUsing limits.codec.profile.parse (forWidth limits.typed trace.fields.length)
        input (limits.codec.profile.cursor state).offset size message ∧
      spec.body input (layoutFields trace.fields) state
        (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
        size message logical ∧
      (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
      (replay trace.bases earlier).lookup field.id = some ⟨kind, cells⟩ ∧
      IndexCellWireWith index.signed index.width (limits.codec.profile.bytes bitmap) (limits.codec.profile.bytes data) row slot ∧
      values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output := by
  obtain ⟨state, size, message, logical, frame, _, body, columns, _⟩ := record_preserved wire events
  have fieldCount := node_count columns
  have nodeBound : position < message.metadata.nodes.length := by
    rw [fieldCount]
    exact (List.getElem?_eq_some_iff.mp fieldAt).1
  have nodeAt := List.getElem?_eq_getElem nodeBound
  obtain ⟨bitmap, data, cells, output, extent, lookup, original, returned, expanded⟩ :=
    Stream.Mixed.Values.Compressed.dictionary_slot (columns.field_at fieldAt nodeAt columnAt) selected
  exact ⟨state, size, message, logical, bitmap, data, cells, output, frame, body, extent,
    lookup, original, returned, expanded⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta

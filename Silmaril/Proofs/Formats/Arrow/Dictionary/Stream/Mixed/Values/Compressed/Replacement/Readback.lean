module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values (Batch Bases TypedColumn baseField rowWork bufferIndex ColumnsWireUsing ColumnWireUsing)
open Stream.Mixed.Values.Replacement (Event Snapshot Generations replay initial)
open Stream.Mixed.Values.Compressed.Replacement
open Stream.Mixed.Values.Compressed.Replacement.Internal
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Values.Compressed.Delta.Internal (read_dictionary_wire prepareBindings)
open Stream.Many.Internal (forWidth BasePass recordFrameWork)
open Stream.Many.Replacement.Internal (entriesUsedWith)
open Stream.Many.Delta.Internal (Cursor Step stepUsing readTailWith)
open Stream.Mixed.Signed (IndexCellWireWith referenceCell)
variable {σ β ε τ ρ : Type} {profile : Profile σ β ε τ ρ}
  {spec : Stream.Mixed.Values.Compressed.WireSpec σ β}

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private def StepWire (profile : Profile σ β ε τ ρ) (spec : Stream.Mixed.Values.Compressed.WireSpec σ β)
    (ipc : Stream.Limits) (input : KBytes) (advertised : Bool)
    {fields : List MixedValueField} (before : Cursor (State ρ fields)) : Step before Event (Error ε) → Prop
  | .refused _ => True
  | .marker => EnvelopeWire ipc.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire profile spec ipc input advertised before event after

private theorem update_step_wire {ipc : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {before : Cursor (State ρ fields)} {advertised : Bool}
    {size : Nat} {message : BatchMessage} {id : Int} {delta : Bool}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound profile.codec.profile spec)
    (wf : input.wf = true)
    (frame : Stream.MessageWireUsing profile.codec.profile.parse ipc input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire profile spec ipc input advertised before (updateStep profile ipc input advertised before size message id delta) := by
  dsimp only [updateStep]
  split
  · trivial
  rename_i plan _
  split
  · trivial
  rename_i values next decoded
  split
  · trivial
  rename_i active _
  obtain ⟨logical, ⟨body, advanced⟩, same, column⟩ :=
    read_dictionary_wire sound wf decoded
  exact .dictionary plan frame kind same (same.symm ▸ column) body advanced active.property.2 active.property.1

private theorem record_step_wire {ipc : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {before : Cursor (State ρ fields)} {advertised : Bool}
    {size : Nat} {message : BatchMessage} (sound : Stream.Mixed.Values.Compressed.ExpandSound profile.codec.profile spec)
    (wf : input.wf = true)
    (frame : Stream.MessageWireUsing profile.codec.profile.parse ipc input before.wire.offset size message)
    (kind : message.kind = .record) :
    StepWire profile spec ipc input advertised before (recordStep profile ipc input before size message) := by
  unfold recordStep
  split
  · trivial
  rename_i more count
  split
  · trivial
  rename_i accepted decoded
  exact .record count (Stream.Mixed.Values.Compressed.read_record_wire
    sound wf (by simpa only [decoder, profile.codec.cursor_resume] using frame) kind decoded)

private theorem step_wire {ipc : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {before : Cursor (State ρ fields)} {advertised : Bool}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound profile.codec.profile spec)
    (wf : input.wf = true) : StepWire profile spec ipc input advertised before (step profile ipc input advertised before) := by
  unfold step Stream.Mixed.Values.Compressed.Delta.Internal.stepWith stepUsing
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
      exact update_step_wire sound wf source kind
    · rename_i kind
      exact record_step_wire sound wf source kind

private theorem tail_wire {ipc : Stream.Limits} {input : KBytes}
    {fields : List MixedValueField} {advertised : Bool}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound profile.codec.profile spec) (wf : input.wf = true)
    (before : Cursor (State ρ fields)) (reversed : List Event) :
    let result := readTailWith fail (finish input) (step profile ipc input advertised) before reversed
    ∃ events, result.1 = reversed.reverse ++ events ∧ TailWire profile spec ipc input advertised before events result.2 := by
  dsimp only
  rw [readTailWith]
  have wire := step_wire (profile := profile) (ipc := ipc) (advertised := advertised) (before := before) sound wf
  cases stepped : step profile ipc input advertised before with
  | refused cause => exact ⟨[], by simp, .refused stepped⟩
  | marker =>
    rw [stepped] at wire
    exact ⟨[], by simp, .marker wire stepped⟩
  | next event after smaller =>
    rw [stepped] at wire
    obtain ⟨events, order, rest⟩ := tail_wire sound wf after (event :: reversed)
    exact ⟨event :: events, by simpa [List.append_assoc] using order, .next wire rest⟩
termination_by before.fuel

private theorem after_bases_wire {input : KBytes} {fields : List MixedValueField}
    {advertised : Bool} {pass : BasePass TypedColumn σ ε}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound profile.codec.profile spec)
    (wf : input.wf = true) :
    let result := afterBases profile input fields advertised pass
    AfterBasesWire profile spec input fields advertised pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : prepareBindings profile.codec fields pass (entriesUsedWith profile.lifecycle pass) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      obtain ⟨events, order, tail⟩ := tail_wire (profile := profile) (advertised := advertised) (ipc := forWidth profile.lifecycle.many fields.length) sound wf
        (initialTail profile pass bindings cursor) []
      simpa [order] using tail

theorem read_wire {input : KBytes} {trace : Trace ε}
    (sound : Stream.Mixed.Values.Compressed.ExpandSound profile.codec.profile spec) (success : Stream.Mixed.Values.Compressed.Replacement.read profile input = .ok trace) : TraceWire profile spec input trace := by
  unfold Stream.Mixed.Values.Compressed.Replacement.read at success
  obtain ⟨⟨⟨⟨advertised, compressed⟩, fields⟩, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Stream.Mixed.Internal.open_schema_as_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Stream.Mixed.Values.Compressed.bases_wire sound
      wf _ _ _ _, rfl, after_bases_wire sound wf⟩

private theorem event_after {ipc : Stream.Limits} {input : KBytes} {advertised : Bool}
    {fields : List MixedValueField} {before after : Cursor (State ρ fields)} {event : Event}
    (wire : EventWire profile spec ipc input advertised before event after) :
    after.bindings.active.snapshot = replay before.bindings.active.snapshot [event] := by
  cases wire with
  | record => rfl
  | dictionary _ _ _ _ _ _ _ _ updated => exact updated

theorem tail_end {ipc : Stream.Limits} {input : KBytes} {advertised : Bool}
    {fields : List MixedValueField} {start : Cursor (State ρ fields)} {events : List Event} {stop : Termination ε}
    (wire : TailWire profile spec ipc input advertised start events stop) :
    ∃ (last : Cursor (State ρ fields)), last.bindings.active.snapshot = replay start.bindings.active.snapshot events ∧
      EndAt profile ipc input advertised last stop := by
  induction wire with
  | @refused before cause refused => exact ⟨before, rfl, by rw [EndAt, refused]⟩
  | @marker before _ accepted => exact ⟨before, rfl, by rw [EndAt, accepted]⟩
  | @next before after event events stop accepted rest ih =>
    obtain ⟨last, snapshot, checked⟩ := ih
    refine ⟨last, ?_, checked⟩
    rw [snapshot, event_after accepted]
    cases event <;> rfl

private theorem tail_event {ipc : Stream.Limits} {input : KBytes} {advertised : Bool}
    {fields : List MixedValueField} {start : Cursor (State ρ fields)}
    {earlier later : List Event} {event : Event} {stop : Termination ε}
    (wire : TailWire profile spec ipc input advertised start (earlier ++ event :: later) stop) :
    ∃ (before after : Cursor (State ρ fields)),
      before.bindings.active.snapshot = replay start.bindings.active.snapshot earlier ∧
      EventWire profile spec ipc input advertised before event after := by
  induction earlier generalizing start with
  | nil =>
    cases wire with
    | next accepted _ => exact ⟨_, _, rfl, accepted⟩
  | cons first rest ih =>
    cases wire with
    | next accepted suffix =>
      obtain ⟨before, after, snapshot, event⟩ := ih suffix
      have transition := event_after accepted
      exact ⟨before, after, by cases first <;> simpa only [transition, replay] using snapshot, event⟩

theorem event_at {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (State ρ trace.fields)),
      before.bindings.active.snapshot = replay (initial trace.fields trace.bases) earlier ∧
      EventWire profile spec (forWidth profile.lifecycle.many trace.fields.length) input trace.advertised before event after := by
  obtain ⟨_, pass, _, _, _, _, _, bases, after⟩ := wire.schema
  unfold AfterBasesWire at after
  split at after
  · rw [after.1] at events
    simp at events
  · cases prepared : prepareBindings profile.codec trace.fields pass (entriesUsedWith profile.lifecycle pass) with
    | error cause =>
      rw [prepared] at after
      rw [after.1] at events
      simp at events
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      rw [prepared, events] at after
      have original := tail_event after
      simpa only [initialTail, State.withCodec, ← bases] using original

theorem base_at {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {id : Int} {values : TypedColumn}
    (member : (id, values) ∈ trace.bases) :
    ∃ seen entries state accepted,
      Stream.Mixed.Values.Compressed.BaseWire profile.codec.profile spec (forWidth profile.lifecycle.many trace.fields.length)
        input trace.fields seen entries state accepted ∧ accepted.id = id ∧ accepted.values = values := by
  obtain ⟨_, pass, _, _, _, _, bases, exactBases, _⟩ := wire.schema
  exact Stream.Mixed.Values.Compressed.base_member bases
    (by simpa only [exactBases, List.mem_reverse] using member) (by simp)

theorem record_at {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ rows state accepted,
        Stream.Mixed.Values.Compressed.RecordWire profile.codec.profile spec (forWidth profile.lifecycle.many trace.fields.length)
          input trace.fields snapshot.bases (rowWork trace.fields) rows state accepted ∧ accepted.batch = batch := by
  obtain ⟨before, _, snapshot, event⟩ := event_at wire events
  cases event with
  | record _ original =>
    rw [before.bindings.active.bindings.property, snapshot] at original
    exact ⟨congrArg Snapshot.generations snapshot, _, _, _, original, rfl⟩

private theorem node_count {bases : Bases} {bytes : β → KBytes} {fields : List MixedValueField}
    {nodes : List FieldNode} {logical : List β} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes logical batch) : nodes.length = fields.length := by
  induction wire with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem column_at {bytes : β → KBytes} {bases : Bases} {fields : List MixedValueField} {nodes : List FieldNode}
    {logical : List β} {batch : Batch} {position : Nat} {field : MixedValueField}
    {column : Stream.Mixed.Values.ObservedColumn}
    (columns : ColumnsWireUsing bases bytes fields nodes logical batch)
    (fieldAt : fields[position]? = some field) (columnAt : batch[position]? = some column) :
    ∃ node, ColumnWireUsing bases bytes field node
      ((logical.drop (bufferIndex fields position)).take (Stream.Mixed.Values.arity field)) column := by
  have bound : position < nodes.length := by
    rw [node_count columns]
    exact (List.getElem?_eq_some_iff.mp fieldAt).1
  exact ⟨nodes[position], columns.field_at fieldAt (List.getElem?_eq_getElem bound) columnAt⟩

theorem record_slot {input : KBytes} {trace : Trace ε}
    (wire : TraceWire profile spec input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later)
    {position row : Nat} {field : Dictionary.Field} {kind : FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ state size message logical bitmap data cells output,
        Stream.MessageWireUsing profile.codec.profile.parse (forWidth profile.lifecycle.many trace.fields.length)
          input (profile.codec.profile.cursor state).offset size message ∧ message.kind = .record ∧
        spec.body input (layoutFields trace.fields) state
          (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
          size message logical ∧
        (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
        snapshot.bases.lookup field.id = some ⟨kind, cells⟩ ∧
        IndexCellWireWith index.signed index.width (profile.codec.profile.bytes bitmap) (profile.codec.profile.bytes data) row slot ∧
        values.cells[row]? = some output ∧ referenceCell cells slot = some output := by
  obtain ⟨tags, _, state, accepted, record, rfl⟩ := record_at wire events
  obtain ⟨size, message, logical, frame, tag, body, columns, _, _, _⟩ := record
  obtain ⟨node, column⟩ := column_at columns fieldAt columnAt
  obtain ⟨bitmap, data, cells, output, extent, lookup, original, returned, expanded⟩ :=
    Stream.Mixed.Values.Compressed.dictionary_slot column selected
  exact ⟨tags, state, size, message, logical, bitmap, data, cells, output,
    frame, tag, body, extent, lookup, original, returned, expanded⟩

theorem dictionary_stable {input other : KBytes} {first second : Trace ε}
    (before : TraceWire profile spec input first) (after : TraceWire profile spec other second)
    {earlier leftSuffix rightSuffix : List Event} {leftGen rightGen : Generations} {left right : Batch}
    (leftRecord : first.events = earlier ++ .record leftGen left :: leftSuffix)
    (rightRecord : second.events = earlier ++ .record rightGen right :: rightSuffix)
    (fields : first.fields = second.fields) (bases : first.bases = second.bases)
    {position : Nat} {field : Dictionary.Field} {kind : FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {leftValues rightValues : TypedColumn}
    (fieldAt : first.fields[position]? = some (.dictionary field kind index))
    (leftColumn : left[position]? = some (.dictionary indices leftValues))
    (rightColumn : right[position]? = some (.dictionary indices rightValues)) :
    leftGen = rightGen ∧ leftValues = rightValues := by
  obtain ⟨leftTags, _, _, _, leftWire, rfl⟩ := record_at before leftRecord
  obtain ⟨rightTags, _, _, _, rightWire, rfl⟩ := record_at after rightRecord
  rw [← fields, ← bases] at rightTags rightWire
  obtain ⟨_, _, _, _, _, _, leftColumns, _, _, _⟩ := leftWire
  obtain ⟨_, _, _, _, _, _, rightColumns, _, _, _⟩ := rightWire
  obtain ⟨_, _, _, leftCells, _, leftLookup, _, leftKind, leftExpansion⟩ := column_at leftColumns fieldAt leftColumn
  obtain ⟨_, _, _, rightCells, _, rightLookup, _, rightKind, rightExpansion⟩ := column_at rightColumns fieldAt rightColumn
  have sameCells : leftCells = rightCells := by
    have same := Option.some.inj (leftLookup.symm.trans rightLookup)
    cases same
    rfl
  subst rightCells
  have sameValues := Option.some.inj (leftExpansion.symm.trans rightExpansion)
  exact ⟨leftTags.trans rightTags.symm, by cases leftValues; cases rightValues; simp_all⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement

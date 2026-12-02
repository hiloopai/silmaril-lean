module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream hiding Error Limits Termination Trace Batch ColumnWire
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values hiding Error Limits Termination Trace TraceWire AfterBasesWire read
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal
  (Cursor Step stepWith readTailWith)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass baseFrameWork forWidth)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Internal
  (entriesUsed featureRequired generationExhausted updateWork valueLimitsFor)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private def StepWire (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (advertised : Bool) (highest : Nat) (before : Cursor (Active fields)) : Step before Event Error → Prop
  | .refused _ => True
  | .marker => EnvelopeWire limits.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire limits input advertised highest before event after

private theorem value_budget {limits : Stream.Replacement.Limits} {retained current decoded work count : Nat}
    (checked : Stream.Replacement.Internal.checkValueBudget limits retained current decoded work count = .ok ()) :
    retained + count ≤ limits.stream.entries ∧ count ≤ decoded ∧ current + count ≤ work := by
  dsimp only [Stream.Replacement.Internal.checkValueBudget] at checked
  split at checked
  · contradiction
  rename_i entries
  split at checked
  · contradiction
  rename_i decoded
  split at checked
  · contradiction
  rename_i budget
  exact ⟨Nat.le_of_not_gt entries, Nat.le_of_not_gt decoded, Nat.le_of_not_gt budget⟩

private theorem update_step_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before : Cursor (Active fields)} {advertised : Bool} {highest size : Nat}
    {message : BatchMessage} {id : Int} {delta : Bool}
    (wf : input.wf = true) (frame : MessageWire limits input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire limits input advertised highest before (updateStep limits input advertised highest before size message id delta) := by
  unfold updateStep
  split
  · trivial
  rename_i slot found
  dsimp only
  split
  · trivial
  rename_i feature
  split
  · trivial
  rename_i generation
  split
  · trivial
  rename_i frameWork
  split
  · trivial
  rename_i more count
  split
  · trivial
  rename_i reserve
  split
  · trivial
  rename_i checked
  split
  · trivial
  rename_i values decoded
  split
  · trivial
  rename_i next rebound
  obtain ⟨same, original⟩ := Mixed.Values.Internal.read_base_wire wf decoded
  obtain ⟨entries, decodeBudget, valueWork⟩ := value_budget checked
  have work : updateWork limits.ipc.fields slot.val.cells.size message.metadata.rowCount +
      rebindWork limits before (Stream.Replacement.Update.ofDelta delta) slot.val.cells.size
        message.metadata.rowCount ≤ before.wire.work := by
    unfold updateWork
    omega
  exact .dictionary frame kind slot.property (Bool.eq_false_iff.mpr feature)
    (Bool.eq_false_iff.mpr generation) same original count (by simpa [valueLimitsFor] using entries)
    decodeBudget (by simpa using work) next.property.2 next.property.1

private theorem record_step_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before : Cursor (Active fields)} {advertised : Bool} {highest size : Nat} {message : BatchMessage}
    (wf : input.wf = true) (frame : MessageWire limits input before.wire.offset size message)
    (kind : message.kind = .record) :
    StepWire limits input advertised highest before (recordStep limits input before size message) := by
  unfold recordStep
  split
  · trivial
  rename_i more count
  dsimp only
  split
  · trivial
  rename_i rows
  split
  · trivial
  rename_i work
  split
  · trivial
  rename_i batch decoded
  obtain ⟨body, checked, fits, columns⟩ := Mixed.Values.Internal.decode_record_slice decoded
  rw [before.bindings.bindings.property] at fits columns
  have bytes := body_exact wf checked
  exact .record frame kind ⟨body, bytes.1, bytes.2, fits, columns⟩ count
    (Nat.le_of_not_gt rows) (Nat.le_of_not_gt work)

private theorem step_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before : Cursor (Active fields)} {advertised : Bool} {highest : Nat} (wf : input.wf = true) :
    StepWire limits input advertised highest before (step limits input advertised highest before) := by
  unfold step stepWith Stream.Many.Delta.Internal.stepUsing
  split
  · trivial
  split
  · trivial
  · rename_i opened
    exact Many.Internal.eos_wire wf opened
  · rename_i size message opened
    have source := Stream.Internal.next_wire wf opened
    split
    · rename_i kind
      exact update_step_wire wf source kind
    · rename_i kind
      exact record_step_wire wf source kind

private theorem tail_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    (wf : input.wf = true) {advertised : Bool} {highest : Nat} (before : Cursor (Active fields)) (reversed : List Event) :
    let result := readTailWith fail (finish input) (step limits input advertised highest) before reversed
    ∃ events, result.1 = reversed.reverse ++ events ∧ TailWire limits input advertised highest before events result.2 := by
  dsimp only
  rw [readTailWith]
  have wire := step_wire (limits := limits) (advertised := advertised) (highest := highest) (before := before) wf
  cases stepped : step limits input advertised highest before with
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
    {advertised : Bool} {pass : BasePass TypedColumn} (wf : input.wf = true) :
    let result := afterBases limits input fields advertised pass
    AfterBasesWire limits input fields advertised pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : Mixed.Values.Internal.prepare fields pass.seen.reverse pass.cursor
        (entriesUsed limits pass) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      obtain ⟨events, order, tail⟩ := tail_wire (limits := forWidth limits.many fields.length) (advertised := advertised)
        (highest := limits.generations) wf (initialCursor limits pass bindings cursor) []
      simpa [order] using tail

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Mixed.Values.Replacement.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.Values.Replacement.read at success
  obtain ⟨⟨⟨advertised, fields⟩, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Mixed.Internal.open_schema_as_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Mixed.Values.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf⟩

private theorem modify_lookup {α : Type} (items : List (Int × α)) (id query : Int) (f : α → α) :
    (modifyId id f items).lookup query =
      if query = id then (items.lookup id).map f else items.lookup query := by
  induction items with
  | nil => by_cases equal : query = id <;> simp [modifyId, equal]
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    by_cases target : id = key
    · subst key
      by_cases queried : query = id
      · subst query
        simp [modifyId, List.lookup]
      · simp [modifyId, List.lookup, queried, beq_eq_false_iff_ne.mpr queried]
    · by_cases queried : query = id
      · subst query
        simp [modifyId, List.lookup, target, beq_eq_false_iff_ne.mpr target, ih]
      · by_cases first : query = key
        · subst query
          simp [modifyId, List.lookup, target, Ne.symm target]
        · simp [modifyId, List.lookup, target, queried, beq_eq_false_iff_ne.mpr first, ih]

theorem advance_lookup (snapshot : Snapshot) (id query : Int) (update : Update) (values : TypedColumn) :
    (snapshot.advance id update values).bases.lookup query =
      (if query = id then (snapshot.bases.lookup id).map
        (fun base => { base with cells := update.values base.cells values.cells })
       else snapshot.bases.lookup query) ∧
    (snapshot.advance id update values).generations.lookup query =
      (if query = id then (snapshot.generations.lookup id).map update.generation
       else snapshot.generations.lookup query) :=
  ⟨modify_lookup .., modify_lookup ..⟩

private theorem event_after {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before after : Cursor (Active fields)} {advertised : Bool} {highest : Nat} {event : Event}
    (wire : EventWire limits input advertised highest before event after) :
    after.bindings.snapshot = replay before.bindings.snapshot [event] := by
  cases wire with
  | record => rfl
  | dictionary _ _ _ _ _ _ _ _ _ _ _ _ updated => exact updated

private theorem tail_event {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {advertised : Bool} {highest : Nat}
    {before : Cursor (Active fields)} {earlier later : List Event} {event : Event} {stop : Termination}
    (wire : TailWire limits input advertised highest before (earlier ++ event :: later) stop) :
    ∃ (current next : Cursor (Active fields)), current.bindings.snapshot = replay before.bindings.snapshot earlier ∧
      EventWire limits input advertised highest current event next := by
  induction earlier generalizing before with
  | nil =>
    cases wire with
    | next accepted _ => exact ⟨_, _, rfl, accepted⟩
  | cons head earlier ih =>
    cases wire with
    | next accepted rest =>
      obtain ⟨current, next, snapshot, exactEvent⟩ := ih rest
      refine ⟨current, next, snapshot.trans ?_, exactEvent⟩
      rw [event_after accepted]
      cases head <;> rfl

private theorem trace_event {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (current next : Cursor (Active trace.fields)),
      current.bindings.snapshot = replay (initial trace.fields trace.bases) earlier ∧
      EventWire (forWidth limits.many trace.fields.length) input trace.advertised limits.generations
        current event next := by
  obtain ⟨_, pass, _, _, _, _, _, bases, tail⟩ := wire.schema
  unfold AfterBasesWire at tail
  cases stopped : pass.failure with
  | some cause => simp [stopped, events] at tail
  | none =>
    rw [stopped] at tail
    cases ready : Mixed.Values.Internal.prepare trace.fields pass.seen.reverse pass.cursor
        (entriesUsed limits pass) with
    | error cause => simp [ready, events] at tail
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      simp only [ready, events] at tail
      obtain ⟨current, next, snapshot, accepted⟩ := tail_event tail
      exact ⟨current, next, by simpa only [initialCursor, ← bases] using snapshot, accepted⟩

theorem record_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations}
    {batch : Batch} (events : trace.events = earlier ++ .record generations batch :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ offset size message,
        MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧ message.kind = .record ∧
        RecordWire input (offset + 8 + size) trace.fields snapshot.bases message batch := by
  obtain ⟨current, _, snapshot, accepted⟩ := trace_event wire events
  cases accepted with
  | record frame kind original _ _ _ =>
    rw [← snapshot]
    exact ⟨rfl, _, _, _, frame, kind, original⟩

theorem update_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {id : Int} {update : Update}
    {values : TypedColumn} (events : trace.events = earlier ++ .dictionary id update values :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    ∃ offset size message active delta,
      snapshot.bases.lookup id = some active ∧ values.kind = active.kind ∧
      MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧
      message.kind = .dictionary id delta ∧ Stream.Replacement.Update.ofDelta delta = update ∧
      (update = .replace → trace.advertised = true ∧ snapshot.generation id < limits.generations) ∧
      Stream.ColumnWire input (offset + 8 + size) message (baseField values.kind) values.cells := by
  obtain ⟨current, _, snapshot, accepted⟩ := trace_event wire events
  cases accepted with
  | @dictionary size message _ delta _ active more next frame kind found feature generation same original
      _ _ _ _ _ _ =>
    rw [← snapshot]
    refine ⟨_, _, _, active, delta, found, same, frame, kind, rfl, ?_, same.symm ▸ original⟩
    intro replaced
    cases delta
    · exact ⟨by simpa [featureRequired] using feature,
        Nat.lt_of_not_ge (by simpa [generationExhausted] using generation)⟩
    · contradiction

private theorem dictionary_column {input : KBytes} {start : Nat} {fields : List MixedValueField}
    {bases : Bases} {message : BatchMessage} {batch : Batch}
    (wire : RecordWire input start fields bases message batch) {position : Nat}
    {field : Dictionary.Field} {kind : FieldType} {index : DictionaryIndexType}
    {indices : Mixed.Signed.Indices} {values : TypedColumn}
    (fieldAt : fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) :
    ∃ body node,
      body.toList = (input.toList.drop start).take message.bodyLength ∧
      message.metadata.nodes[position]? = some node ∧
      Mixed.Values.ColumnWire bases body (.dictionary field kind index) node
        ((message.metadata.buffers.drop (bufferIndex fields position)).take 2) (.dictionary indices values) := by
  obtain ⟨body, _, bytes, fits, columns⟩ := wire
  have fieldBound := (List.getElem?_eq_some_iff.mp fieldAt).1
  have nodeBound : position < message.metadata.nodes.length := by
    rw [fits.1, List.length_map]
    exact fieldBound
  have nodeAt := List.getElem?_eq_getElem nodeBound
  exact ⟨body, _, bytes, nodeAt, columns.field_at fieldAt nodeAt columnAt⟩

theorem dictionary_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations}
    {batch : Batch} (events : trace.events = earlier ++ .record generations batch :: later)
    {position row : Nat} {field : Dictionary.Field} {kind : FieldType} {index : DictionaryIndexType}
    {indices : Mixed.Signed.Indices} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) (slotAt : indices[row]? = some slot) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ offset size message body bitmap data cells,
        MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧
        body.toList = (input.toList.drop (offset + 8 + size)).take message.bodyLength ∧
        (message.metadata.buffers.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
        Mixed.Signed.IndexCellWireWith index.signed index.width (Body.sliceBuffer body bitmap)
          (Body.sliceBuffer body data) row slot ∧
        snapshot.bases.lookup field.id = some ⟨kind, cells⟩ ∧ values.kind = kind ∧
        Mixed.Signed.referenceExpand cells indices = some values.cells := by
  obtain ⟨generation, offset, size, message, frame, _, record⟩ := record_at wire events
  obtain ⟨body, node, bytes, _, column⟩ := dictionary_column record fieldAt columnAt
  obtain ⟨bitmap, data, cells, descriptors, found, indicesWire, valueKind, expanded⟩ := column
  exact ⟨generation, offset, size, message, body, bitmap, data, cells, frame, bytes, descriptors,
    Mixed.Signed.IndexColumnWireWith.cell_at indicesWire slotAt, found, valueKind, expanded⟩

theorem dictionary_stable {limits : Limits} {input other : KBytes} {first second : Trace}
    (before : TraceWire limits input first) (after : TraceWire limits other second)
    {earlier leftSuffix rightSuffix : List Event} {leftGen rightGen : Generations} {left right : Batch}
    (leftRecord : first.events = earlier ++ .record leftGen left :: leftSuffix)
    (rightRecord : second.events = earlier ++ .record rightGen right :: rightSuffix)
    (fields : first.fields = second.fields) (bases : first.bases = second.bases)
    {position : Nat} {field : Dictionary.Field} {kind : FieldType} {index : DictionaryIndexType}
    {indices : Mixed.Signed.Indices} {leftValues rightValues : TypedColumn}
    (fieldAt : first.fields[position]? = some (.dictionary field kind index))
    (leftColumn : left[position]? = some (.dictionary indices leftValues))
    (rightColumn : right[position]? = some (.dictionary indices rightValues)) :
    leftGen = rightGen ∧ leftValues = rightValues := by
  obtain ⟨leftTags, _, _, _, _, _, leftWire⟩ := record_at before leftRecord
  obtain ⟨rightTags, _, _, _, _, _, rightWire⟩ := record_at after rightRecord
  rw [← fields, ← bases] at rightTags rightWire
  obtain ⟨_, _, _, _, leftValue⟩ := dictionary_column leftWire fieldAt leftColumn
  obtain ⟨_, _, _, _, rightValue⟩ := dictionary_column rightWire fieldAt rightColumn
  obtain ⟨_, _, leftCells, _, leftLookup, _, leftKind, leftExpansion⟩ := leftValue
  obtain ⟨_, _, rightCells, _, rightLookup, _, rightKind, rightExpansion⟩ := rightValue
  have sameCells : leftCells = rightCells := by
    have same := Option.some.inj (leftLookup.symm.trans rightLookup)
    cases same
    rfl
  subst rightCells
  have opt := Option.some.inj (leftExpansion.symm.trans rightExpansion)
  exact ⟨leftTags.trans rightTags.symm, by cases leftValues; cases rightValues; simp_all⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement

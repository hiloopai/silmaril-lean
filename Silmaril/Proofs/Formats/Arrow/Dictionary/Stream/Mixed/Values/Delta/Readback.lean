module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream hiding Error Limits Termination Trace Batch ColumnWire
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values hiding Error Limits Termination Trace TraceWire AfterBasesWire read
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal
  (Cursor Step appendWork stepWith readTailWith initialCursorWith valueLimits valueWork)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (BasePass baseFrameWork forWidth)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private def StepWire (limits : Stream.Limits) (input : KBytes) {fields : List MixedValueField}
    (before : Cursor (Active fields)) : Step before Event Error → Prop
  | .refused _ => True
  | .marker => EnvelopeWire limits.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire limits input before event after

private theorem value_budget {limits : Stream.Delta.Limits} {current work count : Nat}
    (checked : Stream.Delta.Internal.checkValueBudget limits current work count = .ok ()) :
    current + count ≤ limits.stream.entries ∧ current + count ≤ work := by
  dsimp only [Stream.Delta.Internal.checkValueBudget] at checked
  split at checked
  · contradiction
  rename_i entries
  split at checked
  · contradiction
  rename_i budget
  exact ⟨Nat.le_of_not_gt entries, Nat.le_of_not_gt budget⟩

private theorem append_step_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before : Cursor (Active fields)} {size : Nat} {message : BatchMessage} {id : Int} {delta : Bool}
    (wf : input.wf = true) (frame : MessageWire limits input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire limits input before (appendStep limits input before size message id delta) := by
  unfold appendStep
  split
  · trivial
  rename_i plan planned
  have originalKind := plan.isDelta ▸ kind
  split
  · trivial
  rename_i values decoded
  split
  · trivial
  rename_i next rebound
  obtain ⟨same, original⟩ := Mixed.Values.Internal.read_base_wire wf decoded
  obtain ⟨entries, work⟩ := value_budget plan.valuesFit
  simp only [valueLimits] at entries
  have fitsEntries : message.metadata.rowCount ≤ before.entries := by omega
  have frameBudget := plan.frameFits
  have reserveBudget := plan.rebindFits
  have fitsWork : plan.work ≤ before.wire.work := by
    simp only [valueWork, AppendPlan.work, appendWork] at work reserveBudget ⊢
    omega
  exact .append frame originalKind plan.slot.property same original plan.count fitsEntries
    (by simpa [AppendPlan.work, rebindWork] using fitsWork) next.property

private theorem record_step_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before : Cursor (Active fields)} {size : Nat} {message : BatchMessage}
    (wf : input.wf = true) (frame : MessageWire limits input before.wire.offset size message)
    (kind : message.kind = .record) :
    StepWire limits input before (recordStep limits input before size message) := by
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
    {before : Cursor (Active fields)} (wf : input.wf = true) :
    StepWire limits input before (step limits input before) := by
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
      exact append_step_wire wf source kind
    · rename_i kind
      exact record_step_wire wf source kind

private theorem tail_wire {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    (wf : input.wf = true) (before : Cursor (Active fields)) (reversed : List Event) :
    let result := readTailWith fail (finish input) (step limits input) before reversed
    ∃ events, result.1 = reversed.reverse ++ events ∧ TailWire limits input before events result.2 := by
  dsimp only
  rw [readTailWith]
  have wire := step_wire (limits := limits) (before := before) wf
  cases stepped : step limits input before with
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
    {pass : BasePass TypedColumn} (wf : input.wf = true) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : Mixed.Values.Internal.prepare fields pass.seen.reverse pass.cursor
        (limits.many.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      obtain ⟨events, order, tail⟩ := tail_wire (limits := forWidth limits.many fields.length) wf
        (initialCursorWith limits pass (Active.mk pass.seen.reverse bindings) cursor) []
      simpa [order] using tail

theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Mixed.Values.Delta.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Mixed.Values.Delta.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Mixed.Internal.open_schema_with_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Mixed.Values.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf⟩

theorem lookup_append (bases : Bases) (id query : Int) (added : Column) :
    (appendBases id added bases).lookup query =
      if query = id then (bases.lookup id).map (fun base => { base with cells := base.cells ++ added })
      else bases.lookup query := by
  induction bases with
  | nil => by_cases equal : query = id <;> simp [appendBases, equal]
  | cons pair bases ih =>
    obtain ⟨key, values⟩ := pair
    by_cases target : id = key
    · subst key
      by_cases queried : query = id
      · subst query
        simp [appendBases, List.lookup]
      · simp [appendBases, List.lookup, queried, beq_eq_false_iff_ne.mpr queried]
    · by_cases queried : query = id
      · subst query
        simp [appendBases, List.lookup, target, beq_eq_false_iff_ne.mpr target, ih]
      · by_cases first : query = key
        · subst query
          simp [appendBases, List.lookup, target, Ne.symm target]
        · simp [appendBases, List.lookup, target, queried, beq_eq_false_iff_ne.mpr first, ih]

private theorem event_after {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before after : Cursor (Active fields)} {event : Event} (wire : EventWire limits input before event after) :
    after.bindings.bases = replay before.bindings.bases [event] := by
  cases wire with
  | record => rfl
  | append _ _ _ _ _ _ _ _ updated => exact updated

private theorem tail_record {limits : Stream.Limits} {input : KBytes} {fields : List MixedValueField}
    {before : Cursor (Active fields)} {earlier later : List Event} {batch : Batch} {stop : Termination}
    (wire : TailWire limits input before (earlier ++ .record batch :: later) stop) :
    ∃ offset size message, MessageWire limits input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) fields (replay before.bindings.bases earlier) message batch := by
  induction earlier generalizing before with
  | nil =>
    cases wire with
    | next event _ =>
      cases event with
      | record frame kind original => exact ⟨_, _, _, frame, kind, original⟩
  | cons event earlier ih =>
    cases wire with
    | next accepted rest =>
      obtain ⟨offset, size, message, frame, kind, original⟩ := ih rest
      have transition := event_after accepted
      cases event <;>
        exact ⟨offset, size, message, frame, kind, by simpa only [transition, replay] using original⟩

theorem record_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ offset size message,
      MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields (replay trace.bases earlier) message batch := by
  obtain ⟨_, pass, _, _, _, _, _, bases, after⟩ := wire.schema
  unfold AfterBasesWire at after
  split at after
  · rw [after.1] at events
    simp at events
  · dsimp only at after
    cases prepared : Mixed.Values.Internal.prepare trace.fields pass.seen.reverse pass.cursor
        (limits.many.stream.entries - pass.entries) with
    | error cause =>
      rw [prepared] at after
      rw [after.1] at events
      simp at events
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      rw [prepared, events] at after
      have original := tail_record after
      simpa only [initialCursorWith, ← bases] using original

private theorem reference_cell_append {cells added : Column} {index : Option Int}
    {value : Option Value} (seen : Mixed.Signed.referenceCell cells index = some value) :
    Mixed.Signed.referenceCell (cells ++ added) index = some value := by
  cases index with
  | none => exact seen
  | some index =>
    by_cases negative : index < 0
    · simp [Mixed.Signed.referenceCell, negative] at seen
    · simp only [Mixed.Signed.referenceCell, negative, ↓reduceIte] at seen ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp seen).choose]
      exact seen

private theorem reference_expand_append {cells added : Column} {indices : Mixed.Signed.Indices}
    {values : Column} (seen : Mixed.Signed.referenceExpand cells indices = some values) :
    Mixed.Signed.referenceExpand (cells ++ added) indices = some values := by
  induction indices generalizing values with
  | nil => exact seen
  | cons index rest ih =>
    unfold Mixed.Signed.referenceExpand at seen ⊢
    rw [List.mapM_cons] at seen ⊢
    cases cell : Mixed.Signed.referenceCell cells index with
    | none => simp [cell, Bind.bind] at seen
    | some value =>
      cases tail : List.mapM (Mixed.Signed.referenceCell cells) rest with
      | none => simp [cell, tail, Bind.bind] at seen
      | some restValues =>
        simp [cell, tail, Bind.bind, Pure.pure] at seen
        subst values
        have first := reference_cell_append (added := added) cell
        have remaining := ih tail
        simp [first, Mixed.Signed.referenceExpand] at remaining ⊢
        rw [remaining]
        rfl

private theorem column_after_append {β : Type} {bases : Bases} {bytes : β → KBytes} {field : MixedValueField}
    {node : FieldNode} {descriptors : List β} {column : ObservedColumn}
    (wire : Mixed.Values.ColumnWireUsing bases bytes field node descriptors column) (id : Int) (added : Column) :
    Mixed.Values.ColumnWireUsing (appendBases id added bases) bytes field node descriptors column := by
  cases field <;> cases column <;> try contradiction
  · exact wire
  · rename_i field kind encoding indices values
    obtain ⟨bitmap, data, cells, exactDescriptors, found, original, valuesKind, expanded⟩ := wire
    by_cases same : field.id = id
    · exact ⟨bitmap, data, cells ++ added, exactDescriptors,
        by simp [lookup_append, ← same, found], original, valuesKind, reference_expand_append expanded⟩
    · exact ⟨bitmap, data, cells, exactDescriptors, by simp [lookup_append, same, found],
        original, valuesKind, expanded⟩

private theorem columns_after_append {bases : Bases} {body : KBytes} {fields : List MixedValueField}
    {nodes : List FieldNode} {descriptors : List Buffer} {batch : Batch}
    (wire : ColumnsWire bases body fields nodes descriptors batch) (id : Int) (added : Column) :
    ColumnsWire (appendBases id added bases) body fields nodes descriptors batch := by
  induction wire with
  | nil => exact .nil
  | cons column _ ih => exact .cons (column_after_append column id added) ih

private theorem columns_using_after_append {β : Type} {bases : Bases} {bytes : β → KBytes}
    {fields : List MixedValueField} {nodes : List FieldNode} {logical : List β} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes logical batch) (id : Int) (added : Column) :
    ColumnsWireUsing (appendBases id added bases) bytes fields nodes logical batch := by
  induction wire with
  | nil => exact .nil
  | cons column _ ih => exact .cons (column_after_append column id added) ih

theorem columns_using_after_replay {β : Type} {bases : Bases} {bytes : β → KBytes}
    {fields : List MixedValueField} {nodes : List FieldNode} {logical : List β} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes logical batch) (later : List Event) :
    ColumnsWireUsing (replay bases later) bytes fields nodes logical batch := by
  induction later generalizing bases with
  | nil => exact wire
  | cons event later ih =>
    cases event with
    | record => exact ih wire
    | append id values => exact ih (columns_using_after_append wire id values.cells)

private theorem record_after_replay {input : KBytes} {start : Nat} {fields : List MixedValueField}
    {bases : Bases} {message : BatchMessage} {batch : Batch}
    (wire : RecordWire input start fields bases message batch) (later : List Event) :
    RecordWire input start fields (replay bases later) message batch := by
  induction later generalizing bases with
  | nil => exact wire
  | cons event later ih =>
    cases event with
    | record => exact ih wire
    | append id values =>
      obtain ⟨body, length, original, fits, columns⟩ := wire
      exact ih ⟨body, length, original, fits, columns_after_append columns id values.cells⟩

theorem replay_append (bases : Bases) (earlier later : List Event) :
    replay bases (earlier ++ later) = replay (replay bases earlier) later := by
  induction earlier generalizing bases with
  | nil => rfl
  | cons event rest ih => cases event <;> simp [replay, ih]

theorem record_preserved {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ offset size message,
      MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields (replay trace.bases earlier) message batch ∧
      RecordWire input (offset + 8 + size) trace.fields (replay trace.bases trace.events) message batch := by
  obtain ⟨offset, size, message, frame, kind, original⟩ := record_at wire events
  exact ⟨offset, size, message, frame, kind, original,
    by rw [events, replay_append]; exact record_after_replay original (.record batch :: later)⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta

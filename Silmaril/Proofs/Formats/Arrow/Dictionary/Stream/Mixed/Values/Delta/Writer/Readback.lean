module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta (Event TraceWire)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Internal
open Values.Writer (observeBase)
open Values.Writer.Internal (Binding expandColumn)
open Signed.Writer (RecordColumn)
open Signed.Writer.Internal (expandBatchWith layoutError)
open Many.Writer.Internal (orderBases)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem prepare_order {limits : Values.Delta.Limits} {input : Input}
    {ordered : List (Int × Silmaril.Formats.Arrow.Writer.ColumnValues)} {cursor : Cursor input.fields}
    (prepared : prepare limits input = .ok (ordered, cursor)) :
    orderBases input.baseOrder input.bases = some ordered := by
  unfold prepare at prepared
  obtain ⟨⟨_, _⟩, _, success⟩ := bind_ok prepared
  cases checked : orderBases input.baseOrder input.bases with
  | none => simp [checked, throw] at success
  | some bases =>
    simp only [checked] at success
    obtain ⟨_, _, exactBase⟩ := bind_ok success
    cases exactBase
    rfl

private theorem column_slots {ordinal column : Nat} {binding : Binding} {values : RecordColumn}
    {observed : Values.ObservedColumn}
    (success : expandColumn ordinal column binding values = .ok observed) :
    original observed = supplied values := by
  cases binding with
  | plain kind =>
    cases kind <;> cases values <;> first | contradiction | cases success; rfl
  | dictionary id kind index cells =>
    cases values with
    | int32 | utf8 => contradiction
    | indices indices =>
      obtain ⟨_, _, success⟩ := bind_ok success
      obtain ⟨_, _, exactColumn⟩ := bind_ok success
      cases exactColumn
      rfl

theorem batch_slots {ordinal column : Nat} {bindings : List Binding} {columns : List RecordColumn}
    {batch : Values.Batch}
    (success : expandBatchWith (expandColumn ordinal) (.shape layoutError) column bindings columns = .ok batch) :
    batch.map original = columns.map supplied := by
  induction bindings generalizing column columns batch with
  | nil =>
    cases columns with
    | nil => cases success; rfl
    | cons => contradiction
  | cons binding bindings ih =>
    cases columns with
    | nil => contradiction
    | cons values columns =>
      unfold expandBatchWith at success
      obtain ⟨_, first, success⟩ := bind_ok success
      obtain ⟨_, rest, exactBatch⟩ := bind_ok success
      cases exactBatch
      simp only [List.map_cons, column_slots first, ih rest]

private theorem checked_step {limits : Many.Limits} {fields : List MixedValueField}
    {before after : Cursor fields} {step : Step} {event : Event} {plan : FramePlan}
    {steps : List Step} {events : List Event}
    (checked : checkStep limits before step = .ok ((event, plan), after)) (rest : Follows steps events) :
    Follows (step :: steps) (event :: events) := by
  cases step with
  | append id values =>
    unfold checkStep at checked
    obtain ⟨_, _, exactEvent⟩ := bind_ok checked
    cases exactEvent
    exact .append rest
  | record columns =>
    unfold checkStep at checked
    obtain ⟨⟨plans, budget⟩, _, checked⟩ := bind_ok checked
    cases plans with
    | nil => contradiction
    | cons first later =>
      cases later with
      | cons => contradiction
      | nil =>
        obtain ⟨_, expanded, exactEvent⟩ := bind_ok checked
        cases exactEvent
        exact .record (batch_slots (mapError_ok expanded)) rest

private theorem check_steps_cons {limits : Many.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {step : Step} {steps : List Step} {checked : List (Event × FramePlan)}
    (success : checkSteps limits cursor (step :: steps) = .ok checked) :
    ∃ prepared next rest, checkStep limits cursor step = .ok (prepared, next) ∧
      checkSteps limits next steps = .ok rest ∧ checked = prepared :: rest := by
  unfold checkSteps at success
  cases planned : checkStepsWithBudget limits cursor (step :: steps) with
  | error cause => simp [planned, Except.map] at success
  | ok result =>
    have exactPlans := Except.ok.inj (by simpa only [planned, Except.map] using success)
    subst checked
    unfold checkStepsWithBudget at planned
    obtain ⟨⟨prepared, next⟩, advanced, continued⟩ := bind_ok planned
    obtain ⟨⟨rest, budget⟩, tail, exactResult⟩ := bind_ok continued
    cases exactResult
    exact ⟨prepared, next, rest, advanced, by simp [checkSteps, tail, Except.map], rfl⟩

theorem follows {limits : Many.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps : List Step} {checked : List (Event × FramePlan)}
    (success : checkSteps limits cursor steps = .ok checked) : Follows steps (checked.map Prod.fst) := by
  induction steps generalizing cursor checked with
  | nil => cases success; exact .nil
  | cons step steps ih =>
    obtain ⟨⟨event, plan⟩, next, rest, first, tail, rfl⟩ := check_steps_cons success
    exact checked_step first (ih tail)

private theorem emitted {limits : Values.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : Values.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Values.Delta.read limits wire = .ok ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨ordered, _, checked, prepared, valid, parsed⟩ := emitted written
  obtain ⟨permutation, ids⟩ := Many.Writer.Internal.checked_order (prepare_order prepared)
  have observedIds : (ordered.map observeBase).map Prod.fst = input.baseOrder := by
    rw [List.map_map]
    exact ids
  exact ⟨_, _, permutation.map observeBase, observedIds, follows valid, parsed, Values.Delta.read_wire parsed⟩

theorem steps_prefix {limits : Many.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps suffix : List Step} {earlier later : List (Event × FramePlan)}
    (short : checkSteps limits cursor steps = .ok earlier)
    (long : checkSteps limits cursor (steps ++ suffix) = .ok later) :
    ∃ extra, later = earlier ++ extra := by
  induction steps generalizing cursor earlier later with
  | nil => cases short; exact ⟨later, rfl⟩
  | cons step steps ih =>
    rw [List.cons_append] at long
    obtain ⟨event, next, rest, first, tail, rfl⟩ := check_steps_cons short
    obtain ⟨event', next', rest', first', tail', rfl⟩ := check_steps_cons long
    have same := Except.ok.inj (first.symm.trans first')
    cases same
    obtain ⟨extra, order⟩ := ih tail tail'
    exact ⟨extra, by simp [order]⟩

theorem emit_prefix {limits : Values.Delta.Limits} {input : Input} {suffix : List Step} {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Values.Delta.read limits earlyWire =
        .ok ⟨input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Values.Delta.read limits laterWire =
        .ok ⟨input.fields, bases, earlier ++ extra, .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, ready, checked, parsed⟩ := emitted short
  obtain ⟨ordered', cursor', later, ready', checked', parsed'⟩ := emitted long
  change prepare limits input = .ok (ordered', cursor') at ready'
  have same := Except.ok.inj (ready.symm.trans ready')
  cases same
  obtain ⟨extra, rfl⟩ := steps_prefix checked checked'
  exact ⟨_, _, extra.map Prod.fst, parsed, by simpa only [List.map_append, Input.fields] using parsed'⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer

module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement (Event TraceWire)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Internal
open Values.Writer (observeBase)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Internal (Budget orderBases)
open Silmaril.Formats.Arrow.Writer (ColumnValues)

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem prepare_order {limits : Values.Replacement.Limits} {input : Input}
    {ordered : List (Int × ColumnValues)} {cursor : Cursor input.fields}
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

private theorem checked_step {limits : Values.Replacement.Limits} {fields : List MixedValueField}
    {before after : Cursor fields} {step : Step} {event : Event} {plan : FramePlan}
    {steps : List Step} {events : List Event}
    (checked : checkStep limits before step = .ok ((event, plan), after)) (rest : Follows steps events) :
    Follows (step :: steps) (event :: events) := by
  cases step with
  | dictionary id update values =>
    unfold checkStep at checked
    obtain ⟨_, _, exactEvent⟩ := bind_ok checked
    cases exactEvent
    exact .dictionary rest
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
        exact .record (Values.Delta.Writer.Internal.batch_slots (mapError_ok expanded)) rest

private theorem check_steps_cons {limits : Values.Replacement.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {step : Step} {steps : List Step} {checked : List (Event × FramePlan)} {budget : Budget}
    (success : checkSteps limits cursor (step :: steps) = .ok (checked, budget)) :
    ∃ prepared next rest, checkStep limits cursor step = .ok (prepared, next) ∧
      checkSteps limits next steps = .ok (rest, budget) ∧ checked = prepared :: rest := by
  unfold checkSteps at success
  obtain ⟨⟨prepared, next⟩, advanced, continued⟩ := bind_ok success
  obtain ⟨⟨rest, finalBudget⟩, checked, exactEvents⟩ := bind_ok continued
  cases exactEvents
  exact ⟨prepared, next, rest, advanced, checked, rfl⟩

private theorem follows {limits : Values.Replacement.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps : List Step} {checked : List (Event × FramePlan)} {budget : Budget}
    (success : checkSteps limits cursor steps = .ok (checked, budget)) : Follows steps (checked.map Prod.fst) := by
  induction steps generalizing cursor checked with
  | nil => cases success; exact .nil
  | cons step steps ih =>
    obtain ⟨⟨event, plan⟩, next, rest, first, tail, rfl⟩ := check_steps_cons success
    exact checked_step first (ih tail)

private theorem emitted {limits : Values.Replacement.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : Values.Replacement.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases events, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Values.Replacement.read limits wire = .ok ⟨input.advertised, input.fields, bases, events, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.advertised, input.fields, bases, events, .eos (wire.len - 8)⟩ := by
  obtain ⟨ordered, _, checked, _, prepared, valid, parsed⟩ := emitted written
  obtain ⟨permutation, ids⟩ := Stream.Many.Writer.Internal.checked_order (prepare_order prepared)
  have observedIds : (ordered.map observeBase).map Prod.fst = input.baseOrder := by
    rw [List.map_map]
    exact ids
  exact ⟨_, _, permutation.map observeBase, observedIds, follows valid, parsed, Values.Replacement.read_wire parsed⟩

private theorem steps_prefix {limits : Values.Replacement.Limits} {fields : List MixedValueField}
    {cursor : Cursor fields} {steps suffix : List Step} {earlier later : List (Event × FramePlan)}
    {earlyBudget laterBudget : Budget}
    (short : checkSteps limits cursor steps = .ok (earlier, earlyBudget))
    (long : checkSteps limits cursor (steps ++ suffix) = .ok (later, laterBudget)) :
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

theorem emit_prefix {limits : Values.Replacement.Limits} {input : Input} {suffix : List Step}
    {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ bases earlier extra,
      Values.Replacement.read limits earlyWire =
        .ok ⟨input.advertised, input.fields, bases, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Values.Replacement.read limits laterWire =
        .ok ⟨(input.steps ++ suffix).any Step.isReplacement, input.fields, bases, earlier ++ extra,
          .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, _, ready, checked, parsed⟩ := emitted short
  obtain ⟨ordered', cursor', later, _, ready', checked', parsed'⟩ := emitted long
  change prepare limits input = .ok (ordered', cursor') at ready'
  cases Except.ok.inj (ready.symm.trans ready')
  obtain ⟨extra, rfl⟩ := steps_prefix checked checked'
  exact ⟨_, _, extra.map Prod.fst, parsed, by simpa only [List.map_append, Input.fields, Input.advertised] using parsed'⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer

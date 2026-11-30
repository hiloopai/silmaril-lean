module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta (Dictionaries Event ReferencePrefix replay)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem prepare_order {limits : Many.Delta.Limits} {input : Input}
    {ordered : Many.Bases} {cursor : Cursor}
    (prepared : prepare limits input = .ok (ordered, cursor)) :
    Many.Writer.Internal.orderBases input.baseOrder input.baseInput.bases = some ordered := by
  unfold prepare at prepared
  obtain ⟨_, _, success⟩ := bind_ok prepared
  cases checked : Many.Writer.Internal.orderBases input.baseOrder input.baseInput.bases with
  | none => simp [checked, throw] at success
  | some bases =>
    simp [checked, Pure.pure, Except.pure] at success
    rw [success.1]

private theorem expand_indices {bindings : Many.Internal.Bindings} {ordinal : Nat}
    {indices : Many.Writer.RecordIndices} {batch : Many.Batch}
    (expanded : Many.Writer.Internal.expandBatch ordinal bindings indices = .ok batch) :
    batch.map (·.indices) = indices := by
  induction bindings generalizing indices batch with
  | nil => cases indices <;> cases expanded <;> rfl
  | cons binding rest ih =>
    obtain ⟨field, values⟩ := binding
    cases indices with
    | nil => contradiction
    | cons column columns =>
      unfold Many.Writer.Internal.expandBatch at expanded
      obtain ⟨_, _, expanded⟩ := bind_ok expanded
      obtain ⟨_, tail, exactBatch⟩ := bind_ok expanded
      cases exactBatch
      simp [ih tail]

private theorem checked_step {limits : Many.Limits} {fields : List Field} {before after : Cursor}
    {step : Step} {event : Event} {steps : List Step} {events : List Event}
    (checked : checkStep limits fields before step = .ok (event, after)) (rest : Follows steps events) :
    Follows (step :: steps) (event :: events) := by
  cases step with
  | append id entries =>
    cases appended : checkAppend limits fields.length before id entries with
    | error cause => simp [checkStep, appended, Except.map] at checked
    | ok next =>
      simp [checkStep, appended, Except.map] at checked
      rw [← checked.1]
      exact .append rest
  | record indices =>
    unfold checkStep at checked
    obtain ⟨_, _, checked⟩ := bind_ok checked
    obtain ⟨_, expanded, exactEvent⟩ := bind_ok checked
    cases exactEvent
    exact .record (expand_indices (mapError_ok expanded)) rest

private theorem check_steps_cons {limits : Many.Limits} {fields : List Field}
    {cursor : Cursor} {step : Step} {steps : List Step} {events : List Event}
    (checked : checkSteps limits fields cursor (step :: steps) = .ok events) :
    ∃ event next rest, checkStep limits fields cursor step = .ok (event, next) ∧
      checkSteps limits fields next steps = .ok rest ∧ events = event :: rest := by
  unfold checkSteps at checked
  obtain ⟨⟨event, next⟩, advanced, checked⟩ := bind_ok checked
  obtain ⟨rest, continued, exactEvents⟩ := bind_ok checked
  cases exactEvents
  exact ⟨event, next, rest, advanced, continued, rfl⟩

private theorem follows {limits : Many.Limits} {fields : List Field}
    {cursor : Cursor} {steps : List Step} {events : List Event}
    (checked : checkSteps limits fields cursor steps = .ok events) : Follows steps events := by
  induction steps generalizing cursor events with
  | nil => cases checked; exact .nil
  | cons step steps ih =>
    obtain ⟨event, next, rest, first, tail, rfl⟩ := check_steps_cons checked
    exact checked_step first (ih tail)

private theorem emitted {limits : Many.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : Many.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ ordered events,
      ordered.Perm input.baseInput.bases ∧ ordered.map Prod.fst = input.baseOrder ∧
      Follows input.steps events ∧
      Many.Delta.read limits wire =
        .ok ⟨input.baseInput.fields, ordered, events, .eos (wire.len - 8)⟩ ∧
      ReferencePrefix input.baseInput.fields (fun id => ordered.lookup id) events := by
  obtain ⟨ordered, _, events, prepared, checked, parsed⟩ := emitted written
  obtain ⟨permutation, order⟩ := Many.Writer.Internal.checked_order (prepare_order prepared)
  exact ⟨ordered, events, permutation, order, follows checked, parsed, (Many.Delta.read_wire parsed).reference⟩

private theorem steps_prefix {limits : Many.Limits} {fields : List Field}
    {cursor : Cursor} {steps suffix : List Step} {earlier later : List Event}
    (short : checkSteps limits fields cursor steps = .ok earlier)
    (long : checkSteps limits fields cursor (steps ++ suffix) = .ok later) :
    ∃ extra, later = earlier ++ extra := by
  induction steps generalizing cursor earlier later with
  | nil =>
    cases short
    exact ⟨later, rfl⟩
  | cons step steps ih =>
    rw [List.cons_append] at long
    obtain ⟨event, next, rest, first, tail, rfl⟩ := check_steps_cons short
    obtain ⟨event', next', rest', first', tail', rfl⟩ := check_steps_cons long
    have same := Except.ok.inj (first.symm.trans first')
    cases same
    obtain ⟨extra, order⟩ := ih tail tail'
    exact ⟨extra, by simp [order]⟩

theorem emit_prefix {limits : Many.Delta.Limits} {input : Input} {suffix : List Step}
    {earlyWire laterWire : KBytes}
    (short : emit limits input = .ok earlyWire)
    (long : emit limits { input with steps := input.steps ++ suffix } = .ok laterWire) :
    ∃ ordered earlier extra,
      Many.Delta.read limits earlyWire =
        .ok ⟨input.baseInput.fields, ordered, earlier, .eos (earlyWire.len - 8)⟩ ∧
      Many.Delta.read limits laterWire =
        .ok ⟨input.baseInput.fields, ordered, earlier ++ extra, .eos (laterWire.len - 8)⟩ := by
  obtain ⟨ordered, cursor, earlier, ready, checked, parsed⟩ := emitted short
  obtain ⟨ordered', cursor', later, ready', checked', parsed'⟩ := emitted long
  change prepare limits input = .ok (ordered', cursor') at ready'
  have same := Except.ok.inj (ready.symm.trans ready')
  cases same
  obtain ⟨extra, order⟩ := steps_prefix checked checked'
  exact ⟨ordered, earlier, extra, parsed, order ▸ parsed'⟩

theorem replay_append_other (active : Dictionaries) (earlier : List Event) (id query : Int)
    (entries : DictionaryValues) (different : query ≠ id) :
    replay active (earlier ++ [.append id entries]) query = replay active earlier query := by
  induction earlier generalizing active with
  | nil => exact Many.Delta.append_other different entries
  | cons event earlier ih =>
    cases event <;> exact ih _

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer

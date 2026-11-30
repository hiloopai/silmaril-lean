module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Many.Delta
open Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many (Bases)

private theorem append_lookup (active : Bases) (id query : Int) (entries : DictionaryValues) :
    (appendValues id entries active).lookup query =
      if query = id then (active.lookup query).map (· ++ entries) else active.lookup query := by
  induction active with
  | nil => simp [appendValues, List.lookup]
  | cons pair rest ih =>
    obtain ⟨key, values⟩ := pair
    by_cases hit : id = key
    · subst key
      by_cases queried : query = id
      · subst query
        simp [appendValues, List.lookup]
      · simp [appendValues, List.lookup, queried, beq_eq_false_iff_ne.mpr queried]
    · by_cases queried : query = key
      · subst query
        simp [appendValues, hit, Ne.symm hit, List.lookup]
      · simp [appendValues, hit, List.lookup, beq_eq_false_iff_ne.mpr queried, ih]

private theorem apply_lookup (active : Bases) (event : Update) (id : Int) :
    (applyUpdate active event).lookup id =
      if id = event.id then applyToId (active.lookup id) event else active.lookup id := by
  cases delta : event.delta
  · by_cases same : id = event.id
    · simp [applyUpdate, applyToId, delta, same]
    · simp [applyUpdate, delta, List.lookup, same, beq_eq_false_iff_ne.mpr same]
  · simp [applyUpdate, applyToId, delta, append_lookup]

private theorem fold_lookup (active : Bases) (events : List Update) (id : Int) :
    (events.foldl applyUpdate active).lookup id =
      (events.filter (·.id == id)).foldl applyToId (active.lookup id) := by
  induction events generalizing active with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.foldl_cons]
    rw [ih, apply_lookup]
    by_cases same : id = event.id
    · simp [same]
    · simp [same, beq_eq_false_iff_ne.mpr (Ne.symm same)]

theorem replay_lookup (events : List Update) (id : Int) :
    (replay events).lookup id = (events.filter (·.id == id)).foldl applyToId none :=
  fold_lookup [] events id

private theorem decoded_wire {limits : File.Limits} {input : KBytes}
    {updates : List (UpdateBlock limits input)} {events : List Update}
    (wf : input.wf = true) (decoded : UpdatesDecoded updates events) :
    updates.length = events.length ∧
    ∀ (n : Nat) (block : UpdateBlock limits input) (event : Update), updates[n]? = some block → events[n]? = some event → block.Wire event := by
  induction decoded with
  | nil => simp
  | @cons update rest column tail read more ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro n block event selected observed
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected observed
      subst block
      subst event
      exact ⟨update.block.wire wf, update.block.bodyLength, update.kind, column,
        Stream.Internal.column_wire wf read, rfl⟩
    | succ n => exact ih.2 n block event selected observed

theorem update_exact {limits : File.Many.Delta.Limits} {input : KBytes} (index : Index limits input)
    {n : Nat} {event : Update} (selected : index.events[n]? = some event) :
    ∃ block, index.updates[n]? = some block ∧
      index.footer.dictionaries[n]? = some block.descriptor ∧ block.Wire event := by
  obtain ⟨lengths, wire⟩ := decoded_wire index.span.source index.decoded
  cases found : index.updates[n]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp found
    rw [lengths] at outside
    have absent : index.events[n]? = none := List.getElem?_eq_none_iff.mpr outside
    rw [absent] at selected
    contradiction
  | some block =>
    refine ⟨block, rfl, ?_, wire n block event found selected⟩
    rw [← index.updateOrder, List.getElem?_map, found]
    rfl

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Delta

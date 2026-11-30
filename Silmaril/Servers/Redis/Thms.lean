module

public import Silmaril.Servers.Redis.Defs
import Silmaril.Proofs.Servers.Redis.Core

public section

namespace Silmaril.Servers.Redis

theorem error_preserves_store {store next : Store} {command : Command} {reason : ExecutionError}
    (h : step store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.error_preserves_store h

/-- The executable sequential run satisfies the existing atomic-handler run relation. -/
theorem run_legal (store : Store) (schedule : List (Nat × Command)) :
    State.Legal atomic store (run store schedule).1 (run store schedule).2 :=
  Proofs.Servers.Redis.run_legal step store schedule

/-- The log preserves the entire schedule when replies are erased. -/
theorem run_occurrences (store : Store) (schedule : List (Nat × Command)) :
    (run store schedule).1.map (fun op => (op.id, op.req)) = schedule :=
  Proofs.Servers.Redis.run_occurrences step store schedule

theorem run_append (store : Store) (first second : List (Nat × Command)) :
    run store (first ++ second) =
      let left := run store first
      let right := run left.2 second
      (left.1 ++ right.1, right.2) :=
  Proofs.Servers.Redis.run_append step store first second

/-- Concurrent observations have a legal atomic execution from the initial store. -/
theorem concurrent_legal {store : Store} {history : History} {outcome : Observation}
    (h : concurrent store history outcome) : State.Legal atomic store outcome.1 outcome.2 := by
  obtain ⟨order, _, rfl⟩ := h
  exact run_legal store _

/-- Each input occurrence has exactly one log entry with its original command. -/
theorem concurrent_occurrences {store : Store} {history : History} {outcome : Observation}
    (h : concurrent store history outcome) :
    (outcome.1.map fun op => (op.id, op.req)).Perm
      (history.map fun request => (request.id, request.command)) := by
  obtain ⟨order, linearized, rfl⟩ := h
  rw [run_occurrences]
  exact linearized.2.1.map _

/-! ## Pointwise outcome order and feature restriction -/

theorem outcomes_le_iff {Input Result : Type} (left right : Outcomes Input Result) :
    left ≤ right ↔ ∀ store input result, left store input result → right store input result :=
  Iff.rfl

theorem mem_inf {Input Result : Type} (left right : Outcomes Input Result)
    (store : Store) (input : Input) (result : Result) :
    (left ⊓ right) store input result ↔ left store input result ∧ right store input result :=
  Iff.rfl

theorem mem_sup {Input Result : Type} (left right : Outcomes Input Result)
    (store : Store) (input : Input) (result : Result) :
    (left ⊔ right) store input result ↔ left store input result ∨ right store input result :=
  Iff.rfl

theorem mem_top {Input Result : Type} (store : Store) (input : Input) (result : Result) :
    (⊤ : Outcomes Input Result) store input result := trivial

theorem not_mem_bot {Input Result : Type} (store : Store) (input : Input) (result : Result) :
    ¬ (⊥ : Outcomes Input Result) store input result := id

theorem endings_mono {Input : Type} : Monotone (endings (Input := Input)) :=
  fun _ _ h _ _ _ ⟨observation, observed, same⟩ => ⟨observation, h _ _ _ observed, same⟩

theorem restrict_mono {Input Result : Type} {small large : Input → Prop}
    (h : ∀ i, small i → large i) (sem : Outcomes Input Result) :
    restrict small sem ≤ restrict large sem :=
  fun _ i _ ⟨admitted, result⟩ => ⟨h i admitted, result⟩

theorem sequentialFragment_mono : Monotone sequentialFragment :=
  fun _ _ h => restrict_mono (fun _ admitted command hc => h (admitted command hc)) _

theorem concurrentFragment_mono : Monotone concurrentFragment :=
  fun _ _ h => restrict_mono (fun _ admitted request hr => h (admitted request hr)) _

theorem sequentialFragment_inf (first second : Features) :
    sequentialFragment (first ∩ second) =
      sequentialFragment first ⊓ sequentialFragment second :=
  Proofs.Servers.Redis.sequentialFragment_inf first second

/-- Running all sequences over the union includes either fragment's runs. -/
theorem sequentialFragment_sup_le (first second : Features) :
    sequentialFragment first ⊔ sequentialFragment second ≤
      sequentialFragment (first ∪ second) :=
  sup_le (sequentialFragment_mono Set.subset_union_left)
    (sequentialFragment_mono Set.subset_union_right)

end Silmaril.Servers.Redis

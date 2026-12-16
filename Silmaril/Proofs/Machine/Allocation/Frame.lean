module

public import Silmaril.Machine.Allocation.Defs
import Std.Data.ExtHashMap.Lemmas

public section
namespace Silmaril.Proofs.Machine.Allocation

open Silmaril.Machine.Allocation

universe u v w f o

variable {ceiling : Nat} {Frame : Type v} {Id : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Family : Type f} {Owner : Type o} {scope : Scope ceiling Family Owner}
  {before after : State Frame Id Family Owner} {reply : Reply Id}

theorem lookup_insert_of_ne {AllocId : Type v} [BEq AllocId] [Hashable AllocId] [LawfulBEq AllocId]
    {Live : Type f} {Tombstone : Type o} (history : AllocationHistory AllocId Live Tombstone) {id query : AllocId}
    (other : query ≠ id) (entry : AllocationEntry Live Tombstone) :
    AllocationHistory.lookup (history.insert id entry) query = history.lookup query :=
  (Std.ExtHashMap.getElem?_insert (m := history)).trans (ite_eq_right (by simpa using Ne.symm other))

theorem lookup_preserved {input : Call Id} (step : Step scope input before reply after) :
    ∀ key, key ∉ writes input reply → after.lookupAllocation key = before.lookupAllocation key := by
  induction step with
  | mallocNonpositive | mallocFailure | freeNull | reallocFailure => intros; rfl
  | mallocSuccess =>
    intro key outside
    exact lookup_insert_of_ne _ (by simpa [writes] using outside) _
  | freeLive =>
    intro key outside
    exact lookup_insert_of_ne _ (by simpa [writes] using outside) _
  | reallocNull _ ih => exact ih
  | reallocNonpositive nonpositive =>
    intro key outside
    exact lookup_insert_of_ne _ (by simpa [writes, nonpositive] using outside) _
  | reallocInPlace =>
    intro key outside
    exact lookup_insert_of_ne _ (by simpa [writes] using outside) _
  | reallocMoved =>
    intro key outside
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact (lookup_insert_of_ne _ outside.2 _).trans (lookup_insert_of_ne _ outside.1 _)

theorem reframe {input : Call Id} (step : Step scope input before reply after) {Other : Type w}
    (objects : Other) :
    Step scope input (before.reframe objects) reply (after.reframe objects) := by
  induction step with
  | mallocNonpositive h => exact .mallocNonpositive h
  | mallocFailure h => exact .mallocFailure h
  | mallocSuccess h n k e => exact .mallocSuccess h n k e
  | freeNull => exact .freeNull
  | freeLive h => exact .freeLive h
  | reallocNull _ ih => exact .reallocNull ih
  | reallocNonpositive h o => exact .reallocNonpositive h o
  | reallocFailure h o => exact .reallocFailure h o
  | reallocInPlace h n k o => exact .reallocInPlace h n k o
  | reallocMoved h n k o fresh => exact .reallocMoved h n k o fresh

theorem reframe_iff {input : Call Id} {Other : Type w} (objects : Other) :
    Step scope input before reply after ↔
      after.objectHistory = before.objectHistory ∧
      Step scope input (before.reframe objects) reply (after.reframe objects) := by
  constructor
  · intro run
    refine ⟨?_, reframe run objects⟩
    induction run <;> first | rfl | assumption
  · rintro ⟨eq, run⟩
    have go := reframe run before.objectHistory
    have out : (after.reframe objects).reframe before.objectHistory = after := by rw [← eq]; rfl
    rw [out] at go
    exact go

end Silmaril.Proofs.Machine.Allocation

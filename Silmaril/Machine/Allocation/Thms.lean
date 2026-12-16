module

public import Silmaril.Machine.Allocation.Defs
import Std.Data.ExtHashMap.Lemmas
import Silmaril.Proofs.Machine.Allocation.Frame

public section
namespace Silmaril.Machine.Allocation

universe u v w f o l t

variable {AllocId : Type v} [BEq AllocId] [Hashable AllocId] [LawfulBEq AllocId]
  {Live : Type l} {Tombstone : Type t}

namespace AllocationHistory

@[simp] theorem lookup_empty (id : AllocId) :
    AllocationHistory.lookup (∅ : AllocationHistory AllocId Live Tombstone) id = none :=
  Std.ExtHashMap.getElem?_empty

@[simp] theorem lookup_insert_self (history : AllocationHistory AllocId Live Tombstone)
    (id : AllocId) (entry : AllocationEntry Live Tombstone) :
    AllocationHistory.lookup (history.insert id entry) id = some entry :=
  Std.ExtHashMap.getElem?_insert_self (m := history)

theorem lookup_insert_of_ne (history : AllocationHistory AllocId Live Tombstone) {id query : AllocId}
    (other : query ≠ id) (entry : AllocationEntry Live Tombstone) :
    AllocationHistory.lookup (history.insert id entry) query = history.lookup query :=
  Proofs.Machine.Allocation.lookup_insert_of_ne history other entry

end AllocationHistory

variable {ceiling : Nat} {Frame : Type v} {Id : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Family : Type f} {Owner : Type o} {scope : Scope ceiling Family Owner}
  {before after : State Frame Id Family Owner} {reply : Reply Id}

/-- Allocation calls preserve all entries outside their reply-dependent footprint. -/
theorem lookup_preserved {input : Call Id} (step : Step scope input before reply after) :
    ∀ key, key ∉ writes input reply → after.lookupAllocation key = before.lookupAllocation key :=
  Proofs.Machine.Allocation.lookup_preserved step

/-- Attaching a different frame changes neither the reply nor either allocation table. -/
theorem Step.reframe {input : Call Id} (step : Step scope input before reply after) {Other : Type w}
    (objects : Other) :
    Step scope input (before.reframe objects) reply (after.reframe objects) :=
  Proofs.Machine.Allocation.reframe step objects

/-- Erasing the independent history is exact for transitions that preserve it. -/
theorem reframe_iff {input : Call Id} {Other : Type w} (objects : Other) :
    Step scope input before reply after ↔
      after.objectHistory = before.objectHistory ∧
      Step scope input (before.reframe objects) reply (after.reframe objects) :=
  Proofs.Machine.Allocation.reframe_iff objects

end Silmaril.Machine.Allocation

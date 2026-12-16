module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Deref.Defs

public section
namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Deref

open InitializedPointers Preexec

/-- An installed dereference equality can hold while its Boolean result is
false. The explanation is precisely a selected Kill with intersecting
provenance, not equality of pointer addresses or a reported race. -/
theorem binding_false_iff (id : ActionId) (guard : Bool) (ptr : ObjectFields) (kills : List KillRow) :
    binding id guard ptr kills false = true ↔
      ∃ k ∈ kills, guard = true ∧ k.guard = true ∧ id ≠ k.id ∧ k.beforeKill = false ∧
        ptr.provenance = k.pointer.provenance := by
  simp [binding, result, List.any_eq_true, pair, singletonIntersects, and_assoc]

end Silmaril.Cerberus.Bmc.InitializedLifetime.Deref

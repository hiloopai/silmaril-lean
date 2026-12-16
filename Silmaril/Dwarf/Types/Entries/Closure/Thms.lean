module

public import Silmaril.Dwarf.Types.Entries.Closure.Defs
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Reach
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Order
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Plan

/-! # Exact transitive storage closure -/

public section
namespace Silmaril.Dwarf.Types.Entries.Closure

open Info (Catalog Target)
variable {cat : Catalog} {roots : List Target} {d x : Target}

/-- Computational edges are exactly the uniquely resolved type references. -/
theorem links_iff : x ∈ links cat d ↔ Edge cat d x :=
  Proofs.Dwarf.Types.Entries.Closure.linked

/-- The finite search computes precisely unbounded reachability, even on cyclic graphs. -/
theorem discover_iff (hr : ∀ z ∈ roots, z ∈ catalogEntries cat) :
    d ∈ discover cat roots ↔ Reach cat roots d :=
  Proofs.Dwarf.Types.Entries.Closure.discovery hr

/-- Scheduling loses no entry and permits neither a later nor a self storage dependency. -/
theorem schedule_order {ds out : List Target} {n : Nat} (ok : schedule cat n ds = some out) :
    ds.Perm out ∧ out.Pairwise (fun d x => x ∉ needs cat d) ∧
      ∀ d ∈ out, d ∉ needs cat d :=
  Proofs.Dwarf.Types.Entries.Closure.order ok

/-- Existence of a strictly decreasing storage rank suffices. The caller
supplies neither the rank nor an order to the algorithm. -/
theorem schedule_complete {ds : List Target} {rank : Target → Nat}
    (hr : Ranked cat ds rank) : ∃ out, schedule cat ds.length ds = some out :=
  Proofs.Dwarf.Types.Entries.Closure.complete _ (Nat.le_refl _) hr

/-- Exact closure and eventual scheduling together. Pointer targets may form
cycles, and declarations need no invented sizes. -/
theorem plan_complete {rank : Target → Nat} (hr : ∀ z ∈ roots, z ∈ catalogEntries cat)
    (h : ∀ z, Reach cat roots z → ∀ y ∈ needs cat z, rank y < rank z) :
    ∃ ds, plan cat roots = some ds ∧ ∀ y, y ∈ ds ↔ Reach cat roots y :=
  Proofs.Dwarf.Types.Entries.Closure.complete_plan hr h

end Silmaril.Dwarf.Types.Entries.Closure

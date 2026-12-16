module

public import Silmaril.Dwarf.Types.Entries.Closure.Defs
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Reach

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

end Silmaril.Dwarf.Types.Entries.Closure

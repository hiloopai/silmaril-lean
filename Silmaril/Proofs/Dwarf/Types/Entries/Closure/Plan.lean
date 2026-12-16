module

public import Silmaril.Dwarf.Types.Entries.Closure.Model
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Order
import Silmaril.Proofs.Dwarf.Types.Entries.Closure.Reach

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Closure

open Silmaril.Dwarf Silmaril.Dwarf.Types.Entries.Closure
open Info (Catalog Target)

variable {cat : Catalog} {roots ds : List Target} {d : Target}

theorem exact_plan (hr : ∀ z ∈ roots, z ∈ catalogEntries cat) (h : plan cat roots = some ds) :
    d ∈ ds ↔ Reach cat roots d := by
  unfold plan at h
  obtain ⟨ord, ho, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := (order ho).1.mem_iff (a := d)
  rw [← discovery hr, hm]
  simp [arrange, List.mem_filter]
  cases incomplete cat ord.length d <;> simp

theorem complete_plan {rank : Target → Nat} (hr : ∀ z ∈ roots, z ∈ catalogEntries cat)
    (h : ∀ z, Reach cat roots z → ∀ y ∈ needs cat z, rank y < rank z) :
    ∃ ds, plan cat roots = some ds ∧ ∀ x, x ∈ ds ↔ Reach cat roots x := by
  have ranked : Ranked cat (discover cat roots) rank := fun z hz => h z ((discovery hr).mp hz)
  obtain ⟨out, ho⟩ := complete _ (Nat.le_refl _) ranked
  have hp : plan cat roots = some (arrange cat out) := by simp [plan, ho]
  exact ⟨_, hp, fun _ => exact_plan hr hp⟩

end Silmaril.Proofs.Dwarf.Types.Entries.Closure

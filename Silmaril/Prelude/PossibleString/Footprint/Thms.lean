module
public import Silmaril.Prelude.PossibleString.Footprint.Defs
@[expose] public section
namespace Silmaril.PossibleString
universe u
variable {α : Type u}
namespace Footprint
@[simp] theorem restrict_zero (fp : Footprint α) (start : Nat) : restrict fp start 0 = empty := by
  apply ext
  intro i
  change (if start ≤ i ∧ i < start + 0 then fp.point i else ∅) = ∅
  simp
@[simp] theorem mem_erase (origin i : Nat) (fp : Footprint α) : i ∈ erase origin fp ↔ origin + i ∈ fp := Iff.rfl
theorem empty_support : support (empty : Footprint α) = ∅ := by
  ext i
  change (∅ : Set α).Nonempty ↔ False
  simp
end Footprint
end Silmaril.PossibleString

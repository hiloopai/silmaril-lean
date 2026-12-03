module
import Silmaril.Prelude.PossibleString.Footprint.Defs
namespace Silmaril.Proofs.Prelude.PossibleString.Footprint
open Silmaril.PossibleString
universe u
variable {α : Type u}

theorem restrict_zero (fp : Footprint α) (start : Nat) : Footprint.restrict fp start 0 = Footprint.empty := by
  apply Footprint.ext
  intro i
  change (if start ≤ i ∧ i < start + 0 then fp.point i else ∅) = ∅
  simp

theorem mem_erase (origin i : Nat) (fp : Footprint α) : i ∈ Footprint.erase origin fp ↔ origin + i ∈ fp := Iff.rfl

theorem empty_support : Footprint.support (Footprint.empty : Footprint α) = ∅ := by
  ext i
  change (∅ : Set α).Nonempty ↔ False
  simp
end Silmaril.Proofs.Prelude.PossibleString.Footprint

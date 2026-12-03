module
import Silmaril.Prelude.PossibleString.Footprint.Thms
namespace Silmaril.PossibleString.Footprint.Tests
private def left : Footprint := ⟨{0, 2}⟩
private def right : Footprint := ⟨{1, 2}⟩
example : 0 ∈ left := by simp [left]
example : 1 ∈ union left right := by simp [left, right]
example : 0 ∈ diff left right := by simp [left, right]
example : inter left right = ⟨{2}⟩ := by ext i; simp [left, right]
end Silmaril.PossibleString.Footprint.Tests

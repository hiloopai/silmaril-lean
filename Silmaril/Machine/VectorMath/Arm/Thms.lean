module

public import Silmaril.Machine.VectorMath.Arm.Defs

public section
namespace Silmaril.Machine.VectorMath

theorem Neon.tiling (e : Element) : Neon.lanes e * e.bits = 128 := by
  cases e <;> decide

theorem Neon.cmeq_true {e : Element} (x y : Neon.Data e) (i : Fin (Neon.lanes e)) :
    Neon.cmeq x y i = BitVec.allOnes e.bits ↔ x i = y i := by
  have hn : e.bits ≠ 0 := by cases e <;> decide
  by_cases h : x i = y i <;> simp [Neon.cmeq, h, hn]

namespace Sve
variable {s : Shape} (pg : Pred s) (x y off : Data s)

theorem tiling (s : Shape) : s.lanes * s.element.bits = s.bits := by
  unfold Shape.lanes Shape.bits
  cases s.element <;> simp only [Element.bits] <;> omega

/-- Exactly the possible completions of a don't-care result. -/
theorem select_range (z : Data s) :
    (∃ inactive, select pg x inactive = z) ↔ ∀ i, pg i = true → z i = x i := by
  constructor
  · rintro ⟨_, rfl⟩ i hi; simp [select, Numeric.Vec.select, hi]
  · intro h; exact ⟨z, funext fun i => by by_cases hi : pg i <;> simp [select, Numeric.Vec.select, hi, h]⟩

theorem add_full (h : ∀ i, pg i = true) : add pg off x y = fun i => x i + y i := by
  funext i; simp [add, select, Numeric.Vec.select, Numeric.Vec.zipWith, h i]

theorem cmpeq_true (i : Fin s.lanes) : cmpeq pg x y i = true ↔ pg i = true ∧ x i = y i := by
  simp [cmpeq]

end Sve
end Silmaril.Machine.VectorMath

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite propagation with separate local error budgets for each operation. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Witness

variable {a b c x y z r p ex ey ez da dm : ℝ}

theorem add_bound (hx : |a - x| ≤ ex) (hy : |b - y| ≤ ey)
    (ha : |r - (a + b)| ≤ da) :
    |r - (x + y)| ≤ da + (ex + ey) := by
  calc
    |r - (x + y)| ≤ |r - (a + b)| + |(a + b) - (x + y)| := abs_sub_le _ _ _
    _ = |r - (a + b)| + |(a - x) + (b - y)| := by rw [add_sub_add_comm]
    _ ≤ da + (ex + ey) := add_le_add ha ((abs_add_le _ _).trans (add_le_add hx hy))

theorem mul_bound (hy : |b - y| ≤ ey) (hz : |c - z| ≤ ez)
    (hm : |p - b * c| ≤ dm) :
    |p - y * z| ≤ dm + (ey * |z| + |b| * ez) := by
  have h : b * c - y * z = (b - y) * z + b * (c - z) := by ring
  calc
    |p - y * z| ≤ |p - b * c| + |b * c - y * z| := abs_sub_le _ _ _
    _ ≤ dm + (|(b - y) * z| + |b * (c - z)|) := by rw [h]; exact add_le_add hm (abs_add_le _ _)
    _ ≤ dm + (ey * |z| + |b| * ez) := by
      rw [abs_mul, abs_mul]
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_right hy (abs_nonneg _)) (mul_le_mul_of_nonneg_left hz (abs_nonneg _)))

theorem lt_of_margin (hx : |a - x| ≤ ex) (hy : |b - y| ≤ ey)
    (h : ex + ey < b - a) : a < b ∧ x < y := by
  have hx0 := (abs_nonneg _).trans hx
  have hy0 := (abs_nonneg _).trans hy
  obtain ⟨hl, _⟩ := abs_le.mp hx
  obtain ⟨_, hu⟩ := abs_le.mp hy
  constructor <;> linarith

end Silmaril.Proofs.Numeric.Approx.Witness

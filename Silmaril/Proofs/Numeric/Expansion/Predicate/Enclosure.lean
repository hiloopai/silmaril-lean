module

public import Silmaril.Numeric.Expansion.Predicate.Defs
import Silmaril.Numeric.Expansion.Filter.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Expansion.Predicate

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion.Filter
open Silmaril.Numeric.Expansion.Predicate

variable {F : Std.Interchange}

private theorem diff_error (a c : Binary F) (ha : Finite a) (hc : Finite c)
    {d : ℕ} (had : shift a ≤ d) (hcd : shift c ≤ d) :
    |(value a - value c) / step F d - (↑(rounded a d - rounded c d) : ℚ)| ≤ 1 := by
  have h₁ := abs_le.mp (rounded_error a ha had)
  have h₂ := abs_le.mp (rounded_error c hc hcd)
  rw [sub_div, Int.cast_sub, abs_le]
  constructor <;> linarith

/-- The cross term matters even when both rounded differences vanish. -/
private theorem product_error {x y X Y : ℚ} (hx : |x - X| ≤ 1) (hy : |y - Y| ≤ 1) :
    |x * y - X * Y| ≤ |X| + |Y| + 1 := by
  calc
    _ = |X * (y - Y) + (x - X) * Y + (x - X) * (y - Y)| := by congr 1; ring
    _ ≤ (|X * (y - Y)| + |(x - X) * Y|) + |(x - X) * (y - Y)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |X| * 1 + 1 * |Y| + 1 * 1 := by
      simp only [abs_mul]
      gcongr
    _ = _ := by ring

theorem enclosure (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    |determinant a b c / areaUnit a b c - (estimate a b c).center| ≤
      (estimate a b c).radius := by
  let x := axisShift a.x b.x c.x
  let y := axisShift a.y b.y c.y
  have ax := diff_error a.x c.x ha.1 hc.1 (d := x)
    (by unfold x axisShift; omega) (by unfold x axisShift; omega)
  have bx := diff_error b.x c.x hb.1 hc.1 (d := x)
    (by unfold x axisShift; omega) (by unfold x axisShift; omega)
  have ay := diff_error a.y c.y ha.2 hc.2 (d := y)
    (by unfold y axisShift; omega) (by unfold y axisShift; omega)
  have by' := diff_error b.y c.y hb.2 hc.2 (d := y)
    (by unfold y axisShift; omega) (by unfold y axisShift; omega)
  have h₁ := abs_le.mp (product_error ax by')
  have h₂ := abs_le.mp (product_error ay bx)
  rw [div_mul_div_comm] at h₁ h₂
  rw [mul_comm (step F y)] at h₂
  unfold x y at h₁ h₂
  unfold determinant areaUnit estimate
  rw [sub_div, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem diff_bound (a c : Binary F) {d : ℕ}
    (ha : shift a + (F.t + 1 - 29) ≤ d) (hc : shift c + (F.t + 1 - 29) ≤ d) :
    |rounded a d - rounded c d| ≤ 2 ^ 30 := by
  calc
    _ ≤ |rounded a d| + |rounded c d| := abs_sub _ _
    _ ≤ 2 ^ 29 + 2 ^ 29 := add_le_add (rounded_bound a ha) (rounded_bound c hc)
    _ = _ := by norm_num

private theorem center_bound {x y u v B : ℤ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |x * y - u * v| ≤ 2 * B ^ 2 := by
  have hB := (abs_nonneg x).trans hx
  calc
    _ ≤ |x * y| + |u * v| := abs_sub _ _
    _ ≤ B * B + B * B := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

theorem estimate_bound (a b c : Point F) :
    |(estimate a b c).center| ≤ 2 ^ 61 ∧
    0 ≤ (estimate a b c).radius ∧ (estimate a b c).radius ≤ 2 ^ 32 + 2 := by
  let x := axisShift a.x b.x c.x
  let y := axisShift a.y b.y c.y
  have ax := diff_bound a.x c.x (d := x)
    (by unfold x axisShift; omega) (by unfold x axisShift; omega)
  have bx := diff_bound b.x c.x (d := x)
    (by unfold x axisShift; omega) (by unfold x axisShift; omega)
  have ay := diff_bound a.y c.y (d := y)
    (by unfold y axisShift; omega) (by unfold y axisShift; omega)
  have by' := diff_bound b.y c.y (d := y)
    (by unfold y axisShift; omega) (by unfold y axisShift; omega)
  refine ⟨(center_bound ax by' ay bx).trans (by norm_num), ?_, ?_⟩
  · simp only [estimate]; positivity
  · unfold x at ax bx
    unfold y at ay by'
    simp only [estimate]
    omega

theorem gridDet_bound (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    |gridDet a b c| < 2 ^ (2 * indexBits F + 3) := by
  let K := (2 : ℤ) ^ indexBits F
  have diff (p q : Binary F) (hp : Finite p) (hq : Finite q) :
      |index p - index q| ≤ 2 * K - 1 := by
    have h₁ := index_bound p hp
    have h₂ := index_bound q hq
    have h₃ := abs_sub (index p) (index q)
    unfold K
    omega
  have hk : 1 ≤ K := by unfold K; exact one_le_pow₀ (by norm_num)
  calc
    _ ≤ 2 * (2 * K - 1) ^ 2 := center_bound
      (diff _ _ ha.1 hc.1) (diff _ _ hb.2 hc.2) (diff _ _ ha.2 hc.2) (diff _ _ hb.1 hc.1)
    _ < 8 * K ^ 2 := by nlinarith only [hk]
    _ = _ := by unfold K; rw [pow_add, mul_comm 2 (indexBits F), pow_mul]; ring

end Silmaril.Proofs.Numeric.Expansion.Predicate

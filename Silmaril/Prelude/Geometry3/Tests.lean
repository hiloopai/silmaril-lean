module

import Silmaril.Prelude.Geometry3.Thms
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

namespace Silmaril.Geometry3.Tests

open scoped RealInnerProductSpace

example : (Vec3.mk 2 3 5 - Vec3.mk 1 4 2 : Vec3 ℤ) 1 = -1 := by decide +kernel

example : Vec3.dot (Vec3.mk (1 : ℤ) 2 3) (Vec3.mk 4 5 6) = 32 := by decide +kernel

example : Vec3.cross (Vec3.mk (1 : ℤ) 0 0) (Vec3.mk 0 1 0) = Vec3.mk 0 0 1 := by
  decide +kernel

example : Vec3.cross (Vec3.mk (0 : ℤ) 1 0) (Vec3.mk 1 0 0) = Vec3.mk 0 0 (-1) := by
  decide +kernel

example (p : Point) : ofEuclidean (toEuclidean p) = p := by simp

example (a : ℝ) (p q : Point) :
    toEuclidean (a • p + q) = a • toEuclidean p + toEuclidean q := by simp

example (u v : Euclidean3) : ofEuclidean (u - v) = ofEuclidean u - ofEuclidean v := by simp

example (u v : Euclidean3) : |(ofEuclidean u).dot (ofEuclidean v)| ≤ ‖u‖ * ‖v‖ := by
  simpa only [dot_ofEuclidean] using abs_real_inner_le_norm u v

example (v : Euclidean3) : norm (ofEuclidean v) ^ 2 = ⟪v, v⟫ := by
  simpa only [norm_ofEuclidean] using (real_inner_self_eq_norm_sq v).symm

example (p center : Point) (r : ℝ) :
    p ∈ ball center r ↔ toEuclidean p ∈ Metric.ball (toEuclidean center) r := by
  rw [← preimage_toEuclidean_ball, Set.mem_preimage]

example (p center : Point) (r : ℝ) :
    p ∈ closedBall center r ↔ toEuclidean p ∈ Metric.closedBall (toEuclidean center) r := by
  rw [← preimage_toEuclidean_closedBall, Set.mem_preimage]

private theorem distance_three_four : distance (Vec3.mk 3 4 0) 0 = 5 := by
  rw [distance_eq_norm_sub, sub_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm_sq_eq_dot, Vec3.dot_eq]
  norm_num [Vec3.x, Vec3.y, Vec3.z]

-- The same coordinates have supremum norm 4 and Euclidean norm 5.
example : ‖(Vec3.mk 3 4 0 : Point)‖ = 4 ∧ ‖(!₂[3, 4, 0] : Euclidean3)‖ = 5 := by
  constructor
  · apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      intro i
      fin_cases i <;> norm_num [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (Vec3.mk (3 : ℝ) 4 0) 1
  · change ‖toEuclidean (Vec3.mk 3 4 0)‖ = 5
    simpa only [distance_eq_dist, map_zero, dist_zero_right] using distance_three_four

example : Vec3.mk 3 4 0 ∈ closedBall 0 5 := by simp [distance_three_four]

example : Vec3.mk 3 4 0 ∉ ball 0 5 := by simp [distance_three_four]

example : Vec3.mk 3 4 0 ∈ halfspace (Vec3.mk 0 1 0) 4 := by
  rw [mem_halfspace, Vec3.dot_eq]
  norm_num [Vec3.x, Vec3.y, Vec3.z]

example (lower upper : Point) (h : upper 0 < lower 0) (p : Point) : p ∉ box lower upper := by
  intro hp
  obtain ⟨hl, hu⟩ := (mem_box lower upper p).mp hp 0
  exact h.not_ge (hl.trans hu)

private noncomputable def reverseAxes : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3 :=
  LinearIsometryEquiv.neg ℝ

example (p : Point) (i : Fin 3) : transform reverseAxes p i = -p i := rfl

example : transform reverseAxes (Vec3.mk 3 4 0) ∈ closedBall (transform reverseAxes 0) 5 :=
  (transform_mem_closedBall_iff reverseAxes 0 (Vec3.mk 3 4 0) 5).2 (by simp [distance_three_four])

end Silmaril.Geometry3.Tests

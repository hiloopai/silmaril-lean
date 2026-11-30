module

import Silmaril.Prelude.Geometry3.Thms
meta import Mathlib.Tactic.NormNum

namespace Silmaril.Geometry3.Tests

example : (Vec3.mk 2 3 5 - Vec3.mk 1 4 2 : Vec3 ℤ) 1 = -1 := by decide +kernel

example : Vec3.dot (Vec3.mk (1 : ℤ) 2 3) (Vec3.mk 4 5 6) = 32 := by decide +kernel

example : Vec3.cross (Vec3.mk (1 : ℤ) 0 0) (Vec3.mk 0 1 0) = Vec3.mk 0 0 1 := by
  decide +kernel

example : Vec3.cross (Vec3.mk (0 : ℤ) 1 0) (Vec3.mk 1 0 0) = Vec3.mk 0 0 (-1) := by
  decide +kernel

example (p : Point) : ofEuclidean (toEuclidean p) = p := by simp

private theorem distance_three_four : distance (Vec3.mk 3 4 0) 0 = 5 := by
  rw [distance_eq_norm_sub, sub_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm_sq_eq_dot, Vec3.dot_eq]
  norm_num [Vec3.x, Vec3.y, Vec3.z]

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

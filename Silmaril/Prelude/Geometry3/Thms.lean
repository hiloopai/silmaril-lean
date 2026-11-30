module

public import Silmaril.Prelude.Geometry3.Defs
public import Silmaril.Prelude.Vec3.Thms
import Silmaril.Proofs.Prelude.Geometry3.Basic

public section

namespace Silmaril.Geometry3

open scoped RealInnerProductSpace

@[simp] theorem toEuclidean_apply (p : Point) (i : Fin 3) : toEuclidean p i = p i := rfl

@[simp] theorem ofEuclidean_apply (p : Euclidean3) (i : Fin 3) : ofEuclidean p i = p i := rfl

@[simp] theorem ofEuclidean_toEuclidean (p : Point) : ofEuclidean (toEuclidean p) = p :=
  euclideanEquiv.symm_apply_apply p

@[simp] theorem toEuclidean_ofEuclidean (p : Euclidean3) : toEuclidean (ofEuclidean p) = p :=
  euclideanEquiv.apply_symm_apply p

/-- Express the Euclidean length of coordinates using Mathlib's norm. -/
theorem norm_eq_norm (v : Point) : norm v = ‖toEuclidean v‖ := rfl

/-- Express the Euclidean distance of coordinates using Mathlib's distance. -/
theorem distance_eq_dist (p q : Point) : distance p q = dist (toEuclidean p) (toEuclidean q) := rfl

@[simp] theorem norm_ofEuclidean (v : Euclidean3) : norm (ofEuclidean v) = ‖v‖ := by
  simp only [norm_eq_norm, toEuclidean_ofEuclidean]

/-- Taking coordinates preserves the original mathlib Euclidean distance. -/
@[simp] theorem distance_ofEuclidean (p q : Euclidean3) :
    distance (ofEuclidean p) (ofEuclidean q) = dist p q := by
  simp only [distance_eq_dist, toEuclidean_ofEuclidean]

theorem dot_eq_inner (u v : Vec3 ℝ) : u.dot v = ⟪toEuclidean u, toEuclidean v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm u v

@[simp] theorem dot_ofEuclidean (u v : Euclidean3) :
    (ofEuclidean u).dot (ofEuclidean v) = ⟪u, v⟫ := by
  simp only [dot_eq_inner, toEuclidean_ofEuclidean]

theorem norm_sq_eq_dot (v : Vec3 ℝ) : norm v ^ 2 = v.dot v := by
  rw [dot_eq_inner]
  exact (real_inner_self_eq_norm_sq _).symm

theorem abs_dot_le_norm_mul (u v : Vec3 ℝ) : |u.dot v| ≤ norm u * norm v := by
  rw [dot_eq_inner]
  exact abs_real_inner_le_norm _ _

theorem norm_nonneg (v : Vec3 ℝ) : 0 ≤ norm v := _root_.norm_nonneg _

theorem norm_add_le (u v : Vec3 ℝ) : norm (u + v) ≤ norm u + norm v := by
  change ‖euclideanEquiv (u + v)‖ ≤ _
  rw [map_add]
  exact _root_.norm_add_le _ _

theorem distance_eq_norm_sub (p q : Point) : distance p q = norm (p - q) := by
  change dist (euclideanEquiv p) (euclideanEquiv q) = ‖euclideanEquiv (p - q)‖
  rw [map_sub, dist_eq_norm]

@[simp] theorem distance_eq_zero_iff (p q : Point) : distance p q = 0 ↔ p = q :=
  dist_eq_zero.trans euclideanEquiv.injective.eq_iff

theorem distance_triangle (p q r : Point) : distance p r ≤ distance p q + distance q r :=
  dist_triangle (toEuclidean p) (toEuclidean q) (toEuclidean r)

/-- Perturbing both endpoints changes the distance by at most the sum of their errors. -/
theorem abs_distance_sub_le (p q p' q' : Point) :
    |distance p q - distance p' q'| ≤ distance p p' + distance q q' := by
  simpa only [distance, Real.dist_eq] using
    dist_dist_dist_le (toEuclidean p) (toEuclidean q) (toEuclidean p') (toEuclidean q')

/-- Each absolute coordinate difference is bounded by the Euclidean distance. -/
theorem abs_sub_le_distance (p q : Point) (i : Fin 3) : |p i - q i| ≤ distance p q := by
  simpa only [distance, Real.dist_eq, toEuclidean_apply] using
    PiLp.dist_apply_le (toEuclidean p) (toEuclidean q) i

theorem distance_add_right (p q offset : Point) : distance (p + offset) (q + offset) = distance p q := by
  simp only [distance_eq_norm_sub, add_sub_add_right_eq_sub]

/-- The displacement error is at most the sum of the errors of its two endpoints. -/
theorem sub_error_le (a b aApprox bApprox : Point) {aError bError : ℝ}
    (ha : distance aApprox a ≤ aError) (hb : distance bApprox b ≤ bError) :
    distance (aApprox - bApprox) (a - b) ≤ aError + bError :=
  Proofs.Prelude.Geometry3.sub_error_le a b aApprox bApprox ha hb

@[simp] theorem toEuclidean_transform (f : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (p : Point) :
    toEuclidean (transform f p) = f (toEuclidean p) :=
  toEuclidean_ofEuclidean _

@[simp] theorem distance_transform (f : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (p q : Point) :
    distance (transform f p) (transform f q) = distance p q := by
  simp only [distance_eq_dist, toEuclidean_transform, f.isometry.dist_eq]

/-- Compare two isometries at the reference input, then add the input error. -/
theorem transform_error_le (reference approx : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3)
    (input inputApprox : Euclidean3) {transformError : ℝ}
    (h : ‖approx input - reference input‖ ≤ transformError) :
    ‖approx inputApprox - reference input‖ ≤ ‖inputApprox - input‖ + transformError :=
  Proofs.Prelude.Geometry3.transform_error_le reference approx input inputApprox h

@[simp] theorem mem_box (lower upper p : Point) :
    p ∈ box lower upper ↔ ∀ i, lower i ≤ p i ∧ p i ≤ upper i := by
  change ((∀ i, lower i ≤ p i) ∧ (∀ i, p i ≤ upper i)) ↔ _
  exact forall_and.symm

@[simp] theorem mem_halfspace (normal : Vec3 ℝ) (offset : ℝ) (p : Point) :
    p ∈ halfspace normal offset ↔ normal.dot p ≤ offset := Iff.rfl

@[simp] theorem mem_ball (center : Point) (radius : ℝ) (p : Point) :
    p ∈ ball center radius ↔ distance p center < radius := Iff.rfl

@[simp] theorem mem_closedBall (center : Point) (radius : ℝ) (p : Point) :
    p ∈ closedBall center radius ↔ distance p center ≤ radius := Iff.rfl

@[simp] theorem preimage_toEuclidean_ball (center : Point) (radius : ℝ) :
    toEuclidean ⁻¹' Metric.ball (toEuclidean center) radius = ball center radius := rfl

@[simp] theorem preimage_toEuclidean_closedBall (center : Point) (radius : ℝ) :
    toEuclidean ⁻¹' Metric.closedBall (toEuclidean center) radius = closedBall center radius := rfl

/-- A common Euclidean isometry preserves closed-ball membership. -/
theorem transform_mem_closedBall_iff (f : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (center p : Point)
    (radius : ℝ) : transform f p ∈ closedBall (transform f center) radius ↔
      p ∈ closedBall center radius := by
  simp

end Silmaril.Geometry3

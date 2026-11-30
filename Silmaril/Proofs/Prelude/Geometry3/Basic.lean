module

public import Silmaril.Prelude.Geometry3.Defs

public section

namespace Silmaril.Proofs.Prelude.Geometry3

open Silmaril.Geometry3

theorem sub_error_le (a b aApprox bApprox : Point) {aError bError : ℝ}
    (ha : distance aApprox a ≤ aError) (hb : distance bApprox b ≤ bError) :
    distance (aApprox - bApprox) (a - b) ≤ aError + bError := by
  simp only [distance, dist_eq_norm, map_sub] at ha hb ⊢
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem transform_error_le (reference approx : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3)
    (input inputApprox : Euclidean3) {transformError : ℝ}
    (h : ‖approx input - reference input‖ ≤ transformError) :
    ‖approx inputApprox - reference input‖ ≤ ‖inputApprox - input‖ + transformError := by
  have hTriangle := dist_triangle (approx inputApprox) (approx input) (reference input)
  rw [approx.isometry.dist_eq] at hTriangle
  simp only [dist_eq_norm] at hTriangle
  exact hTriangle.trans (add_le_add le_rfl h)

end Silmaril.Proofs.Prelude.Geometry3

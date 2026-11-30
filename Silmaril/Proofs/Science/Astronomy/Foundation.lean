module

public import Silmaril.Science.Astronomy.Foundation.Defs
import Mathlib.Tactic.Abel

public section

namespace Silmaril.Proofs.Science.Astronomy.Foundation

open Silmaril.Science.Astronomy

theorem wrapSigned_mem (angle : ℝ) : wrapSigned angle ∈ Set.Ioc (-Real.pi) Real.pi := by
  simpa only [wrapSigned, neg_add_eq_sub, two_mul, add_sub_cancel_left] using
    toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) angle

theorem wrapSigned_of_mem {angle : ℝ} (h : angle ∈ Set.Ioc (-Real.pi) Real.pi) :
    wrapSigned angle = angle := by
  apply (toIocMod_eq_self Real.two_pi_pos).2
  simpa only [neg_add_eq_sub, two_mul, add_sub_cancel_left] using h

private theorem abs_wrapSigned_le (angle : ℝ) : |wrapSigned angle| ≤ |angle| := by
  by_cases h : Real.pi ≤ |angle|
  · have hw := wrapSigned_mem angle
    exact (abs_le.mpr ⟨hw.1.le, hw.2⟩).trans h
  · have ha := abs_lt.mp (lt_of_not_ge h)
    rw [wrapSigned_of_mem ⟨ha.1, ha.2.le⟩]

theorem angleDistance_le_abs_sub (a b : ℝ) : angleDistance a b ≤ |a - b| :=
  abs_wrapSigned_le (a - b)

theorem angleDistance_triangle (a b c : ℝ) :
    angleDistance a c ≤ angleDistance a b + angleDistance b c := by
  have turns (x : ℝ) :
      x - wrapSigned x = toIocDiv Real.two_pi_pos (-Real.pi) x • (2 * Real.pi) :=
    self_sub_toIocMod Real.two_pi_pos (-Real.pi) x
  have hWrap :
      wrapSigned (a - c) = wrapSigned (wrapSigned (a - b) + wrapSigned (b - c)) := by
    apply (toIocMod_eq_toIocMod Real.two_pi_pos).2
    refine ⟨-(toIocDiv Real.two_pi_pos (-Real.pi) (a - b) +
      toIocDiv Real.two_pi_pos (-Real.pi) (b - c)), ?_⟩
    rw [neg_smul, add_smul, ← turns (a - b), ← turns (b - c)]
    abel
  unfold angleDistance
  rw [hWrap]
  exact (abs_wrapSigned_le _).trans (abs_add_le _ _)

theorem relativePosition_error_le (target observer targetApprox observerApprox : State)
    {targetError observerError : ℝ}
    (ht : ‖targetApprox.position - target.position‖ ≤ targetError)
    (ho : ‖observerApprox.position - observer.position‖ ≤ observerError) :
    ‖relativePosition targetApprox observerApprox - relativePosition target observer‖ ≤
      targetError + observerError := by
  rw [relativePosition, relativePosition, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add ht ho)

theorem transform_error_le (reference approx : Vec3 ≃ₗᵢ[ℝ] Vec3)
    (input inputApprox : Vec3) {transformError : ℝ}
    (h : ‖approx input - reference input‖ ≤ transformError) :
    ‖approx inputApprox - reference input‖ ≤ ‖inputApprox - input‖ + transformError := by
  calc
    ‖approx inputApprox - reference input‖ ≤
        ‖approx inputApprox - approx input‖ + ‖approx input - reference input‖ := by
      simpa only [dist_eq_norm] using dist_triangle (approx inputApprox) (approx input)
        (reference input)
    _ ≤ ‖inputApprox - input‖ + transformError := by
      rw [← approx.map_sub, approx.norm_map]
      exact add_le_add le_rfl h

end Silmaril.Proofs.Science.Astronomy.Foundation

module

public import Silmaril.Numeric.LeapAdjustment.Defs
import Silmaril.Numeric.UnixClock.Thms

public section

namespace Silmaril.Proofs.Numeric.LeapAdjustment

open Silmaril.Numeric.UnixClock Silmaril.Numeric.LeapAdjustment
open scoped ContDiff ENNReal

theorem smoothRamp_contDiff {edge left right : ℝ} (hlt : left < right)
    (hl : left ≤ edge) (hr : edge ≤ right) :
    ContDiff ℝ ∞ (smoothRamp hlt hl hr).value :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem smoothSmear_contDiff (s : Schedule) (before after : Int → ℝ)
    (hb : ∀ d, 0 ≤ before d) (ha : ∀ d, 0 ≤ after d)
    (hw : ∀ d, 0 < before d + after d) :
    ContDiff ℝ ∞ (s.smear (smoothRamps s before after hb ha hw)) := by
  apply (contDiff_id.sub contDiff_const).sub
  apply ContDiff.sum
  intro d _
  exact contDiff_const.mul (smoothRamp_contDiff _ _ _)

theorem smoothSmear_worstError_le_one (h : History) (before after : Int → ℝ)
    (hb : ∀ d, 0 ≤ before d) (ha : ∀ d, 0 ≤ after d)
    (hw : ∀ d, 0 < before d + after d)
    (hsep : ∀ d ∈ h.schedule.transitions, ∀ e ∈ h.schedule.transitions, d ≠ e →
      Disjoint (h.schedule.linearRamps before after hb ha hw d).window
        (h.schedule.linearRamps before after hb ha hw e).window) :
    (h.smear (smoothRamps h.schedule before after hb ha hw)).worstError h.sharp ≤ 1 :=
  h.schedule.smear_worstError_le_one _ hsep

end Silmaril.Proofs.Numeric.LeapAdjustment

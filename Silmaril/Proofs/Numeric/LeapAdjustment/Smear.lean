module

public import Silmaril.Numeric.LeapAdjustment.Defs

public section

namespace Silmaril.Proofs.Numeric.LeapAdjustment

open Silmaril.Numeric.UnixClock Silmaril.Numeric.LeapAdjustment
open scoped ContDiff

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

end Silmaril.Proofs.Numeric.LeapAdjustment

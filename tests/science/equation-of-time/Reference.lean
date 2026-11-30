module

import Silmaril.Science.Astronomy.EquationOfTime.Thms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real Silmaril.Science.Astronomy.EquationOfTime

noncomputable section

private def januaryNoon : CalendarArgument := ⟨1, 12, false⟩
private def commonQuarter : CalendarArgument := ⟨92, 18, false⟩
private def leapQuarter : CalendarArgument := ⟨93, 0, true⟩

example : januaryNoon.Valid ∧ commonQuarter.Valid ∧ leapQuarter.Valid := by
  norm_num [januaryNoon, commonQuarter, leapQuarter, CalendarArgument.Valid,
    CalendarArgument.daysInYear]

example : noaaPublishedMinutes januaryNoon.fractionalYear = -2.90416896 := by
  have h : januaryNoon.fractionalYear = 0 := by
    norm_num [januaryNoon, CalendarArgument.fractionalYear]
  rw [h]
  norm_num [noaaPublishedMinutes, noaaRadians, harmonicRadians, noaaCoefficients]

example : commonQuarter.fractionalYear = π / 2 := by
  norm_num [commonQuarter, CalendarArgument.fractionalYear, CalendarArgument.daysInYear]
  ring

example : leapQuarter.fractionalYear = π / 2 := by
  norm_num [leapQuarter, CalendarArgument.fractionalYear, CalendarArgument.daysInYear]
  ring

example : noaaPublishedMinutes (π / 2) = -3.98475266 := by
  unfold noaaPublishedMinutes noaaRadians harmonicRadians
  rw [show 2 * (π / 2) = π by ring, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi]
  norm_num [noaaCoefficients]

example : wrapRadians (-π) = π := calc
  _ = wrapRadians π := wrapRadians_eq_iff.mpr ⟨-1, by push_cast; ring⟩
  _ = π := Real.Angle.toReal_pi

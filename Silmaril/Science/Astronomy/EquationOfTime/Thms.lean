module

public import Silmaril.Science.Astronomy.EquationOfTime.Defs

import Silmaril.Proofs.Science.Astronomy.EquationOfTime.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Science.Astronomy.EquationOfTime

open Real

theorem radiansToMinutes_fullTurn : radiansToMinutes (2 * π) = 1440 := by
  unfold radiansToMinutes minutesPerRadian
  field_simp [pi_ne_zero]
  ring

theorem minutesToRadians_radiansToMinutes (angle : ℝ) :
    minutesToRadians (radiansToMinutes angle) = angle := by
  unfold minutesToRadians radiansToMinutes minutesPerRadian
  field_simp [pi_ne_zero]

theorem radiansToMinutes_minutesToRadians (minutes : ℝ) :
    radiansToMinutes (minutesToRadians minutes) = minutes := by
  unfold minutesToRadians radiansToMinutes minutesPerRadian
  field_simp [pi_ne_zero]

theorem wrapRadians_mem (angle : ℝ) : wrapRadians angle ∈ Set.Ioc (-π) π :=
  Real.Angle.toReal_mem_Ioc (angle : Real.Angle)

theorem coe_wrapRadians (angle : ℝ) : (wrapRadians angle : Real.Angle) = (angle : Real.Angle) :=
  Real.Angle.coe_toReal _

theorem wrapRadians_eq_iff {a b : ℝ} :
    wrapRadians a = wrapRadians b ↔ ∃ k : ℤ, a - b = 2 * π * (k : ℝ) := by
  rw [wrapRadians, wrapRadians, Real.Angle.toReal_inj, Real.Angle.angle_eq_iff_two_pi_dvd_sub]

theorem apparentMinusMeanMinutes_mem {Instant : Type*} (sun : SolarPhases Instant)
    (t : Instant) : sun.apparentMinusMeanMinutes t ∈ Set.Ioc (-720 : ℝ) 720 :=
  Proofs.Science.Astronomy.EquationOfTime.apparentMinusMeanMinutes_mem sun t

/-- A lift whose error is within the branch guard is already the canonical representative. -/
theorem wrapRadians_eq_self_of_branch {estimate lift radius : ℝ}
    (hbranch : ScalarBranch estimate radius) (hlift : |lift - estimate| ≤ radius) :
    wrapRadians lift = lift :=
  Proofs.Science.Astronomy.EquationOfTime.wrapRadians_eq_self_of_branch hbranch hlift

/-- Propagate day and hour errors into a fractional-year error for the same year length. -/
theorem fractionalYear_error (a b : CalendarArgument) (hyear : a.leapYear = b.leapYear) :
    |a.fractionalYear - b.fractionalYear| ≤ (2 * π / (a.daysInYear : ℝ)) *
      (|(a.dayOfYear : ℝ) - (b.dayOfYear : ℝ)| + |a.hour - b.hour| / 24) :=
  Proofs.Science.Astronomy.EquationOfTime.fractionalYear_error a b hyear

theorem harmonicRadians_abs_le (c : Coefficients) (γ : ℝ) :
    |harmonicRadians c γ| ≤ c.magnitude :=
  Proofs.Science.Astronomy.EquationOfTime.harmonicRadians_abs_le c γ

theorem harmonicRadians_coefficient_error (c d : Coefficients) (γ : ℝ) :
    |harmonicRadians c γ - harmonicRadians d γ| ≤ c.distance d :=
  Proofs.Science.Astronomy.EquationOfTime.harmonicRadians_coefficient_error c d γ

theorem harmonicRadians_argument_error (c : Coefficients) (γ γ' : ℝ) :
    |harmonicRadians c γ - harmonicRadians c γ'| ≤ c.argumentSensitivity * |γ - γ'| :=
  Proofs.Science.Astronomy.EquationOfTime.harmonicRadians_argument_error c γ γ'

theorem noaaRadians_abs_le (γ : ℝ) : |noaaRadians γ| ≤ 0.089484 :=
  Proofs.Science.Astronomy.EquationOfTime.noaaRadians_abs_le γ

theorem noaa_argumentSensitivity : noaaCoefficients.argumentSensitivity = 0.144873 :=
  Proofs.Science.Astronomy.EquationOfTime.noaa_argumentSensitivity

/-- Sufficient branch guard independent of the series argument. -/
theorem noaaScalarBranch_of_budget (γ radius : ℝ) (h : 0.089484 + radius < π) :
    ScalarBranch (noaaRadians γ) radius :=
  (add_le_add (noaaRadians_abs_le γ) le_rfl).trans_lt h

/-- Bound a real lift using errors in the reference argument and coefficients,
and a bound on the residual of the reference model. -/
theorem noaaRadians_error {γ γRef lift residual δγ δc δr : ℝ} {reference : Coefficients}
    (hγ : |γRef - γ| ≤ δγ) (hc : reference.distance noaaCoefficients ≤ δc)
    (hr : |residual| ≤ δr) (hmodel : lift = harmonicRadians reference γRef + residual) :
    |lift - noaaRadians γ| ≤ noaaErrorBudget δγ δc δr :=
  Proofs.Science.Astronomy.EquationOfTime.noaaRadians_error hγ hc hr hmodel

/-- The scalar error in minutes follows if the lift represents the true phase
and its propagated error interval fits inside the scalar branch. -/
theorem apparentMinusMeanMinutes_error {Instant : Type*} (sun : SolarPhases Instant) (t : Instant)
    {γ γRef lift residual δγ δc δr : ℝ} {reference : Coefficients}
    (hphase : sun.apparentMinusMeanPhase t = (lift : Real.Angle))
    (hγ : |γRef - γ| ≤ δγ) (hc : reference.distance noaaCoefficients ≤ δc)
    (hr : |residual| ≤ δr) (hmodel : lift = harmonicRadians reference γRef + residual)
    (hbranch : ScalarBranch (noaaRadians γ) (noaaErrorBudget δγ δc δr)) :
    |sun.apparentMinusMeanMinutes t - noaaMinutes γ| ≤ minutesPerRadian * noaaErrorBudget δγ δc δr :=
  Proofs.Science.Astronomy.EquationOfTime.apparentMinusMeanMinutes_error sun t
    hphase hγ hc hr hmodel hbranch

theorem noaaPublishedMinutes_rounding (γ : ℝ) :
    |noaaMinutes γ - noaaPublishedMinutes γ| ≤ |minutesPerRadian - 229.18| * 0.089484 :=
  Proofs.Science.Astronomy.EquationOfTime.noaaPublishedMinutes_rounding γ

/-- The error against the published formula includes its rounded minutes multiplier. -/
theorem apparentMinusMeanMinutes_published_error {Instant : Type*}
    (sun : SolarPhases Instant) (t : Instant)
    {γ γRef lift residual δγ δc δr : ℝ} {reference : Coefficients}
    (hphase : sun.apparentMinusMeanPhase t = (lift : Real.Angle))
    (hγ : |γRef - γ| ≤ δγ) (hc : reference.distance noaaCoefficients ≤ δc)
    (hr : |residual| ≤ δr) (hmodel : lift = harmonicRadians reference γRef + residual)
    (hbranch : ScalarBranch (noaaRadians γ) (noaaErrorBudget δγ δc δr)) :
    |sun.apparentMinusMeanMinutes t - noaaPublishedMinutes γ| ≤
      minutesPerRadian * noaaErrorBudget δγ δc δr + |minutesPerRadian - 229.18| * 0.089484 :=
  Proofs.Science.Astronomy.EquationOfTime.apparentMinusMeanMinutes_published_error sun t
    hphase hγ hc hr hmodel hbranch

end Silmaril.Science.Astronomy.EquationOfTime

module

public import Silmaril.Science.Astronomy.Noon.Civil.Defs
public import Silmaril.Science.Astronomy.EquationOfTime.Defs
import Silmaril.Science.Astronomy.EquationOfTime.Thms
import Mathlib.Tactic.NormNum

/-! # A bounded NOAA equation-of-time profile -/

@[expose] public section

namespace Silmaril.Science.Astronomy.Noon.Civil

open Silmaril.Numeric.TimeScale (TAI)

noncomputable section

/-- The NOAA series as printed, converted from minutes to seconds. The caller
    provides the calendar reading of the same physical instant in a declared
    clock convention. Invalid calendar fields fall outside the profile. -/
def EOTProfile.noaa (support : Set TAI) (argumentAt : TAI → EquationOfTime.CalendarArgument) : EOTProfile where
  support := {t ∈ support | (argumentAt t).Valid}
  seconds t := 60 * EquationOfTime.noaaPublishedMinutes (argumentAt t).fractionalYear
  bound := 60 * 229.18 * 0.089484
  abs_le := by
    intro t _
    rw [EquationOfTime.noaaPublishedMinutes, ← mul_assoc, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60 * 229.18)]
    exact mul_le_mul_of_nonneg_left (EquationOfTime.noaaRadians_abs_le _) (by norm_num)

/-- Caller evidence for comparing the NOAA series with the apparent-minus-mean
    phase at one physical instant. The argument uses the caller's calendar convention. -/
structure NOAAFit (sun : EquationOfTime.SolarPhases TAI) (epoch : TAI)
    (argument : EquationOfTime.CalendarArgument) where
  argumentValid : argument.Valid
  reference : EquationOfTime.Coefficients
  gammaRef : ℝ
  lift : ℝ
  residual : ℝ
  argumentError : ℝ
  coefficientError : ℝ
  residualBound : ℝ
  phase_eq : sun.apparentMinusMeanPhase epoch = (lift : Real.Angle)
  argument_error : |gammaRef - argument.fractionalYear| ≤ argumentError
  coefficient_error : reference.distance EquationOfTime.noaaCoefficients ≤ coefficientError
  residual_le : |residual| ≤ residualBound
  lift_eq : lift = EquationOfTime.harmonicRadians reference gammaRef + residual
  branch : EquationOfTime.ScalarBranch (EquationOfTime.noaaRadians argument.fractionalYear)
    (EquationOfTime.noaaErrorBudget argumentError coefficientError residualBound)

def NOAAFit.exactErrorSeconds {sun : EquationOfTime.SolarPhases TAI} {epoch : TAI}
    {argument : EquationOfTime.CalendarArgument} (fit : NOAAFit sun epoch argument) : ℝ :=
  60 * (EquationOfTime.minutesPerRadian *
    EquationOfTime.noaaErrorBudget fit.argumentError fit.coefficientError fit.residualBound)

def NOAAFit.publishedErrorSeconds {sun : EquationOfTime.SolarPhases TAI} {epoch : TAI}
    {argument : EquationOfTime.CalendarArgument} (fit : NOAAFit sun epoch argument) : ℝ :=
  60 * (EquationOfTime.minutesPerRadian *
    EquationOfTime.noaaErrorBudget fit.argumentError fit.coefficientError fit.residualBound +
    |EquationOfTime.minutesPerRadian - 229.18| * 0.089484)

end

end Silmaril.Science.Astronomy.Noon.Civil

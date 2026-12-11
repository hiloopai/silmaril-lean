module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Equation of time

The phase is apparent minus mean solar hour angle, positive westward, for the
same instant and meridian. A positive equation of time means that apparent
solar time is ahead of mean solar time. The phase lives modulo one turn.

The low-order series is from NOAA's *General Solar Position Calculations*,
page 1. See `docs/projects/numerics/equation-of-time.md` for the artifact pin and input
conventions.
-/

@[expose] public section

noncomputable section

namespace Silmaril.Science.Astronomy.EquationOfTime

/-- Apparent and mean solar hour angles in the same frame, at a caller-supplied instant. -/
structure SolarPhases (Instant : Type*) where
  apparent : Instant → Real.Angle
  mean : Instant → Real.Angle

/-- The equation of time as a phase modulo `2π`. -/
def SolarPhases.apparentMinusMeanPhase {Instant : Type*} (sun : SolarPhases Instant)
    (t : Instant) : Real.Angle :=
  sun.apparent t - sun.mean t

/-- Representative of a real angle in `(-π, π]`. -/
def wrapRadians (angle : ℝ) : ℝ := (angle : Real.Angle).toReal

/-- A full turn of mean solar phase corresponds to 1440 minutes. -/
def minutesPerRadian : ℝ := 720 / Real.pi

def radiansToMinutes (angle : ℝ) : ℝ := minutesPerRadian * angle

def minutesToRadians (minutes : ℝ) : ℝ := (Real.pi / 720) * minutes

/-- Apparent minus mean solar time, in `(-720, 720]` minutes. -/
def SolarPhases.apparentMinusMeanMinutes {Instant : Type*} (sun : SolarPhases Instant)
    (t : Instant) : ℝ :=
  radiansToMinutes (sun.apparentMinusMeanPhase t).toReal

/-- The closed error interval of a real lift stays strictly inside the scalar branch. -/
def ScalarBranch (estimate radius : ℝ) : Prop :=
  |estimate| + radius < Real.pi

/-- Input to NOAA's fractional-year formula. The caller supplies an ordinal
day and leap-year flag from the same calendar year, and the associated clock
hour (with optional fractional hours) under their chosen time convention. -/
structure CalendarArgument where
  dayOfYear : ℕ
  hour : ℝ
  leapYear : Bool

def CalendarArgument.daysInYear (date : CalendarArgument) : ℕ :=
  if date.leapYear then 366 else 365

/-- Numeric domain of the calendar fields. Day 1 starts at hour 0. -/
def CalendarArgument.Valid (date : CalendarArgument) : Prop :=
  1 ≤ date.dayOfYear ∧ date.dayOfYear ≤ date.daysInYear ∧ 0 ≤ date.hour ∧ date.hour < 24

/-- NOAA fractional year `γ` in radians, with `γ = 0` at noon on day 1. -/
def CalendarArgument.fractionalYear (date : CalendarArgument) : ℝ :=
  (2 * Real.pi / (date.daysInYear : ℝ)) * ((date.dayOfYear : ℝ) - 1 + (date.hour - 12) / 24)

/-- Signed coefficients of the constant, first harmonic and second harmonic terms. -/
structure Coefficients where
  constant : ℝ
  cos1 : ℝ
  sin1 : ℝ
  cos2 : ℝ
  sin2 : ℝ

def harmonicRadians (c : Coefficients) (γ : ℝ) : ℝ :=
  c.constant + c.cos1 * Real.cos γ + c.sin1 * Real.sin γ +
    c.cos2 * Real.cos (2 * γ) + c.sin2 * Real.sin (2 * γ)

def Coefficients.magnitude (c : Coefficients) : ℝ :=
  |c.constant| + |c.cos1| + |c.sin1| + |c.cos2| + |c.sin2|

/-- A Lipschitz constant in `γ`; the second harmonic contributes twice its magnitude. -/
def Coefficients.argumentSensitivity (c : Coefficients) : ℝ :=
  |c.cos1| + |c.sin1| + 2 * (|c.cos2| + |c.sin2|)

/-- Sum of the absolute differences of the five coefficients. -/
def Coefficients.distance (c d : Coefficients) : ℝ :=
  |c.constant - d.constant| + |c.cos1 - d.cos1| + |c.sin1 - d.sin1| +
    |c.cos2 - d.cos2| + |c.sin2 - d.sin2|

/-- The five decimal coefficients printed by NOAA, represented exactly. -/
def noaaCoefficients : Coefficients :=
  ⟨0.000075, 0.001868, -0.032077, -0.014615, -0.040849⟩

def noaaRadians (γ : ℝ) : ℝ := harmonicRadians noaaCoefficients γ

/-- The NOAA angular series with the exact mean-solar conversion. -/
def noaaMinutes (γ : ℝ) : ℝ := radiansToMinutes (noaaRadians γ)

/-- The NOAA formula as printed, using its decimal multiplier. -/
def noaaPublishedMinutes (γ : ℝ) : ℝ := 229.18 * noaaRadians γ

/-- Propagate an argument error in radians, a sum of coefficient errors and a
residual bound in radians to an overall angular error budget. -/
def noaaErrorBudget (argumentError coefficientError residualBound : ℝ) : ℝ :=
  noaaCoefficients.argumentSensitivity * argumentError + coefficientError + residualBound

end Silmaril.Science.Astronomy.EquationOfTime

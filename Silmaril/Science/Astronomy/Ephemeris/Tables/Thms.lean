module

public import Silmaril.Science.Astronomy.Ephemeris.Tables.Defs
import Silmaril.Proofs.Science.Astronomy.Ephemeris.Tables.Basic

public section

namespace Silmaril.Science.Astronomy.Ephemeris.Tables

open Silmaril.Numeric

/-- A projected day encodes the literal fields and agrees with the printed weekday. -/
theorem JanuaryLabel.gregorianDay_eq_some_iff {lastPrintedDay : Nat}
    (label : JanuaryLabel lastPrintedDay) (year : Int) (day : DayIndex) :
    label.gregorianDay? year = some day ↔
      (⟨year, 1, label.day⟩ : Gregorian.CivilDate).toEpochDay? = some day ∧
        DayIndex.weekday day = label.weekday :=
  Proofs.Science.Astronomy.Ephemeris.Tables.gregorianDay_eq_some_iff label year day

/-- Transferring endpoint bounds through the 1767 proportional rule. The
reference is the interpolant of the supplied endpoints on the same apparent
hour fraction. Any error of that reference against an unrounded function
between the knots is a separate hypothesis. -/
theorem Maskelyne1767.EquationInterval.interpolate_error_le
    (interval : Maskelyne1767.EquationInterval) (fraction : Set.Icc (0 : ℝ) 1)
    {earlier later earlierError laterError : ℝ}
    (hEarlier : |(interval.earlier.equationAddSeconds : ℝ) - earlier| ≤ earlierError)
    (hLater : |(interval.later.equationAddSeconds : ℝ) - later| ≤ laterError) :
    |interval.interpolate fraction - ((1 - fraction.val) * earlier + fraction.val * later)| ≤
      (1 - fraction.val) * earlierError + fraction.val * laterError :=
  Proofs.Science.Astronomy.Ephemeris.Tables.interpolate_error_le interval fraction hEarlier hLater

end Silmaril.Science.Astronomy.Ephemeris.Tables

module

public import Silmaril.Numeric.Calendar.FixedHebrew.Defs
import Silmaril.Numeric.Gregorian.ISODate.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Calendar.FixedHebrew.Conversion

/-! # Validation, unique labels and relabeling for fixed Hebrew civil dates -/

public section

namespace Silmaril.Numeric.Calendar.FixedHebrew

/-- Common years have 353–355 days, and leap years have 383–385 days. -/
theorem daysInYear_bounds (year : Int) :
    if isLeapYear year then 383 ≤ daysInYear year ∧ daysInYear year ≤ 385
    else 353 ≤ daysInYear year ∧ daysInYear year ≤ 355 :=
  Proofs.Numeric.Calendar.FixedHebrew.daysInYear_bounds year

namespace CivilDate

/-- Encoding rejects exactly the invalid date candidates. -/
theorem toEpochDay?_eq_none_iff (epoch : DayIndex) (date : CivilDate) :
    date.toEpochDay? epoch = none ↔ ¬ date.Valid := by
  by_cases h : date.Valid <;> simp [toEpochDay?, h]

/-- Every represented day lies in its AM year's half-open Tishri interval. -/
theorem represents_year_bounds {epoch day : DayIndex} {date : CivilDate}
    (h : date.Represents epoch day) :
    yearStart epoch date.year ≤ day ∧ day < yearStart epoch (date.year + 1) :=
  Proofs.Numeric.Calendar.FixedHebrew.represents_year_bounds h

/-- The reverse relation has a witness exactly on or after the chosen epoch. -/
theorem exists_represents_iff {epoch day : DayIndex} :
    (∃ date : CivilDate, date.Represents epoch day) ↔ epoch ≤ day :=
  Proofs.Numeric.Calendar.FixedHebrew.exists_represents_iff

/-- Two valid AM labels for the same day at the same epoch coincide. -/
theorem represents_unique {epoch day : DayIndex} {first second : CivilDate}
    (hfirst : first.Represents epoch day) (hsecond : second.Represents epoch day) :
    first = second :=
  Proofs.Numeric.Calendar.FixedHebrew.represents_unique hfirst hsecond

/-- A Gregorian label represents the same day exactly when encoding it recovers that day. -/
theorem toGregorian?_eq_some_iff {epoch day : DayIndex} {date : CivilDate}
    {civil : Gregorian.CivilDate} (h : date.Represents epoch day) :
    date.toGregorian? epoch = some civil ↔ civil.toEpochDay? = some day := by
  change date.toEpochDay? epoch = some day at h
  simp only [toGregorian?, h, Option.map_some, Option.some.injEq]
  exact ⟨fun e => e ▸ Gregorian.CivilDate.toEpochDay?_ofEpochDay day,
    Gregorian.CivilDate.ofEpochDay_toEpochDay?⟩

/-- Relabeling as an ordinal date preserves the represented day. -/
theorem toOrdinal?_toEpochDay? (epoch : DayIndex) (date : CivilDate) :
    (date.toOrdinal? epoch).bind Gregorian.OrdinalDate.toEpochDay? = date.toEpochDay? epoch := by
  cases h : date.toEpochDay? epoch <;> simp [toOrdinal?, h]

/-- Relabeling as an ISO week date preserves the represented day. -/
theorem toWeek?_toEpochDay? (epoch : DayIndex) (date : CivilDate) :
    (date.toWeek? epoch).bind Gregorian.WeekDate.toEpochDay? = date.toEpochDay? epoch := by
  cases h : date.toEpochDay? epoch <;> simp [toWeek?, h]

end CivilDate

end Silmaril.Numeric.Calendar.FixedHebrew

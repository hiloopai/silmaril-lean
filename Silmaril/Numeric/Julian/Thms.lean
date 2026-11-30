module

public import Silmaril.Numeric.Julian.Defs
public import Silmaril.Numeric.DayIndex.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Julian.Conversion

/-! # Julian validation, conversion and calendar boundary laws -/

public section

namespace Silmaril.Numeric.Julian

theorem isLeapYear_iff (year : Int) : isLeapYear year = true ↔ (4 : Int) ∣ year := by
  rw [isLeapYear, beq_iff_eq, Int.dvd_iff_emod_eq_zero]

theorem daysInMonth_february (year : Int) :
    daysInMonth year 2 = if isLeapYear year then 29 else 28 :=
  Proofs.Numeric.Julian.daysInMonth_february year

theorem yearStart_succ (year : Int) : yearStart (year + 1) = yearStart year + daysInYear year :=
  Proofs.Numeric.Julian.yearStart_succ year

/-- A four-year shift moves January 1 by 1461 days. -/
theorem yearStart_shift (year cycles : Int) :
    yearStart (year + 4 * cycles) = yearStart year + 1461 * cycles :=
  Proofs.Numeric.Julian.yearStart_shift year cycles

namespace CivilDate

theorem toEpochDay?_eq_none_iff (date : CivilDate) : date.toEpochDay? = none ↔ ¬ date.Valid :=
  Proofs.Numeric.Julian.CivilDate.toEpochDay?_eq_none_iff date

theorem ofEpochDay_valid (day : DayIndex) : (ofEpochDay day).Valid :=
  Proofs.Numeric.Julian.CivilDate.ofEpochDay_valid day

/-- The decoded year is bracketed by its two January starts. -/
theorem ofEpochDay_year_eq_iff {day : DayIndex} {year : Int} :
    (ofEpochDay day).year = year ↔ yearStart year ≤ day ∧ day < yearStart (year + 1) :=
  Proofs.Numeric.Julian.ofEpochDay_year_eq_iff

@[simp] theorem toEpochDay?_ofEpochDay (day : DayIndex) : (ofEpochDay day).toEpochDay? = some day :=
  Proofs.Numeric.Julian.CivilDate.toEpochDay?_ofEpochDay day

theorem ofEpochDay_toEpochDay? {date : CivilDate} {day : DayIndex}
    (encoded : date.toEpochDay? = some day) : ofEpochDay day = date :=
  Proofs.Numeric.Julian.CivilDate.ofEpochDay_toEpochDay? encoded

theorem january1_toEpochDay? (year : Int) : (⟨year, 1, 1⟩ : CivilDate).toEpochDay? = some (yearStart year) :=
  Proofs.Numeric.Julian.CivilDate.january1_toEpochDay? year

theorem epoch_toEpochDay? : (⟨1, 1, 1⟩ : CivilDate).toEpochDay? = some (DayIndex.ofFixedDay (-1)) := by
  rw [january1_toEpochDay?]
  rfl

/-- The first day of the next month is one month length later, including December. -/
theorem nextMonth_toEpochDay? {year : Int} {month : Nat} {start : DayIndex}
    (encoded : (⟨year, month, 1⟩ : CivilDate).toEpochDay? = some start) :
    (if month = 12 then (⟨year + 1, 1, 1⟩ : CivilDate) else ⟨year, month + 1, 1⟩).toEpochDay? =
      some (start + daysInMonth year month) :=
  Proofs.Numeric.Julian.CivilDate.nextMonth_toEpochDay? encoded

/-- A shift of four years adds 1461 days and preserves the checked domain. -/
theorem toEpochDay?_shift (date : CivilDate) (cycles : Int) :
    ({ date with year := date.year + 4 * cycles } : CivilDate).toEpochDay? =
      date.toEpochDay?.map (· + 1461 * cycles) :=
  Proofs.Numeric.Julian.CivilDate.toEpochDay?_shift date cycles

/-- The Julian month/day layout and weekdays both repeat after 28 years. -/
theorem weekday_shift (date : CivilDate) (cycles : Int) :
    (({ date with year := date.year + 28 * cycles } : CivilDate).toEpochDay?).map DayIndex.weekday =
      date.toEpochDay?.map DayIndex.weekday :=
  Proofs.Numeric.Julian.CivilDate.weekday_shift date cycles

@[simp] theorem toGregorian?_bind_toEpochDay? (date : CivilDate) :
    date.toGregorian?.bind Gregorian.CivilDate.toEpochDay? = date.toEpochDay? := by
  cases encoded : date.toEpochDay? <;>
    simp [toGregorian?, encoded, Gregorian.CivilDate.toEpochDay?_ofEpochDay]

@[simp] theorem ofGregorian?_bind_toEpochDay? (date : Gregorian.CivilDate) :
    (ofGregorian? date).bind toEpochDay? = date.toEpochDay? := by
  cases encoded : date.toEpochDay? <;> simp [ofGregorian?, encoded]

/-- Gregorian and Julian relabelings are inverse on the valid fields. -/
theorem toGregorian?_eq_some_iff {julian : CivilDate} {gregorian : Gregorian.CivilDate} :
    julian.toGregorian? = some gregorian ↔ ofGregorian? gregorian = some julian :=
  Proofs.Numeric.Julian.CivilDate.toGregorian?_eq_some_iff

end CivilDate

end Silmaril.Numeric.Julian

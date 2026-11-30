module

public import Silmaril.Numeric.Calendar.TabularIslamic.Defs
public import Silmaril.Numeric.Gregorian.ISODate.Defs
import Silmaril.Proofs.Numeric.Calendar.TabularIslamic.Conversion

/-! # Validation and conversion laws for tabular Islamic scheme II -/

public section

namespace Silmaril.Numeric.Calendar.TabularIslamic

/-- Successive AH year starts are separated by the intervening year length. -/
theorem yearStart_succ (epoch : DayIndex) (year : Int) :
    yearStart epoch (year + 1) = yearStart epoch year + daysInYear year :=
  Proofs.Numeric.Calendar.TabularIslamic.yearStart_succ epoch year

/-- Shifting by a multiple of 30 years shifts the start by 10,631 days per cycle. -/
theorem yearStart_shift (epoch : DayIndex) (year cycles : Int) :
    yearStart epoch (year + 30 * cycles) = yearStart epoch year + 10631 * cycles :=
  Proofs.Numeric.Calendar.TabularIslamic.yearStart_shift epoch year cycles

theorem isLeapYear_shift (year cycles : Int) : isLeapYear (year + 30 * cycles) = isLeapYear year :=
  Proofs.Numeric.Calendar.TabularIslamic.isLeapYear_shift year cycles

namespace CivilDate

theorem toEpochDay?_eq_none_iff (epoch : DayIndex) (date : CivilDate) :
    toEpochDay? epoch date = none ↔ ¬ date.Valid := by
  by_cases valid : date.Valid <;> simp [toEpochDay?, valid]

/-- The AH inverse is defined on the entire half-line starting at the epoch. -/
theorem ofEpochDay?_eq_none_iff (epoch day : DayIndex) : ofEpochDay? epoch day = none ↔ day < epoch := by
  by_cases before : day < epoch <;> simp [ofEpochDay?, before]

theorem toEpochDay?_ofEpochDay? {epoch day : DayIndex} (after : epoch ≤ day) :
    (ofEpochDay? epoch day).bind (toEpochDay? epoch) = some day :=
  Proofs.Numeric.Calendar.TabularIslamic.CivilDate.toEpochDay?_ofEpochDay? after

/-- Encoding and decoding give the same correspondence between valid AH labels and days. -/
theorem ofEpochDay?_eq_some_iff {epoch day : DayIndex} {date : CivilDate} :
    ofEpochDay? epoch day = some date ↔ toEpochDay? epoch date = some day :=
  Proofs.Numeric.Calendar.TabularIslamic.CivilDate.ofEpochDay?_eq_some_iff

theorem eq_of_toEpochDay?_eq_some {epoch day : DayIndex} {left right : CivilDate}
    (hl : toEpochDay? epoch left = some day) (hr : toEpochDay? epoch right = some day) : left = right :=
  Option.some.inj ((ofEpochDay?_eq_some_iff.mpr hl).symm.trans (ofEpochDay?_eq_some_iff.mpr hr))

/-- Gregorian relabeling and its reverse agree on every successful conversion. -/
theorem toGregorian?_eq_some_iff {epoch : DayIndex} {date : CivilDate} {western : Gregorian.CivilDate} :
    toGregorian? epoch date = some western ↔ ofGregorian? epoch western = some date :=
  Proofs.Numeric.Calendar.TabularIslamic.CivilDate.toGregorian?_eq_some_iff

/-- Julian relabeling and its reverse agree on every successful conversion. -/
theorem toJulian?_eq_some_iff {epoch : DayIndex} {date : CivilDate} {western : Julian.CivilDate} :
    toJulian? epoch date = some western ↔ ofJulian? epoch western = some date :=
  Proofs.Numeric.Calendar.TabularIslamic.CivilDate.toJulian?_eq_some_iff

/-- ISO ordinal relabeling through the shared day index. -/
theorem toOrdinal_eq_some_iff {epoch : DayIndex} {date : CivilDate} {ordinal : Gregorian.OrdinalDate} :
    (toEpochDay? epoch date).map Gregorian.OrdinalDate.ofEpochDay = some ordinal ↔
      ordinal.toEpochDay?.bind (ofEpochDay? epoch) = some date :=
  Proofs.Numeric.Calendar.TabularIslamic.CivilDate.toOrdinal_eq_some_iff

/-- ISO week relabeling through the shared day index. -/
theorem toWeek_eq_some_iff {epoch : DayIndex} {date : CivilDate} {week : Gregorian.WeekDate} :
    (toEpochDay? epoch date).map Gregorian.WeekDate.ofEpochDay = some week ↔
      week.toEpochDay?.bind (ofEpochDay? epoch) = some date :=
  Proofs.Numeric.Calendar.TabularIslamic.CivilDate.toWeek_eq_some_iff

end CivilDate

end Silmaril.Numeric.Calendar.TabularIslamic

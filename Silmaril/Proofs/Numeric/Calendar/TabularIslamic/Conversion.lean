module

public import Silmaril.Numeric.Calendar.TabularIslamic.Defs
public import Silmaril.Numeric.Gregorian.ISODate.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.Gregorian.ISODate.Thms
import Silmaril.Numeric.Julian.Thms

public section

namespace Silmaril.Proofs.Numeric.Calendar.TabularIslamic

open Silmaril.Numeric.Calendar.TabularIslamic
open Silmaril.Numeric.Calendar.TabularIslamic.Internal
open Silmaril.Numeric

theorem yearStart_succ (epoch : DayIndex) (year : Int) :
    yearStart epoch (year + 1) = yearStart epoch year + daysInYear year := by
  have splitDays (n : Int) : (10631 * n + 14) / 30 = 354 * n + (11 * n + 14) / 30 := by
    omega
  simp only [yearStart, Int.add_sub_cancel, splitDays, daysInYear, isLeapYear, decide_eq_true_eq]
  unfold DayIndex at *
  split <;> omega

theorem yearStart_shift (epoch : DayIndex) (year cycles : Int) :
    yearStart epoch (year + 30 * cycles) = yearStart epoch year + 10631 * cycles := by
  simp only [yearStart]
  unfold DayIndex at *
  omega

theorem isLeapYear_shift (year cycles : Int) : isLeapYear (year + 30 * cycles) = isLeapYear year := by
  have rem : (11 * (year + 30 * cycles) + 14) % 30 = (11 * year + 14) % 30 := by omega
  simp only [isLeapYear, rem]

private theorem yearStart_le_iff {epoch day : DayIndex} {year : Int} :
    yearStart epoch year ≤ day ↔ year ≤ yearOfOffset (day - epoch) := by
  simp only [yearStart, yearOfOffset]
  unfold DayIndex at *
  rw [show year ≤ (30 * (day - epoch) + 15) / 10631 + 1 ↔
    year - 1 ≤ (30 * (day - epoch) + 15) / 10631 by omega, Int.le_ediv_iff_mul_le (by decide)]
  omega

private theorem monthEnd (year : Int) {month : Nat} (lower : 1 ≤ month) (upper : month ≤ 12) :
    monthStart month + daysInMonth year month =
      if month = 12 then (daysInYear year : Int) else monthStart ((month : Int) + 1) := by
  by_cases last : month = 12
  · subst month
    cases leap : isLeapYear year <;> simp [daysInMonth, daysInYear, monthStart, leap]
  · simp only [daysInMonth, lower, upper, and_self, ite_true, last, false_and, or_false, ite_false]
    unfold monthStart
    split <;> omega

private theorem monthOfOffset_bounds {offset : Int} (nonneg : 0 ≤ offset) :
    1 ≤ monthOfOffset offset ∧ monthOfOffset offset ≤ 12 := by
  unfold monthOfOffset
  by_cases cap : 12 ≤ 2 * offset / 59 + 1
  · simp [min_eq_left cap]
  · rw [min_eq_right (by omega)]
    omega

private theorem monthOfOffset_eq_iff {year offset : Int} {month : Nat} (nonneg : 0 ≤ offset)
    (withinYear : offset < daysInYear year) (lower : 1 ≤ month) (upper : month ≤ 12) :
    monthOfOffset offset = month ↔
      monthStart month ≤ offset ∧ offset < monthStart month + daysInMonth year month := by
  rw [monthEnd year lower upper]
  unfold monthOfOffset monthStart
  by_cases cap : 12 ≤ 2 * offset / 59 + 1
  · rw [min_eq_left cap]
    by_cases last : month = 12 <;> simp only [last, ite_true, ite_false] <;> omega
  · rw [min_eq_right (by omega)]
    by_cases last : month = 12 <;> simp only [last, ite_true, ite_false] <;> omega

private theorem monthEnd_le (year : Int) {month : Nat} (lower : 1 ≤ month) (upper : month ≤ 12) :
    monthStart month + daysInMonth year month ≤ daysInYear year := by
  rw [monthEnd year lower upper]
  split
  · exact Int.le_refl _
  · unfold monthStart daysInYear
    split <;> omega

namespace CivilDate

open Silmaril.Numeric.Calendar.TabularIslamic.CivilDate

theorem toEpochDay?_ofEpochDay? {epoch day : DayIndex} (after : epoch ≤ day) :
    (ofEpochDay? epoch day).bind (toEpochDay? epoch) = some day := by
  unfold DayIndex at *
  let year := yearOfOffset (day - epoch)
  let offset := day - yearStart epoch year
  let month := monthOfOffset offset
  have yearValid : 1 ≤ year := by
    apply (yearStart_le_iff (year := 1)).mp
    simpa [yearStart] using after
  have low := (yearStart_le_iff (epoch := epoch) (day := day) (year := year)).mpr (Int.le_refl _)
  have high : day < yearStart epoch (year + 1) := by
    rw [← Int.not_le, yearStart_le_iff]
    omega
  rw [yearStart_succ] at high
  have nonneg : 0 ≤ offset := by omega
  have withinYear : offset < daysInYear year := by omega
  obtain ⟨lower, upper⟩ := monthOfOffset_bounds nonneg
  have window : monthStart month ≤ offset ∧ offset < monthStart month + daysInMonth year month :=
    (monthOfOffset_eq_iff nonneg withinYear lower upper).mp rfl
  obtain ⟨first, last⟩ := window
  have dayCast : ((offset - monthStart month + 1).toNat : Int) = offset - monthStart month + 1 :=
    Int.toNat_of_nonneg (by omega)
  have dayLower : 1 ≤ (offset - monthStart month + 1).toNat := by omega
  have dayUpper : (offset - monthStart month + 1).toNat ≤ daysInMonth year month := by omega
  have valid : (⟨year, month, (offset - monthStart month + 1).toNat⟩ : CivilDate).Valid :=
    ⟨yearValid, lower, upper, dayLower, dayUpper⟩
  rw [ofEpochDay?, ite_eq_right (Int.not_lt_of_ge after)]
  change toEpochDay? epoch ⟨year, month, (offset - monthStart month + 1).toNat⟩ = some day
  rw [toEpochDay?, ite_eq_left valid, Option.some.injEq]
  change (yearStart epoch year + monthStart month + (↑(offset - monthStart month + 1).toNat : Int) - 1 : Int) = day
  rw [dayCast]
  dsimp only [offset]
  omega

private theorem ofEpochDay?_toEpochDay? {epoch day : DayIndex} {date : CivilDate}
    (encoded : toEpochDay? epoch date = some day) : ofEpochDay? epoch day = some date := by
  unfold DayIndex at *
  rw [toEpochDay?] at encoded
  split at encoded
  next valid =>
    obtain ⟨yearValid, lower, upper, dayLower, dayUpper⟩ := valid
    rw [Option.some.injEq] at encoded
    change (yearStart epoch date.year + monthStart date.month + (date.day : Int) - 1 : Int) = day at encoded
    have monthNonneg : 0 ≤ monthStart date.month := by unfold monthStart; omega
    have nonneg : 0 ≤ day - yearStart epoch date.year := by omega
    have withinYear : day - yearStart epoch date.year < daysInYear date.year := by
      have endLe := monthEnd_le date.year lower upper
      omega
    have after : epoch ≤ day := by
      have start : epoch ≤ yearStart epoch date.year := by unfold yearStart; omega
      omega
    have yearEq : yearOfOffset (day - epoch) = date.year := by
      have lo := (yearStart_le_iff (year := date.year)).mp (show yearStart epoch date.year ≤ day by omega)
      have hi : day < yearStart epoch (date.year + 1) := by rw [yearStart_succ]; omega
      rw [← Int.not_le, yearStart_le_iff] at hi
      omega
    have monthEq : monthOfOffset (day - yearStart epoch date.year) = date.month :=
      (monthOfOffset_eq_iff nonneg withinYear lower upper).mpr ⟨by omega, by omega⟩
    simp only [ofEpochDay?, ite_eq_right (Int.not_lt_of_ge after), yearEq, monthEq, Option.some.injEq]
    refine CivilDate.ext rfl rfl ?_
    change (day - yearStart epoch date.year - monthStart date.month + 1).toNat = date.day
    omega
  next => contradiction

theorem ofEpochDay?_eq_some_iff {epoch day : DayIndex} {date : CivilDate} :
    ofEpochDay? epoch day = some date ↔ toEpochDay? epoch date = some day := by
  refine ⟨fun decoded => ?_, ofEpochDay?_toEpochDay?⟩
  by_cases after : epoch ≤ day
  · simpa [decoded] using toEpochDay?_ofEpochDay? after
  · simp [ofEpochDay?, Int.not_le.mp after] at decoded

private theorem relabel_eq_some_iff {Label : Type} (encode : Label → Option DayIndex)
    (decode : DayIndex → Label) (encode_decode : ∀ day, encode (decode day) = some day)
    (decode_encode : ∀ {label day}, encode label = some day → decode day = label)
    {epoch : DayIndex} {date : CivilDate} {label : Label} :
    (toEpochDay? epoch date).map decode = some label ↔
      (encode label).bind (ofEpochDay? epoch) = some date := by
  rw [Option.map_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨day, encoded, rfl⟩
    exact ⟨day, encode_decode day, ofEpochDay?_eq_some_iff.mpr encoded⟩
  · rintro ⟨day, encoded, decoded⟩
    exact ⟨day, ofEpochDay?_eq_some_iff.mp decoded, decode_encode encoded⟩

theorem toGregorian?_eq_some_iff {epoch : DayIndex} {date : CivilDate}
    {western : Gregorian.CivilDate} :
    toGregorian? epoch date = some western ↔ ofGregorian? epoch western = some date :=
  relabel_eq_some_iff _ _ Gregorian.CivilDate.toEpochDay?_ofEpochDay
    Gregorian.CivilDate.ofEpochDay_toEpochDay?

theorem toJulian?_eq_some_iff {epoch : DayIndex} {date : CivilDate} {western : Julian.CivilDate} :
    toJulian? epoch date = some western ↔ ofJulian? epoch western = some date :=
  relabel_eq_some_iff _ _ Julian.CivilDate.toEpochDay?_ofEpochDay
    Julian.CivilDate.ofEpochDay_toEpochDay?

theorem toOrdinal_eq_some_iff {epoch : DayIndex} {date : CivilDate} {ordinal : Gregorian.OrdinalDate} :
    (toEpochDay? epoch date).map Gregorian.OrdinalDate.ofEpochDay = some ordinal ↔
      ordinal.toEpochDay?.bind (ofEpochDay? epoch) = some date :=
  relabel_eq_some_iff _ _ Gregorian.OrdinalDate.toEpochDay_ofEpochDay
    Gregorian.OrdinalDate.ofEpochDay_toEpochDay

theorem toWeek_eq_some_iff {epoch : DayIndex} {date : CivilDate} {week : Gregorian.WeekDate} :
    (toEpochDay? epoch date).map Gregorian.WeekDate.ofEpochDay = some week ↔
      week.toEpochDay?.bind (ofEpochDay? epoch) = some date :=
  relabel_eq_some_iff _ _ Gregorian.WeekDate.toEpochDay_ofEpochDay
    Gregorian.WeekDate.ofEpochDay_toEpochDay

end CivilDate

end Silmaril.Proofs.Numeric.Calendar.TabularIslamic

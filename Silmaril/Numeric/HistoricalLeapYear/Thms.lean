module

public import Silmaril.Numeric.HistoricalLeapYear.Defs
import Silmaril.Proofs.Numeric.HistoricalLeapYear.Excel
import Silmaril.Proofs.Numeric.HistoricalLeapYear.Azure2012

public section

namespace Silmaril.Numeric.HistoricalLeapYear

open Gregorian (CivilDate)

namespace Excel.Date1900

theorem toEpochDay?_eq_none_iff (serial : Int) :
    toEpochDay? serial = none ↔ serial < 1 ∨ lastSerial < serial ∨ serial = 60 := by
  unfold toEpochDay?
  split <;> simp only [reduceCtorEq, false_iff, eq_self, true_iff] <;> omega

/-- Compared with the uninterrupted one-based Gregorian count, real dates
    through February 28 have the same serial, and March 1 onward has one extra. -/
theorem ofEpochDay?_eq_some_iff {day serial : Int} :
    ofEpochDay? day = some serial ↔
      firstDay ≤ day ∧ day ≤ lastDay ∧
        serial = day - firstDay + (if day < marchStart then 1 else 2) :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1900.ofEpochDay?_eq_some_iff

/-- The real-day decoder is the inverse relation of the checked encoder. -/
theorem ofEpochDay?_iff_toEpochDay? {day serial : Int} :
    ofEpochDay? day = some serial ↔ toEpochDay? serial = some day :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1900.ofEpochDay?_iff_toEpochDay?

/-- Encoding and decoding are inverse on the admitted Gregorian civil dates. -/
theorem ofCivil?_iff_toCivil? {date : CivilDate} {serial : Int} :
    ofCivil? date = some serial ↔ toCivil? serial = some date :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1900.ofCivil?_iff_toCivil?

/-- For ordered real dates, subtracting serials overcounts elapsed days by
    one exactly when the interval crosses the phantom point. -/
theorem serial_sub_day_sub {first last s t : Int}
    (start : ofEpochDay? first = some s) (finish : ofEpochDay? last = some t)
    (ordered : first ≤ last) :
    (t - s) - (last - first) = if first < marchStart ∧ marchStart ≤ last then 1 else 0 :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1900.serial_sub_day_sub start finish ordered

theorem toLabel?_eq_none_iff (serial : Int) :
    toLabel? serial = none ↔ serial < 1 ∨ lastSerial < serial :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1900.toLabel?_eq_none_iff serial

theorem toLabel?_eq_fictitiousLeapDay_iff (serial : Int) :
    toLabel? serial = some .fictitiousLeapDay ↔ serial = 60 := by
  by_cases phantom : serial = 60
  · simp [toLabel?, phantom]
  · cases h : toCivil? serial <;> simp [toLabel?, phantom, h]

theorem toLabel?_eq_date_iff {serial : Int} {date : CivilDate} :
    toLabel? serial = some (.date date) ↔ toCivil? serial = some date := by
  rcases eq_or_ne serial 60 with rfl | phantom
  · simp [toLabel?, show toCivil? 60 = none from rfl]
  · cases h : toCivil? serial <;> simp [toLabel?, phantom, h]

end Excel.Date1900

namespace Excel.Date1904

theorem toEpochDay?_eq_none_iff (serial : Int) :
    toEpochDay? serial = none ↔ serial < 0 ∨ lastSerial < serial := by
  unfold toEpochDay?
  split <;> simp only [reduceCtorEq, false_iff, eq_self, true_iff] <;> omega

/-- This system counts real days from January 1, 1904, with a zero-based serial. -/
theorem ofEpochDay?_eq_some_iff {day serial : Int} :
    ofEpochDay? day = some serial ↔
      firstDay ≤ day ∧ day ≤ lastDay ∧ serial = day - firstDay :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1904.ofEpochDay?_eq_some_iff

theorem ofEpochDay?_iff_toEpochDay? {day serial : Int} :
    ofEpochDay? day = some serial ↔ toEpochDay? serial = some day :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1904.ofEpochDay?_iff_toEpochDay?

theorem ofCivil?_iff_toCivil? {date : CivilDate} {serial : Int} :
    ofCivil? date = some serial ↔ toCivil? serial = some date :=
  Proofs.Numeric.HistoricalLeapYear.Excel.Date1904.ofCivil?_iff_toCivil?

end Excel.Date1904

namespace Excel

/-- Subtract 1462 exactly on the shared real-date domain. -/
theorem to1904?_eq_some_iff {s t : Int} :
    to1904? s = some t ↔ 1462 ≤ s ∧ s ≤ Date1900.lastSerial ∧ t = s - 1462 :=
  Proofs.Numeric.HistoricalLeapYear.Excel.to1904?_eq_some_iff

/-- Add 1462 exactly on the 1904 system's real-date domain. -/
theorem to1900?_eq_some_iff {s t : Int} :
    to1900? s = some t ↔ 0 ≤ s ∧ s ≤ Date1904.lastSerial ∧ t = s + 1462 :=
  Proofs.Numeric.HistoricalLeapYear.Excel.to1900?_eq_some_iff

theorem to1904?_iff_to1900? {s t : Int} :
    to1904? s = some t ↔ to1900? t = some s := by
  rw [to1904?_eq_some_iff, to1900?_eq_some_iff]
  unfold Date1900.lastSerial Date1904.lastSerial
  omega

end Excel

namespace Azure2012

/-- On valid input dates, incrementing the year produces an invalid candidate
    exactly on February 29. This holds for all proleptic Gregorian years. -/
theorem expiryCandidate_invalid_iff {date : CivilDate} (valid : date.Valid) :
    ¬ (expiryCandidate date).Valid ↔ date.month = 2 ∧ date.day = 29 :=
  Proofs.Numeric.HistoricalLeapYear.Azure2012.expiryCandidate_invalid_iff valid

/-- Inputs outside the profile and valid leap-day inputs have no real expiry. -/
theorem expiryEpochDay?_eq_none_iff (date : CivilDate) :
    expiryEpochDay? date = none ↔
      ¬ (1 ≤ date.year ∧ date.year ≤ 9998 ∧ date.Valid) ∨
        (date.month = 2 ∧ date.day = 29) :=
  Proofs.Numeric.HistoricalLeapYear.Azure2012.expiryEpochDay?_eq_none_iff date

end Azure2012

end Silmaril.Numeric.HistoricalLeapYear

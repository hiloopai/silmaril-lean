module

public import Silmaril.Numeric.HistoricalLeapYear.Defs
import Silmaril.Numeric.Gregorian.Thms

public section

namespace Silmaril.Proofs.Numeric.HistoricalLeapYear.Excel

open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.HistoricalLeapYear
open Silmaril.Numeric.HistoricalLeapYear.Excel

private theorem civil_inverse {encode decode : Int → Option Int}
    (inverse : ∀ {day serial}, encode day = some serial ↔ decode serial = some day)
    {date : CivilDate} {serial : Int} :
    date.toEpochDay?.bind encode = some serial ↔
      (decode serial).map CivilDate.ofEpochDay = some date := by
  cases h : decode serial with
  | none => simp [Option.bind_eq_some_iff, inverse, h]
  | some day =>
    simp only [Option.bind_eq_some_iff, inverse, h, Option.some.injEq, Option.map_some]
    constructor
    · rintro ⟨_, encoded, rfl⟩
      exact CivilDate.ofEpochDay_toEpochDay? encoded
    · rintro rfl
      exact ⟨day, CivilDate.toEpochDay?_ofEpochDay day, rfl⟩

namespace Date1900

open Silmaril.Numeric.HistoricalLeapYear.Excel.Date1900

theorem ofEpochDay?_eq_some_iff {day serial : Int} :
    ofEpochDay? day = some serial ↔
      firstDay ≤ day ∧ day ≤ lastDay ∧
        serial = day - firstDay + (if day < marchStart then 1 else 2) := by
  unfold ofEpochDay?
  split
  · simp_all [eq_comm]
  · exact ⟨nofun, fun h => False.elim (‹¬ (firstDay ≤ day ∧ day ≤ lastDay)› ⟨h.1, h.2.1⟩)⟩

theorem ofEpochDay?_iff_toEpochDay? {day serial : Int} :
    ofEpochDay? day = some serial ↔ toEpochDay? serial = some day := by
  rw [ofEpochDay?_eq_some_iff]
  unfold toEpochDay? firstDay marchStart lastDay lastSerial
  by_cases inRange : 1 ≤ serial ∧ serial ≤ 2958465 ∧ serial ≠ 60
  · simp only [ite_eq_left inRange, Option.some.injEq]
    split <;> split <;> omega
  · simp only [ite_eq_right inRange, reduceCtorEq, iff_false]
    split <;> omega

theorem ofCivil?_iff_toCivil? {date : CivilDate} {serial : Int} :
    ofCivil? date = some serial ↔ toCivil? serial = some date :=
  civil_inverse ofEpochDay?_iff_toEpochDay?

theorem serial_sub_day_sub {first last s t : Int}
    (start : ofEpochDay? first = some s) (finish : ofEpochDay? last = some t)
    (ordered : first ≤ last) :
    (t - s) - (last - first) = if first < marchStart ∧ marchStart ≤ last then 1 else 0 := by
  obtain ⟨_, _, rfl⟩ := ofEpochDay?_eq_some_iff.mp start
  obtain ⟨_, _, rfl⟩ := ofEpochDay?_eq_some_iff.mp finish
  split <;> split <;> split <;> omega

theorem toLabel?_eq_none_iff (serial : Int) :
    toLabel? serial = none ↔ serial < 1 ∨ lastSerial < serial := by
  unfold toLabel? toCivil? toEpochDay? lastSerial
  split
  · simp_all
  · simp_all
    omega

end Date1900

namespace Date1904

open Silmaril.Numeric.HistoricalLeapYear.Excel.Date1904

theorem ofEpochDay?_eq_some_iff {day serial : Int} :
    ofEpochDay? day = some serial ↔
      firstDay ≤ day ∧ day ≤ lastDay ∧ serial = day - firstDay := by
  unfold ofEpochDay?
  split
  · simp_all [eq_comm]
  · exact ⟨nofun, fun h => False.elim (‹¬ (firstDay ≤ day ∧ day ≤ lastDay)› ⟨h.1, h.2.1⟩)⟩

theorem ofEpochDay?_iff_toEpochDay? {day serial : Int} :
    ofEpochDay? day = some serial ↔ toEpochDay? serial = some day := by
  rw [ofEpochDay?_eq_some_iff]
  unfold toEpochDay? firstDay lastDay lastSerial
  split <;> simp only [Option.some.injEq, reduceCtorEq, iff_false] <;> omega

theorem ofCivil?_iff_toCivil? {date : CivilDate} {serial : Int} :
    ofCivil? date = some serial ↔ toCivil? serial = some date :=
  civil_inverse ofEpochDay?_iff_toEpochDay?

end Date1904

theorem to1904?_eq_some_iff {s t : Int} :
    to1904? s = some t ↔ 1462 ≤ s ∧ s ≤ Date1900.lastSerial ∧ t = s - 1462 := by
  unfold to1904? Excel.Date1900.toEpochDay?
  split
  · rw [Option.bind_some, Date1904.ofEpochDay?_eq_some_iff]
    unfold Excel.Date1900.firstDay Excel.Date1900.lastSerial Excel.Date1904.firstDay lastDay at *
    split <;> omega
  · simp only [Option.bind_none, reduceCtorEq, false_iff]
    unfold Excel.Date1900.lastSerial at *
    omega

theorem to1900?_eq_some_iff {s t : Int} :
    to1900? s = some t ↔ 0 ≤ s ∧ s ≤ Date1904.lastSerial ∧ t = s + 1462 := by
  unfold to1900? Excel.Date1904.toEpochDay?
  split
  · rw [Option.bind_some, Date1900.ofEpochDay?_eq_some_iff]
    unfold Excel.Date1904.firstDay Excel.Date1904.lastSerial Excel.Date1900.firstDay
      Excel.Date1900.marchStart lastDay at *
    split <;> omega
  · simp_all

end Silmaril.Proofs.Numeric.HistoricalLeapYear.Excel

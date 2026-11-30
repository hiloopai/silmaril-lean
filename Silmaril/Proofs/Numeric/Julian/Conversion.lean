module

public import Silmaril.Numeric.Julian.Defs
import Silmaril.Numeric.DayIndex.Thms
import Silmaril.Numeric.Gregorian.Month.Thms
import Silmaril.Numeric.Gregorian.Thms
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

public section

namespace Silmaril.Proofs.Numeric.Julian

open Silmaril.Numeric Julian Julian.Internal

theorem yearStart_succ (year : Int) :
    yearStart (year + 1) = yearStart year + daysInYear year := by
  simp only [yearStart, DayIndex.ofFixedDay, daysInYear, isLeapYear, beq_iff_eq]
  unfold DayIndex at *
  split <;> omega

theorem yearStart_shift (year cycles : Int) :
    yearStart (year + 4 * cycles) = yearStart year + 1461 * cycles := by
  simp only [yearStart, DayIndex.ofFixedDay]
  unfold DayIndex at *
  omega

theorem daysInMonth_february (year : Int) :
    daysInMonth year 2 = if isLeapYear year then 29 else 28 := by
  unfold daysInMonth shapeYear
  split <;> decide

private theorem shape_daysInYear (year : Int) :
    Gregorian.daysInYear (shapeYear year) = daysInYear year := by
  unfold shapeYear daysInYear
  split <;> decide

private theorem shape_january1 (year : Int) :
    (⟨shapeYear year, 1, 1⟩ : Gregorian.CivilDate).toEpochDay? =
        some (Gregorian.yearStart (shapeYear year)) ∧
      (⟨shapeYear year + 1, 1, 1⟩ : Gregorian.CivilDate).toEpochDay? =
        some (Gregorian.yearStart (shapeYear year + 1)) := by
  unfold shapeYear
  split <;> decide

theorem ofEpochDay_year_eq_iff {day : DayIndex} {year : Int} :
    (CivilDate.ofEpochDay day).year = year ↔ yearStart year ≤ day ∧ day < yearStart (year + 1) := by
  change (4 * (day - yearStart 1) + 1464) / 1461 = year ↔ _
  simp only [yearStart, DayIndex.ofFixedDay]
  unfold DayIndex at *
  omega

namespace CivilDate

open Julian.CivilDate

private theorem shape_valid_iff (date : CivilDate) : (shapeDate date).Valid ↔ date.Valid := Iff.rfl

theorem toEpochDay?_eq_none_iff (date : CivilDate) : date.toEpochDay? = none ↔ ¬ date.Valid := by
  simpa [toEpochDay?, shape_valid_iff] using Gregorian.CivilDate.toEpochDay?_eq_none_iff (shapeDate date)

private theorem encode_eq_some_iff {date : CivilDate} {day : DayIndex} :
    date.toEpochDay? = some day ↔
      (shapeDate date).toEpochDay? =
        some (day - yearStart date.year + Gregorian.yearStart (shapeYear date.year)) := by
  change ((shapeDate date).toEpochDay?.map
    fun d => d - Gregorian.yearStart (shapeYear date.year) + yearStart date.year) = some day ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨source, encoded, shifted⟩
    rwa [show day - yearStart date.year + Gregorian.yearStart (shapeYear date.year) =
      source by unfold DayIndex at *; omega]
  · intro encoded
    exact ⟨_, encoded, by omega⟩

private theorem decode_shape (day : DayIndex) :
    shapeDate (ofEpochDay day) = Gregorian.CivilDate.ofEpochDay
      (day - yearStart (ofEpochDay day).year + Gregorian.yearStart (shapeYear (ofEpochDay day).year)) := by
  let year := (ofEpochDay day).year
  let source := day - yearStart year + Gregorian.yearStart (shapeYear year)
  have bounds : yearStart year ≤ day ∧ day < yearStart (year + 1) :=
    ofEpochDay_year_eq_iff.mp rfl
  rw [yearStart_succ] at bounds
  have sameYear : (Gregorian.CivilDate.ofEpochDay source).year = shapeYear year := by
    apply Gregorian.CivilDate.ofEpochDay_year_eq_iff.mpr
    rw [Gregorian.yearStart_succ, shape_daysInYear]
    dsimp only [source]
    unfold DayIndex at *
    omega
  exact Gregorian.CivilDate.ext sameYear.symm rfl rfl

theorem ofEpochDay_valid (day : DayIndex) : (ofEpochDay day).Valid := by
  rw [← shape_valid_iff, decode_shape]
  exact Gregorian.CivilDate.ofEpochDay_valid _

theorem toEpochDay?_ofEpochDay (day : DayIndex) : (ofEpochDay day).toEpochDay? = some day := by
  rw [encode_eq_some_iff, decode_shape]
  exact Gregorian.CivilDate.toEpochDay?_ofEpochDay _

theorem ofEpochDay_toEpochDay? {date : CivilDate} {day : DayIndex}
    (encoded : date.toEpochDay? = some day) : ofEpochDay day = date := by
  have decoded := Gregorian.CivilDate.ofEpochDay_toEpochDay? (encode_eq_some_iff.mp encoded)
  have bounds := Gregorian.CivilDate.ofEpochDay_year_eq_iff.mp (congrArg Gregorian.CivilDate.year decoded)
  change Gregorian.yearStart (shapeYear date.year) ≤
    day - yearStart date.year + Gregorian.yearStart (shapeYear date.year) ∧
    _ < Gregorian.yearStart (shapeYear date.year + 1) at bounds
  rw [Gregorian.yearStart_succ, shape_daysInYear] at bounds
  have year : (ofEpochDay day).year = date.year := by
    apply ofEpochDay_year_eq_iff.mpr
    rw [yearStart_succ]
    unfold DayIndex at *
    omega
  have shape : shapeDate (ofEpochDay day) = shapeDate date :=
    (decode_shape day).trans (by rw [year, decoded])
  exact CivilDate.ext year (congrArg Gregorian.CivilDate.month shape) (congrArg Gregorian.CivilDate.day shape)

theorem january1_toEpochDay? (year : Int) : (⟨year, 1, 1⟩ : CivilDate).toEpochDay? = some (yearStart year) := by
  rw [encode_eq_some_iff]
  simpa [shapeDate] using (shape_january1 year).1

theorem nextMonth_toEpochDay? {year : Int} {month : Nat} {start : DayIndex}
    (encoded : (⟨year, month, 1⟩ : CivilDate).toEpochDay? = some start) :
    (if month = 12 then (⟨year + 1, 1, 1⟩ : CivilDate) else ⟨year, month + 1, 1⟩).toEpochDay? =
      some (start + daysInMonth year month) := by
  let shape : Gregorian.CivilMonth := ⟨shapeYear year, month⟩
  let shapeStart := start - yearStart year + Gregorian.yearStart (shapeYear year)
  have shapeEncoded : shape.firstDay.toEpochDay? = some shapeStart := encode_eq_some_iff.mp encoded
  have checked : shape.interval? = some ⟨shapeStart, shapeStart + daysInMonth year month⟩ :=
    Gregorian.CivilMonth.interval?_eq_some_iff.mpr ⟨shapeEncoded, rfl⟩
  obtain ⟨next, nextChecked, contiguous⟩ := Gregorian.CivilMonth.interval_next checked
  have nextEncoded := (Gregorian.CivilMonth.interval?_eq_some_iff.mp nextChecked).1
  change shapeStart + daysInMonth year month = next.start at contiguous
  rw [← contiguous] at nextEncoded
  by_cases december : month = 12
  · rw [ite_eq_left december, january1_toEpochDay?, yearStart_succ]
    have shapeNext : shape.next.firstDay = ⟨shapeYear year + 1, 1, 1⟩ := by
      simp [shape, Gregorian.CivilMonth.next, Gregorian.CivilMonth.firstDay, december]
    rw [shapeNext, (shape_january1 year).2, Gregorian.yearStart_succ, shape_daysInYear] at nextEncoded
    congr 1
    have := Option.some.inj nextEncoded
    dsimp only [shapeStart] at this
    unfold DayIndex at *
    omega
  · rw [ite_eq_right december, encode_eq_some_iff]
    have shapeNext : shape.next.firstDay = ⟨shapeYear year, month + 1, 1⟩ := by
      simp [shape, Gregorian.CivilMonth.next, Gregorian.CivilMonth.firstDay, december]
    rw [shapeNext] at nextEncoded
    simpa only [shapeDate, show start + (daysInMonth year month : Int) - yearStart year +
      Gregorian.yearStart (shapeYear year) = shapeStart + daysInMonth year month by
      dsimp only [shapeStart]; unfold DayIndex at *; omega] using nextEncoded

theorem toEpochDay?_shift (date : CivilDate) (cycles : Int) :
    ({ date with year := date.year + 4 * cycles } : CivilDate).toEpochDay? =
      date.toEpochDay?.map (· + 1461 * cycles) := by
  have sameShape : shapeYear (date.year + 4 * cycles) = shapeYear date.year := by
    have remainder : (date.year + 4 * cycles) % 4 = date.year % 4 := by omega
    simp [shapeYear, isLeapYear, remainder]
  simp only [toEpochDay?, shapeDate, sameShape, yearStart_shift, Option.map_map,
    Function.comp_def, Int.add_assoc]

theorem weekday_shift (date : CivilDate) (cycles : Int) :
    (({ date with year := date.year + 28 * cycles } : CivilDate).toEpochDay?).map DayIndex.weekday =
      date.toEpochDay?.map DayIndex.weekday := by
  rw [show date.year + 28 * cycles = date.year + 4 * (7 * cycles) by omega, toEpochDay?_shift]
  have shift : 1461 * (7 * cycles) = 7 * (1461 * cycles) := by omega
  simp [Option.map_map, Function.comp_def, shift, DayIndex.weekday_shift]

theorem toGregorian?_eq_some_iff {julian : CivilDate} {gregorian : Gregorian.CivilDate} :
    julian.toGregorian? = some gregorian ↔ ofGregorian? gregorian = some julian := by
  constructor
  · intro converted
    obtain ⟨day, encoded, rfl⟩ := Option.map_eq_some_iff.mp converted
    simp [ofGregorian?, Gregorian.CivilDate.toEpochDay?_ofEpochDay, ofEpochDay_toEpochDay? encoded]
  · intro converted
    obtain ⟨day, encoded, rfl⟩ := Option.map_eq_some_iff.mp converted
    simp [toGregorian?, toEpochDay?_ofEpochDay, Gregorian.CivilDate.ofEpochDay_toEpochDay? encoded]

end CivilDate

end Silmaril.Proofs.Numeric.Julian

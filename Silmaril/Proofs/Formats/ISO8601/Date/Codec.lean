module

public import Silmaril.Formats.ISO8601.Date.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.Gregorian.ISODate.Thms
import Silmaril.Proofs.Formats.ISO8601.Date.Digits

public section

namespace Silmaril.Proofs.Formats.ISO8601.Date

open Silmaril.Formats.ISO8601
open Silmaril.Formats.ISO8601.Internal
open Silmaril.Numeric.Gregorian

@[simp] private theorem stripPrefix_append (literal tail : List Char) :
    stripPrefix? literal (literal ++ tail) = some tail := by
  simp [stripPrefix?]

private theorem stripPrefix_spec {literal chars tail : List Char}
    (h : stripPrefix? literal chars = some tail) : literal ++ tail = chars := by
  unfold stripPrefix? at h
  split at h
  next hp =>
    cases Option.some.inj h
    exact (congrArg (· ++ chars.drop literal.length) hp.symm).trans (List.take_append_drop _ _)
  next => contradiction

theorem parseOrdinal_render {style : DateStyle} {input : String} {value : OrdinalDate}
    (h : renderOrdinalDateWithStyle? style value = some input) :
    parseOrdinalDateWithStyle? style input = some value := by
  unfold renderOrdinalDateWithStyle? at h
  split at h
  next fits =>
    cases Option.some.inj h
    have yearBound : value.year.toNat < 10 ^ 4 := by have := fits.2.1; omega
    have ordinalBound : value.ordinal < 10 ^ 3 := by
      have bound := fits.2.2.2
      unfold daysInYear at bound
      split at bound <;> omega
    have year := parseFixed_fixedDigits (by decide : 0 < 4) yearBound
    have ordinal := parseFixed_fixedDigits (by decide : 0 < 3) ordinalBound
    have yearEq := Int.toNat_of_nonneg fits.1
    cases value
    simp only at year ordinal yearEq fits
    simp [parseOrdinalDateWithStyle?, ordinalChars, year, ordinal, yearEq, fits.2.2]
  next => contradiction

theorem renderOrdinal_parse {style : DateStyle} {input : String} {value : OrdinalDate}
    (h : parseOrdinalDateWithStyle? style input = some value) :
    renderOrdinalDateWithStyle? style value = some input := by
  simp only [parseOrdinalDateWithStyle?, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨year, hy, tail, ht, ordinal, ho, result⟩ := h
  split at result
  next valid =>
    cases Option.some.inj result
    obtain ⟨bound, yearText⟩ := parseFixed_spec hy
    have ordinalText := (parseFixed_spec ho).2
    have chars : ordinalChars style ⟨year, ordinal⟩ = input.toList := by
      rw [ordinalChars, Int.toNat_natCast, yearText, ordinalText, stripPrefix_spec ht,
        List.take_append_drop]
    have yearFits : (year : Int) < 10000 := by omega
    simp [renderOrdinalDateWithStyle?, valid, yearFits, chars, String.ofList_toList]
  next => contradiction

theorem parseWeek_render {style : DateStyle} {input : String} {value : WeekDate}
    (h : renderWeekDateWithStyle? style value = some input) :
    parseWeekDateWithStyle? style input = some value := by
  unfold renderWeekDateWithStyle? at h
  split at h
  next fits =>
    cases Option.some.inj h
    have yearBound : value.year.toNat < 10 ^ 4 := by have := fits.2.1; omega
    have weekBound : value.week < 10 ^ 2 := by
      have bound := fits.2.2.2.1
      rcases weeksInYear_eq value.year with eq | eq <;> omega
    have weekdayBound : value.weekday < 10 ^ 1 := by have := fits.2.2.2.2.2; omega
    have year := parseFixed_fixedDigits (by decide : 0 < 4) yearBound
    have week := parseFixed_fixedDigits (by decide : 0 < 2) weekBound
    have weekday := parseFixed_fixedDigits (by decide : 0 < 1) weekdayBound
    have yearEq := Int.toNat_of_nonneg fits.1
    cases value
    simp only at year week weekday yearEq fits
    simp only [parseWeekDateWithStyle?, weekChars, String.toList_ofList, Bind.bind,
      List.take_left' (fixedDigits_length _ _), List.drop_left' (fixedDigits_length _ _),
      stripPrefix_append, year, week, weekday, Option.bind_some, yearEq, ite_eq_left fits.2.2]
  next => contradiction

theorem renderWeek_parse {style : DateStyle} {input : String} {value : WeekDate}
    (h : parseWeekDateWithStyle? style input = some value) :
    renderWeekDateWithStyle? style value = some input := by
  simp only [parseWeekDateWithStyle?, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨year, hy, tail, ht, week, hw, rest, hr, weekday, hd, result⟩ := h
  split at result
  next valid =>
    cases Option.some.inj result
    obtain ⟨bound, yearText⟩ := parseFixed_spec hy
    have weekText := (parseFixed_spec hw).2
    have weekdayText := (parseFixed_spec hd).2
    have chars : weekChars style ⟨year, week, weekday⟩ = input.toList := by
      rw [weekChars, Int.toNat_natCast, yearText, weekText, weekdayText, stripPrefix_spec hr,
        List.take_append_drop, stripPrefix_spec ht, List.take_append_drop]
    have yearFits : (year : Int) < 10000 := by omega
    simp [renderWeekDateWithStyle?, valid, yearFits, chars, String.ofList_toList]
  next => contradiction

theorem parseOrdinal_toEpochDay {style : DateStyle} {input : String} {day : Int} :
    (parseOrdinalDateWithStyle? style input).bind OrdinalDate.toEpochDay? = some day ↔
      renderOrdinalDateWithStyle? style (OrdinalDate.ofEpochDay day) = some input := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨value, parsed, epoch⟩
    rw [OrdinalDate.ofEpochDay_toEpochDay epoch]
    exact renderOrdinal_parse parsed
  · intro rendered
    exact ⟨_, parseOrdinal_render rendered, OrdinalDate.toEpochDay_ofEpochDay day⟩

theorem parseWeek_toEpochDay {style : DateStyle} {input : String} {day : Int} :
    (parseWeekDateWithStyle? style input).bind WeekDate.toEpochDay? = some day ↔
      renderWeekDateWithStyle? style (WeekDate.ofEpochDay day) = some input := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨value, parsed, epoch⟩
    rw [WeekDate.ofEpochDay_toEpochDay epoch]
    exact renderWeek_parse parsed
  · intro rendered
    exact ⟨_, parseWeek_render rendered, WeekDate.toEpochDay_ofEpochDay day⟩

theorem parseOrdinal_toCivil {style : DateStyle} {input : String} {date : CivilDate} :
    (parseOrdinalDateWithStyle? style input).bind OrdinalDate.toCivil? = some date ↔
      (OrdinalDate.ofCivil? date).bind (renderOrdinalDateWithStyle? style) = some input := by
  constructor
  · intro h
    obtain ⟨value, parsed, converted⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨day, epoch, rfl⟩ := Option.map_eq_some_iff.mp converted
    simpa [OrdinalDate.ofCivil?, CivilDate.toEpochDay?_ofEpochDay,
      OrdinalDate.ofEpochDay_toEpochDay epoch] using renderOrdinal_parse parsed
  · intro h
    obtain ⟨value, converted, rendered⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨day, epoch, rfl⟩ := Option.map_eq_some_iff.mp converted
    simp [parseOrdinal_render rendered, OrdinalDate.toCivil?, CivilDate.ofEpochDay_toEpochDay? epoch]

theorem parseWeek_toCivil {style : DateStyle} {input : String} {date : CivilDate} :
    (parseWeekDateWithStyle? style input).bind WeekDate.toCivil? = some date ↔
      (WeekDate.ofCivil? date).bind (renderWeekDateWithStyle? style) = some input := by
  constructor
  · intro h
    obtain ⟨value, parsed, converted⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨day, epoch, rfl⟩ := Option.map_eq_some_iff.mp converted
    simpa [WeekDate.ofCivil?, CivilDate.toEpochDay?_ofEpochDay,
      WeekDate.ofEpochDay_toEpochDay epoch] using renderWeek_parse parsed
  · intro h
    obtain ⟨value, converted, rendered⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨day, epoch, rfl⟩ := Option.map_eq_some_iff.mp converted
    simp [parseWeek_render rendered, WeekDate.toCivil?, CivilDate.ofEpochDay_toEpochDay? epoch]

end Silmaril.Proofs.Formats.ISO8601.Date

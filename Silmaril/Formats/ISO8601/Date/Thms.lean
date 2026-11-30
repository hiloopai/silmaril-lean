module

public import Silmaril.Formats.ISO8601.Date.Defs
import Silmaril.Proofs.Formats.ISO8601.Date.Codec

public section

namespace Silmaril.Formats.ISO8601

open Numeric.Gregorian (CivilDate OrdinalDate WeekDate)

/-- Parsing and rendering agree on both the ordinal value and its exact spelling. -/
theorem parseOrdinalDateWithStyle_eq_some_iff {style : DateStyle} {input : String}
    {value : OrdinalDate} :
    parseOrdinalDateWithStyle? style input = some value ↔
      renderOrdinalDateWithStyle? style value = some input :=
  ⟨Proofs.Formats.ISO8601.Date.renderOrdinal_parse, Proofs.Formats.ISO8601.Date.parseOrdinal_render⟩

/-- Parsing and rendering agree on both the week date value and its exact spelling. -/
theorem parseWeekDateWithStyle_eq_some_iff {style : DateStyle} {input : String} {value : WeekDate} :
    parseWeekDateWithStyle? style input = some value ↔
      renderWeekDateWithStyle? style value = some input :=
  ⟨Proofs.Formats.ISO8601.Date.renderWeek_parse, Proofs.Formats.ISO8601.Date.parseWeek_render⟩

/-- Only valid ordinal dates with four-digit years are representable in either style. -/
theorem renderOrdinalDateWithStyle_eq_none_iff (style : DateStyle) (value : OrdinalDate) :
    renderOrdinalDateWithStyle? style value = none ↔
      ¬ (0 ≤ value.year ∧ value.year < 10000 ∧ value.Valid) := by
  unfold renderOrdinalDateWithStyle?
  split <;> simp_all

/-- Only valid week dates with four-digit week-years are representable in either style. -/
theorem renderWeekDateWithStyle_eq_none_iff (style : DateStyle) (value : WeekDate) :
    renderWeekDateWithStyle? style value = none ↔
      ¬ (0 ≤ value.year ∧ value.year < 10000 ∧ value.Valid) := by
  unfold renderWeekDateWithStyle?
  split <;> simp_all

theorem parseOrdinalDateWithStyle_valid {style : DateStyle} {input : String} {value : OrdinalDate}
    (h : parseOrdinalDateWithStyle? style input = some value) : value.Valid := by
  have hr := parseOrdinalDateWithStyle_eq_some_iff.mp h
  unfold renderOrdinalDateWithStyle? at hr
  split at hr <;> simp_all

theorem parseWeekDateWithStyle_valid {style : DateStyle} {input : String} {value : WeekDate}
    (h : parseWeekDateWithStyle? style input = some value) : value.Valid := by
  have hr := parseWeekDateWithStyle_eq_some_iff.mp h
  unfold renderWeekDateWithStyle? at hr
  split at hr <;> simp_all

/-- An ordinal spelling denotes exactly the epoch day whose ordinal date renders to it. -/
theorem parseOrdinalDateWithStyle_toEpochDay_iff {style : DateStyle} {input : String} {day : Int} :
    (parseOrdinalDateWithStyle? style input).bind OrdinalDate.toEpochDay? = some day ↔
      renderOrdinalDateWithStyle? style (OrdinalDate.ofEpochDay day) = some input :=
  Proofs.Formats.ISO8601.Date.parseOrdinal_toEpochDay

/-- A week spelling denotes exactly the epoch day whose week date renders to it. -/
theorem parseWeekDateWithStyle_toEpochDay_iff {style : DateStyle} {input : String} {day : Int} :
    (parseWeekDateWithStyle? style input).bind WeekDate.toEpochDay? = some day ↔
      renderWeekDateWithStyle? style (WeekDate.ofEpochDay day) = some input :=
  Proofs.Formats.ISO8601.Date.parseWeek_toEpochDay

/-- Parsing to a civil date agrees with converting that civil date to ordinal text. -/
theorem parseOrdinalDateWithStyle_toCivil_iff {style : DateStyle} {input : String} {date : CivilDate} :
    (parseOrdinalDateWithStyle? style input).bind OrdinalDate.toCivil? = some date ↔
      (OrdinalDate.ofCivil? date).bind (renderOrdinalDateWithStyle? style) = some input :=
  Proofs.Formats.ISO8601.Date.parseOrdinal_toCivil

/-- Parsing to a civil date agrees with converting that civil date to week date text. -/
theorem parseWeekDateWithStyle_toCivil_iff {style : DateStyle} {input : String} {date : CivilDate} :
    (parseWeekDateWithStyle? style input).bind WeekDate.toCivil? = some date ↔
      (WeekDate.ofCivil? date).bind (renderWeekDateWithStyle? style) = some input :=
  Proofs.Formats.ISO8601.Date.parseWeek_toCivil

/-- The exact text round trip for extended ordinal dates. -/
theorem parseOrdinalDate_eq_some_iff {input : String} {value : OrdinalDate} :
    parseOrdinalDate? input = some value ↔ renderOrdinalDate? value = some input :=
  parseOrdinalDateWithStyle_eq_some_iff (style := .extended)

/-- The exact text round trip for extended week dates. -/
theorem parseWeekDate_eq_some_iff {input : String} {value : WeekDate} :
    parseWeekDate? input = some value ↔ renderWeekDate? value = some input :=
  parseWeekDateWithStyle_eq_some_iff (style := .extended)

/-- The rendering domain for extended ordinal dates. -/
theorem renderOrdinalDate_eq_none_iff (value : OrdinalDate) :
    renderOrdinalDate? value = none ↔ ¬ (0 ≤ value.year ∧ value.year < 10000 ∧ value.Valid) :=
  renderOrdinalDateWithStyle_eq_none_iff .extended value

/-- The rendering domain for extended week dates. -/
theorem renderWeekDate_eq_none_iff (value : WeekDate) :
    renderWeekDate? value = none ↔ ¬ (0 ≤ value.year ∧ value.year < 10000 ∧ value.Valid) :=
  renderWeekDateWithStyle_eq_none_iff .extended value

end Silmaril.Formats.ISO8601

module

public import Silmaril.Formats.HttpDate.Defs
import Silmaril.Proofs.Formats.HttpDate.Correctness

public section

namespace Silmaril.Formats.HttpDate

open InternetDate (ClockTime weekday?)

/-- A successful syntax parse consumes the complete field value. -/
theorem parseSyntax?_iff (input : String) (fields : Syntax) :
    parseSyntax? input = some fields ↔
      Internal.syntaxParser.run input.toList = some (fields, []) :=
  Proofs.Formats.HttpDate.parseSyntax?_iff input fields

/-- A successful parse returns an in-range Gregorian UTC label with the wire weekday. -/
theorem parse?_sound {profile : Profile} {input : String} {value : UtcDateTime}
    (h : parse? profile input = some value) :
    ∃ fields, parseSyntax? input = some fields ∧
      value.InRange ∧ weekday? value.date = some fields.weekday :=
  Proofs.Formats.HttpDate.parse?_sound h

/-- Generation is defined exactly on the in-range, valid HTTP labels. -/
theorem render?_exists_iff (value : UtcDateTime) :
    (∃ text, render? value = some text) ↔ value.InRange :=
  Proofs.Formats.HttpDate.render?_exists_iff value

/-- Century selection returns the greatest matching year at or before the cutoff,
    comparing the month, day and clock when the year is equal to the cutoff's. -/
theorem expandYear_spec (bound : UtcDateTime) (suffix month day : Nat) (time : ClockTime) :
    let year := expandYear bound suffix month day time
    year % 100 = (suffix : Int) % 100 ∧ year ≤ bound.date.year ∧
      (year = bound.date.year → ¬ laterInYear month day time bound) ∧
      ∀ other : Int, other % 100 = (suffix : Int) % 100 → other ≤ bound.date.year →
        (other = bound.date.year → ¬ laterInYear month day time bound) → other ≤ year :=
  Proofs.Formats.HttpDate.expandYear_spec bound suffix month day time

end Silmaril.Formats.HttpDate

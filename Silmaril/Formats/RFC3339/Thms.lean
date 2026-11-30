module

public import Silmaril.Formats.RFC3339.Defs
import Silmaril.Proofs.Formats.RFC3339.Parser

public section

namespace Silmaril.Formats.RFC3339

/-- A validated fraction preserves every digit, including leading and trailing zeros. -/
theorem Fraction.ofDigits?_eq_some_iff (digits : List Char) (fraction : Fraction) :
    Fraction.ofDigits? digits = some fraction ↔ fraction.digits = digits :=
  Proofs.Formats.RFC3339.fractionOfDigits_eq_some_iff digits fraction

/-- The fraction has a value in the half-open interval from zero to one. -/
theorem Fraction.coefficient_lt (fraction : Fraction) :
    fraction.coefficient < 10 ^ fraction.digits.length :=
  Proofs.Formats.RFC3339.fraction_coefficient_lt fraction

/-- The accepted input has exactly the fixed date-time, fraction and offset widths. -/
theorem parse_length {input : String} {value : DateTime} (h : parse input = .ok value) :
    input.toList.length = 19 + (value.fraction.elim 0 fun f => 1 + f.digits.length) +
      (match value.offset with | .z => 1 | _ => 6) :=
  Proofs.Formats.RFC3339.parse_length h

/-- The uppercase rule restricts the accepted spellings and preserves the parsed value. -/
theorem parseUppercase_eq_ok_iff (input : String) (value : DateTime) :
    parseUppercase input = .ok value ↔
      ('t' ∉ input.toList ∧ 'z' ∉ input.toList) ∧ parse input = .ok value := by
  by_cases h : 't' ∈ input.toList ∨ 'z' ∈ input.toList <;>
    simp [parseUppercase, parse, h, ← not_or]

/-- A :60 reading needs both a UTC month boundary and a supplied insertion. -/
theorem DateTime.validateLeap_sixty {value : DateTime} (policy : LeapPolicy) (h : value.second.val = 60) :
    value.validateLeap policy = .ok () ↔
      value.isUtcMonthEnd = true ∧ policy value.utcEpochDay = some .insertion :=
  Proofs.Formats.RFC3339.validateLeap_sixty policy h

/-- At the boundary, :59 needs policy coverage that admits it. -/
theorem DateTime.validateLeap_fiftyNine {value : DateTime} (policy : LeapPolicy)
    (h : value.second.val = 59) :
    value.validateLeap policy = .ok () ↔
      value.isUtcMonthEnd = false ∨
        policy value.utcEpochDay = some .ordinary ∨ policy value.utcEpochDay = some .insertion :=
  Proofs.Formats.RFC3339.validateLeap_fiftyNine policy h

/-- The leap decision depends on the UTC minute and the second field. -/
theorem DateTime.validateLeap_congr (policy : LeapPolicy) {left right : DateTime}
    (minute : left.utcMinute = right.utcMinute) (second : left.second.val = right.second.val) :
    left.validateLeap policy = right.validateLeap policy := by
  simp [validateLeap, isUtcMonthEnd, utcEpochDay, minute, second]

end Silmaril.Formats.RFC3339

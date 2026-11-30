module

public import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
import Silmaril.Numeric.Gregorian.ISODate.Thms
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.Leap
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.Huffner
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.MonthDay
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.FromDay
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.TimeRs

/-! # Correctness of the signed leap and ordinal profiles -/

public section

namespace Silmaril.Numeric.Gregorian.JoffeJanuary

theorem centuryLeap_eq (year : Int) : centuryLeap year = isLeapYear year :=
  Proofs.Numeric.Gregorian.JoffeJanuary.centuryLeap_eq year

theorem quarterCenturyLeap_eq (year : Int) : quarterCenturyLeap year = isLeapYear year :=
  Proofs.Numeric.Gregorian.JoffeJanuary.quarterCenturyLeap_eq year

theorem fuzzy16_eq (year : Int16) : fuzzy16 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.fuzzy16_eq year

theorem fuzzy32_eq (year : Int32) : fuzzy32 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.fuzzy32_eq year

theorem fuzzy64_eq (year : Int64) : fuzzy64 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.fuzzy64_eq year

theorem fuzzyUnsigned32_eq (year : UInt32) : fuzzyUnsigned32 year = isLeapYear year.toNat :=
  Proofs.Numeric.Gregorian.JoffeJanuary.fuzzyUnsigned32_eq year

theorem unrolled32_eq (year : Int32) : unrolled32 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.unrolled32_eq year

theorem neri16_eq (year : Int16) : neri16 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.neri16_eq year

theorem huffner32_eq (year : BitVec 32) (range : year.toNat ≤ 102499) :
    huffner32 year = isLeapYear year.toNat :=
  Proofs.Numeric.Gregorian.JoffeJanuary.huffner32_eq year range

theorem huffner64_eq (year : BitVec 64) (range : year.toNat ≤ 5965232499) :
    huffner64 year = isLeapYear year.toNat :=
  Proofs.Numeric.Gregorian.JoffeJanuary.huffner64_eq year range

theorem huffner16_eq (year : Int16) : huffner16 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.huffner16_eq year

theorem huffnerAbs32_eq (year : Int32) : huffnerAbs32 year = isLeapYear year.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.huffnerAbs32_eq year

theorem fuzzy32_huffner_agree (year : Int32) : fuzzy32 year = huffnerAbs32 year := by
  rw [fuzzy32_eq, huffnerAbs32_eq]

/-- The admission condition is exactly the existing one-based ordinal validity.
The supplied bit is the Gregorian leap predicate on the same astronomical year. -/
theorem ordinalToCivil_eq (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    date.toCivil? = some (ordinalToCivil scale date (isLeapYear date.year)) :=
  Proofs.Numeric.Gregorian.JoffeJanuary.ordinalToCivil_eq scale date valid

theorem ordinalNumerator_fits (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    let leap := isLeapYear date.year
    Internal.numerator scale (date.ordinal ≤ Internal.februaryEnd leap) date.ordinal leap <
      4294967296 :=
  Proofs.Numeric.Gregorian.JoffeJanuary.ordinalNumerator_fits scale date valid

theorem pratt_agrees (scale : MonthScale) (date : OrdinalDate) (valid : date.Valid) :
    prattOrdinalToCivil date (isLeapYear date.year) =
      ordinalToCivil scale date (isLeapYear date.year) :=
  Proofs.Numeric.Gregorian.JoffeJanuary.pratt_agrees scale date valid

/-- For every year and either scale the printed branch maps the last valid
February ordinal to February 30, which fails the Gregorian validity check. -/
theorem printed_cutoff_invalid (scale : MonthScale) (year : Int) :
    let leap := isLeapYear year
    let date : OrdinalDate := ⟨year, if leap then 60 else 59⟩
    date.Valid ∧ printedOrdinalToCivil scale date leap = ⟨year, 2, 30⟩ ∧
      ¬ (printedOrdinalToCivil scale date leap).Valid :=
  Proofs.Numeric.Gregorian.JoffeJanuary.printed_cutoff_invalid scale year

theorem ordinalFast32_eq (day : Int32) (range : Fast32InRange day.toInt) :
    ordinalFast32 day = ordinalWithLeap day.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.ordinalFast32_eq day range

theorem ordinalFast64_eq (day : Int32) : ordinalFast64 day = ordinalWithLeap day.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.ordinalFast64_eq day

theorem timeRsOrdinal_eq (day : Int32) (range : TimeRsInRange day.toInt) :
    timeRsOrdinal day = ordinalWithLeap day.toInt :=
  Proofs.Numeric.Gregorian.JoffeJanuary.timeRsOrdinal_eq day range

theorem ordinalFast_agree (day : Int32) (range : Fast32InRange day.toInt) :
    ordinalFast32 day = ordinalFast64 day := by
  rw [ordinalFast32_eq day range, ordinalFast64_eq]

theorem timeRs_fast64_agree (day : Int32) (range : TimeRsInRange day.toInt) :
    timeRsOrdinal day = ordinalFast64 day := by
  rw [timeRsOrdinal_eq day range, ordinalFast64_eq]

/-- The composed path used in the pinned ordinal-alternative benchmark. -/
theorem ordinalFast64_toCivil (scale : MonthScale) (day : Int32) :
    let (ordinal, leap) := ordinalFast64 day
    ordinal.toCivil? = some (ordinalToCivil scale ordinal leap) := by
  rw [ordinalFast64_eq]
  apply ordinalToCivil_eq
  have enc := OrdinalDate.toEpochDay_ofEpochDay day.toInt
  by_contra no
  simp [OrdinalDate.toEpochDay?, no] at enc

end Silmaril.Numeric.Gregorian.JoffeJanuary

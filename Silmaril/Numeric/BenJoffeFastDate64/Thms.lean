module

public import Silmaril.Numeric.BenJoffeFastDate64.Words
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.BenJoffeFastDate64.Correctness
import Silmaril.Proofs.Numeric.BenJoffeFastDate64.Refinement

/-! # Correctness of the wide fast-date-64 conversion

The Gregorian specification is independent of the reciprocal arithmetic.
The decoder range is inclusive and applies to both compile-time profiles.
-/

public section

namespace Silmaril.Numeric.BenJoffeFastDate64

open Gregorian (CivilDate)

/-- The inverse returns the Gregorian signed Unix epoch day of any valid date. -/
theorem encode_eq {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) :=
  Proofs.Numeric.BenJoffeFastDate64.encode_eq valid

/-- The exact century or one less at a 400-year boundary. -/
theorem century_error (rev : Int) (lo : 0 ≤ rev) (hi : rev ≤ 1381054434006885) :
    let q := 4 * rev / 146097
    century rev = q ∨ (q % 4 = 0 ∧ century rev = q - 1) :=
  Proofs.Numeric.BenJoffeFastDate64.century_error rev lo hi

/-- The high word of the year product returns the exact reverse-year bin. -/
theorem year_quotient (jul t k : Int) (hj : 0 ≤ jul ∧ jul ≤ 1381100000000000)
    (hk : 0 ≤ k ∧ k ≤ 1460) (splitYear : 4 * jul = 1461 * t + k) :
    yearMultiplier * jul / radix = t :=
  Proofs.Numeric.BenJoffeFastDate64.year_quotient jul t k hj hk splitYear

/-- Bounds for the rounded scaled year part, with error budgets 581 and 18570
in units of 1/1461 for ARM and other respectively. -/
theorem yearPart_error (profile : Profile) (jul t k : Int)
    (hj : 0 ≤ jul ∧ jul ≤ 1381100000000000)
    (hk : 0 ≤ k ∧ k ≤ 1460) (splitYear : 4 * jul = 1461 * t + k) :
    24451 * profile.scale * k < 1461 * (yearPart profile jul + 1) ∧
      1461 * yearPart profile jul ≤ 24451 * profile.scale * k + profile.yearPartBudget :=
  Proofs.Numeric.BenJoffeFastDate64.yearPart_error profile jul t k hj hk splitYear

/-- The rounded-down day multiplier preserves the day bin under the
strict remainder margins established by the month calculation. -/
theorem day_quotient (profile : Profile) (rem d : Int)
    (hr : 0 ≤ rem ∧ rem < 2048 * profile.scale)
    (lo : 2140 * profile.scale * d < 32 * rem)
    (hi : 32 * rem < 2140 * profile.scale * (d + 1)) :
    dayMultiplier profile * rem / radix = d :=
  Proofs.Numeric.BenJoffeFastDate64.day_quotient profile rem d hr lo hi

/-- The abstract decoder agrees with Gregorian conversion on the full interval. -/
theorem decode_eq (profile : Profile) {day : Int} (bounds : InRange day) :
    decode profile day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.BenJoffeFastDate64.decode_eq profile bounds

theorem decode_valid (profile : Profile) {day : Int} (bounds : InRange day) :
    (decode profile day).Valid := by
  rw [decode_eq profile bounds]
  exact CivilDate.ofEpochDay_valid day

/-- Encoding the decoded fields recovers the identical signed epoch day. -/
theorem decode_toEpochDay (profile : Profile) {day : Int} (bounds : InRange day) :
    (decode profile day).toEpochDay? = some day := by
  rw [decode_eq profile bounds]
  exact CivilDate.toEpochDay?_ofEpochDay day

/-- The source-width operations implement the abstract decoder in range,
with the input and returned year read as signed 64-bit values. -/
theorem decodeWord_refines (profile : Profile) (day : BitVec 64) (bounds : InRange day.toInt) :
    decodeWord profile day = decode profile day.toInt :=
  Proofs.Numeric.BenJoffeFastDate64.decodeWord_refines profile day bounds

theorem decodeWord_eq (profile : Profile) (day : BitVec 64) (bounds : InRange day.toInt) :
    decodeWord profile day = CivilDate.ofEpochDay day.toInt :=
  (decodeWord_refines profile day bounds).trans (decode_eq profile bounds)

theorem decodeWord_valid (profile : Profile) (day : BitVec 64) (bounds : InRange day.toInt) :
    (decodeWord profile day).Valid := by
  rw [decodeWord_eq profile day bounds]
  exact CivilDate.ofEpochDay_valid day.toInt

/-- The fixed-width decoder has zero signed epoch-day error. -/
theorem decodeWord_toEpochDay (profile : Profile) (day : BitVec 64) (bounds : InRange day.toInt) :
    (decodeWord profile day).toEpochDay? = some day.toInt := by
  rw [decodeWord_eq profile day bounds]
  exact CivilDate.toEpochDay?_ofEpochDay day.toInt

end Silmaril.Numeric.BenJoffeFastDate64

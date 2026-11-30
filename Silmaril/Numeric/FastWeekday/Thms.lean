module

public import Silmaril.Numeric.FastWeekday.Defs
public import Silmaril.Numeric.DayIndex.ISOWeek.Thms
import Silmaril.Proofs.Numeric.FastWeekday.Correct

public section

namespace Silmaril.Numeric.FastWeekday

open Silmaril.Proofs.Numeric.FastWeekday

theorem code_toISO (encoding : Encoding) (day : DayIndex) :
    encoding.toISO? (encoding.code day) = some (DayIndex.weekday day) :=
  Silmaril.Proofs.Numeric.FastWeekday.code_toISO encoding day

/-- Any correct observation also gives the weekday of the decoded ISO week date. -/
theorem toISO_eq_weekDate (encoding : Encoding) (code : Int) (day : DayIndex)
    (h : encoding.toISO? code = some (DayIndex.weekday day)) :
    (encoding.toISO? code).map Int.toNat = some (Gregorian.WeekDate.ofEpochDay day).weekday := by
  rw [h, Gregorian.WeekDate.weekday_ofEpochDay]
  rfl

/-- The integer formula is exact for every day. The C++ entry points take Int32. -/
theorem simple_correct (encoding : Encoding) (day : DayIndex) :
    encoding.toISO? (simple encoding day) = some (DayIndex.weekday day) := by
  rw [simple_code, code_toISO]

theorem hinnant32_defined (day : DayIndex) (h : int32Range.Contains day) :
    int32Range.Contains (day + if -4 ≤ day then 4 else 5) ↔ int32AddFourRange.Contains day :=
  Silmaril.Proofs.Numeric.FastWeekday.hinnant32_defined day h

theorem hinnant32_correct (day : DayIndex) (_h : int32AddFourRange.Contains day) :
    Encoding.sundayZero.toISO? (hinnant32 day) = some (DayIndex.weekday day) := by
  rw [hinnant32_code, code_toISO]

theorem neri32_correct (day : DayIndex) (h : int32Range.Contains day) :
    Encoding.sundayZero.toISO? (neri32 day) = some (DayIndex.weekday day) := by
  rw [neri32_code day h, code_toISO]

theorem neri64_correct (day : DayIndex) (h : int64Range.Contains day) :
    Encoding.sundayZero.toISO? (neri64 day) = some (DayIndex.weekday day) := by
  rw [neri64_code day h, code_toISO]

theorem neri64_int64_correct (day : Int64) :
    Encoding.sundayZero.toISO? (neri64 day.toInt) = some (DayIndex.weekday day.toInt) :=
  neri64_correct day.toInt ⟨day.le_toInt, day.toInt_le⟩

theorem neri64Harness_agrees_neri32 (day : Int32) :
    neri64Harness day = neri32 day.toInt := by
  have h : int32Range.Contains day.toInt := ⟨day.le_toInt, day.toInt_le⟩
  rw [neri64Harness, neri64_code day.toInt (int32_in_int64 day.toInt h), neri32_code day.toInt h]

theorem neri64Harness_correct (day : Int32) :
    Encoding.sundayZero.toISO? (neri64Harness day) = some (DayIndex.weekday day.toInt) := by
  rw [neri64Harness_agrees_neri32, neri32_correct day.toInt ⟨day.le_toInt, day.toInt_le⟩]

/-- Exactness of the quotient arithmetic when the initial addition is unsigned. -/
theorem neri32Compiled_eq (day : DayIndex) : neri32Compiled day = neri32 day :=
  Silmaril.Proofs.Numeric.FastWeekday.neri32Compiled_eq day

/-- The pinned C++ routine evaluates its initial addition in signed Int32. -/
theorem neri32Compiled_defined (day : DayIndex) (h : int32Range.Contains day) :
    int32Range.Contains (day + if 0 ≤ day then 4 else 0) ↔ int32AddFourRange.Contains day :=
  Silmaril.Proofs.Numeric.FastWeekday.neri32Compiled_defined day h

theorem neri32Compiled_correct (day : DayIndex) (h : int32AddFourRange.Contains day) :
    Encoding.sundayZero.toISO? (neri32Compiled day) = some (DayIndex.weekday day) := by
  rw [neri32Compiled_eq, neri32_correct day (int32_add_four_in_int32 day h)]

/-- Observing the upper three bits of a wrapping word gives the arithmetic bucket. -/
theorem topThree_eq_word (shift : Nat) (value : Int) :
    (BitVec.ofInt (3 + shift) value >>> shift).toNat = (topThree (2^shift) value).toNat :=
  Silmaril.Proofs.Numeric.FastWeekday.topThree_eq_word shift value

/-- Exactness of the selected generated symbols on their inclusive, per-encoding guards. -/
theorem generated32_correct (variant : Generated32) (encoding : Encoding) (day : DayIndex)
    (h : (variant.inputRange encoding).Contains day) :
    encoding.toISO? (variant.run encoding day) = some (DayIndex.weekday day) := by
  rw [generated32_code variant encoding day h, code_toISO]

theorem generated32_agree (a b : Generated32) (aEncoding bEncoding : Encoding) (day : DayIndex)
    (ha : (a.inputRange aEncoding).Contains day) (hb : (b.inputRange bEncoding).Contains day) :
    aEncoding.toISO? (a.run aEncoding day) = bEncoding.toISO? (b.run bEncoding day) :=
  (generated32_correct a aEncoding day ha).trans (generated32_correct b bEncoding day hb).symm

theorem generated32_agrees_simple (variant : Generated32) (encoding : Encoding) (day : DayIndex)
    (h : (variant.inputRange encoding).Contains day) :
    variant.run encoding day = simple encoding day := by
  rw [generated32_code variant encoding day h, simple_code]

theorem v2Arm_eq_generated (day : DayIndex) :
    v2Arm day = Generated32.v2.run .sundayZero day :=
  v2Arm_eq day

/-- The signed and unsigned high halves give the same low-word observation at a common bias. -/
theorem v3Unsigned_eq_signed (bias : Int) (day : DayIndex) :
    v3Unsigned bias day = v3Signed bias day :=
  Silmaril.Proofs.Numeric.FastWeekday.v3Unsigned_eq_signed bias day

/-- Output agreement with the article's x86 arithmetic, which uses its own bias. -/
theorem v3X86_eq_generated (day : DayIndex) (h : int32Range.Contains day) :
    v3X86 day = Generated32.v3.run .sundayZero day := by
  rw [v3X86_code day h, generated32_code .v3 .sundayZero day h]

theorem narrow64_correct (encoding : Encoding) (day : DayIndex)
    (h : (narrow64Range encoding).Contains day) :
    encoding.toISO? (narrow64 encoding day) = some (DayIndex.weekday day) := by
  rw [narrow64_code encoding day h, code_toISO]

theorem narrow32_agrees_narrow64 (encoding : Encoding) (day : DayIndex)
    (h32 : (Generated32.narrow.inputRange encoding).Contains day)
    (h64 : (narrow64Range encoding).Contains day) :
    Generated32.narrow.run encoding day = narrow64 encoding day := by
  rw [generated32_code .narrow encoding day h32, narrow64_code encoding day h64]

theorem v1_64_correct (encoding : Encoding) (day : DayIndex) (h : int64Range.Contains day) :
    encoding.toISO? (v1_64 encoding day) = some (DayIndex.weekday day) := by
  rw [v1_64_code encoding day h, code_toISO]

theorem sparks_correct (width : SparksWidth) (day : DayIndex) (h : width.inputRange.Contains day) :
    Encoding.sundayZero.toISO? (width.run day) = some (DayIndex.weekday day) := by
  rw [sparks_code width day h, code_toISO]

/-- Padding the divisor preserves the given remainder if it fits the padded interval. -/
theorem padding_mod (x divisor padding quotient : Int)
    (lower : 0 ≤ x - divisor * quotient) (upper : x - divisor * quotient < divisor + padding) :
    (x + padding * quotient) % (divisor + padding) = x - divisor * quotient :=
  Silmaril.Proofs.Numeric.FastWeekday.padding_mod x divisor padding quotient lower upper

theorem firstAttempt_correct (day : DayIndex) (h : int32Range.Contains day) :
    Encoding.sundayZero.toISO? (firstAttempt day) = some (DayIndex.weekday day) := by
  rw [firstAttempt_code day h, code_toISO]

end Silmaril.Numeric.FastWeekday

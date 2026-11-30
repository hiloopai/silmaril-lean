module

public import Silmaril.Numeric.Gregorian.BoostPadding.Defs
public import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
public import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.BoostPadding.Decode
import Silmaril.Proofs.Numeric.Gregorian.BoostPadding.Encode

/-! # Gregorian exactness and source domains of the two Boost padding variants -/

public section

namespace Silmaril.Numeric.Gregorian.BoostPadding

open DateConversionReferences
open _root_.Silmaril.Numeric.Gregorian.BoostPadding.Internal

/-- At integer width, both padding calculations produce the same quarter-day numerator. -/
theorem paddedQuarter_eq (a : Int) : paddedQuarterDay a = 4 * paddedDay a + 3 :=
  Proofs.Numeric.Gregorian.BoostPadding.paddedQuarter_eq a

/-- The whole-day padding decoder is exact on the signed timeline. -/
theorem decode1_eq_ofEpochDay (day : Int) : decode1 day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.BoostPadding.decode1_eq day

/-- The quarter-day padding decoder is exact on the signed timeline. -/
theorem decode2_eq_ofEpochDay (day : Int) : decode2 day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.BoostPadding.decode2_eq day

/-- The three mathematical decoders agree with zero normalized error on the
    entire signed timeline. -/
theorem decode_agree (day : Int) :
    decode1 day = decode2 day ∧ decode2 day = Boost.decode day ∧
    decodedEpochDayError (some (decode1 day)) (some (decode2 day)) = some 0 ∧
    decodedEpochDayError (some (decode1 day)) (some (Boost.decode day)) = some 0 ∧
    decodedEpochDayError (some (decode2 day)) (some (Boost.decode day)) = some 0 := by
  simp [decode1_eq_ofEpochDay, decode2_eq_ofEpochDay, Boost.decode_exact,
    decodedEpochDayError, CivilDate.toEpochDay?_ofEpochDay]

/-- The inclusive source interval is exactly the guard that the aligned day
    is nonnegative and the padded quarter-day fits UInt32. The latter numerator
    is also `4 * paddedDay a + 3` in version 1. -/
theorem dayRange_iff (day : Int) :
    DayRange day ↔ 0 ≤ aligned day ∧ paddedQuarterDay (aligned day) < 4294967296 :=
  Proofs.Numeric.Gregorian.BoostPadding.dayRange_iff day

/-- On the whole-day padding source domain, the word expressions refine the integer ones. -/
theorem decodeWord1_refines (day : Int32) (range : DayRange day.toInt) :
    decodeWord1 day = some (decode1 day.toInt) :=
  Proofs.Numeric.Gregorian.BoostPadding.decodeWord1_eq day range

/-- On the quarter-day padding source domain, the word expressions refine the integer ones. -/
theorem decodeWord2_refines (day : Int32) (range : DayRange day.toInt) :
    decodeWord2 day = some (decode2 day.toInt) :=
  Proofs.Numeric.Gregorian.BoostPadding.decodeWord2_eq day range

/-- Both source decoders return the valid reference date throughout their common interval. -/
theorem decodeWords_eq_ofEpochDay (day : Int32) (range : DayRange day.toInt) :
    decodeWord1 day = some (CivilDate.ofEpochDay day.toInt) ∧
    decodeWord2 day = some (CivilDate.ofEpochDay day.toInt) := by
  rw [decodeWord1_refines day range, decodeWord2_refines day range,
    decode1_eq_ofEpochDay, decode2_eq_ofEpochDay]
  exact ⟨rfl, rfl⟩

/-- Missing source results characterize signed overflow of the alignment sums.
    Unsigned wrap can occur earlier and still return a candidate. -/
theorem decodeWords_overflow_iff (day : Int32) :
    (decodeWord1 day = none ↔ 2145011015 < day.toInt) ∧
    (decodeWord2 day = none ↔ 2145011015 < day.toInt) :=
  Proofs.Numeric.Gregorian.BoostPadding.decodeWords_overflow_iff day

/-- The two source decoders agree on their proved domain, with normalized error zero. -/
theorem decodeWords_agree (day : Int32) (range : DayRange day.toInt) :
    decodeWord1 day = decodeWord2 day ∧
    decodedEpochDayError (decodeWord1 day) (decodeWord2 day) = some 0 := by
  obtain ⟨h1, h2⟩ := decodeWords_eq_ofEpochDay day range
  simp [h1, h2, decodedEpochDayError, CivilDate.toEpochDay?_ofEpochDay]

/-- The common interval with ordinary Boost is its whole public interval. -/
theorem boostDayRange_subset {day : Int} (range : Boost.DayRange day) : DayRange day :=
  ⟨by have := range.1; omega, by have := range.2; omega⟩

/-- On Boost's entire public interval each variant yields its same date and zero
    normalized epoch-day error against ordinary Boost. -/
theorem boost_decodeWords_agree (day : Int32) (range : Boost.DayRange day.toInt) :
    decodeWord1 day = Boost.decodeCpp? day.toInt ∧
    decodeWord2 day = Boost.decodeCpp? day.toInt ∧
    decodedEpochDayError (decodeWord1 day) (Boost.decodeCpp? day.toInt) = some 0 ∧
    decodedEpochDayError (decodeWord2 day) (Boost.decodeCpp? day.toInt) = some 0 := by
  obtain ⟨h1, h2⟩ := decodeWords_eq_ofEpochDay day (boostDayRange_subset range)
  simp [h1, h2, Boost.decodeCpp?_eq, range, decodedEpochDayError, CivilDate.toEpochDay?_ofEpochDay]

/-- Both integer inverses normalize to the Gregorian Unix epoch day. -/
theorem encode_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) :=
  Boost.julianDay_exact valid

/-- Either supported unsigned long width preserves the signed 32-bit return observation. -/
theorem inverse_long_width (sum : Int) :
    signed32 (DateConversionReferences.Internal.unsigned 32 sum) = signed32 sum ∧
    signed32 (DateConversionReferences.Internal.unsigned 64 sum) = signed32 sum :=
  Proofs.Numeric.Gregorian.BoostPadding.inverseLongWidth sum

/-- The two source inverses have the same signed guard and normalized observation
    for all typed inputs, including invalid date fields. -/
theorem encodeWords_agree (year : Int32) (month day : UInt32) :
    encodeWord1 year month day = encodeWord2 year month day :=
  Proofs.Numeric.Gregorian.BoostPadding.encodeWords_eq year month day

/-- The inverse can overflow at the signed year bias or the signed subtraction
    of the promoted month carry. Version 2 shares this guard. -/
theorem encodeWord1_overflow_iff (year : Int32) (month day : UInt32) :
    encodeWord1 year month day = none ↔
      2147483648 ≤ year.toInt + 4800 ∨
      year.toInt + 4800 - inverseMonthCarry month < -2147483648 :=
  Proofs.Numeric.Gregorian.BoostPadding.encodeWord1_overflow_iff year month day

/-- For valid dates, the biased March year fits unsigned short exactly on this
    inclusive epoch-day interval. -/
theorem dateRange_iff {date : CivilDate} {epochDay : Int} (h : date.toEpochDay? = some epochDay) :
    DateRange date ↔ -2472632 ≤ epochDay ∧ epochDay ≤ 21463899 :=
  Proofs.Numeric.Gregorian.BoostPadding.dateRange_iff h

/-- On valid civil fields, version 1 returns the reference value exactly when
    the biased March year fits unsigned short. -/
theorem encodeWord1_exact_iff (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay) :
    encodeWord1 year month day = some epochDay ↔ DateRange ⟨year.toInt, month.toNat, day.toNat⟩ :=
  Proofs.Numeric.Gregorian.BoostPadding.encodeWord1_iff year month day h

/-- Version 2 shares the same exact inverse domain. -/
theorem encodeWord2_exact_iff (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay) :
    encodeWord2 year month day = some epochDay ↔ DateRange ⟨year.toInt, month.toNat, day.toNat⟩ := by
  rw [← encodeWords_agree, encodeWord1_exact_iff year month day h]

/-- Both normalized source inverses agree with ordinary Boost for every valid
    date in the public Boost year interval. -/
theorem boost_encodeWords_agree (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay)
    (range : Boost.DateRange ⟨year.toInt, month.toNat, day.toNat⟩) :
    encodeWord1 year month day = Boost.encodeCpp? ⟨year.toInt, month.toNat, day.toNat⟩ ∧
    encodeWord2 year month day = Boost.encodeCpp? ⟨year.toInt, month.toNat, day.toNat⟩ := by
  have days := (Boost.dayRange_iff epochDay).mpr (CivilDate.ofEpochDay_toEpochDay? h ▸ range)
  have lo := days.1
  have hi := days.2
  have exactWord := (encodeWord1_exact_iff year month day h).mpr
    ((dateRange_iff h).mpr ⟨by omega, by omega⟩)
  rw [← encodeWords_agree, exactWord, Boost.encodeCpp?_eq, ite_eq_left range, h]
  exact ⟨rfl, rfl⟩

end Silmaril.Numeric.Gregorian.BoostPadding

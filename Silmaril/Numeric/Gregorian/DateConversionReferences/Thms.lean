module

public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences.Mathematical
import Silmaril.Proofs.Numeric.Gregorian.DateConversionReferences.FixedWidth

/-! # Exactness and fixed-width refinement of the Gregorian references -/

public section

namespace Silmaril.Numeric.Gregorian.DateConversionReferences

namespace Boost

/-- For every valid civil date, subtract the integral Julian day at the Unix epoch. -/
theorem julianDay_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (julianDay date - unixJulianDay) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.boostJulianDay valid

/-- The unbounded mathematical decode agrees with the civil reference on all integers. -/
theorem decode_exact (day : Int) : decode day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.DateConversionReferences.boostDecode day

/-- The normalized day interval selects exactly the years of Boost's Gregorian date type. -/
theorem dayRange_iff (day : Int) : DayRange day ↔ DateRange (CivilDate.ofEpochDay day) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.boostRange day

/-- The width-limited encoder agrees with the normalized mathematical formula. -/
theorem encodeCpp?_refines {date : CivilDate} (valid : date.Valid) (range : DateRange date) :
    encodeCpp? date = some (julianDay date - unixJulianDay) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.boostEncodeRefines valid range

/-- For the supported input days, all unsigned operations and field casts preserve the result. -/
theorem decodeCpp?_refines {day : Int} (range : DayRange day) :
    decodeCpp? day = some (decode day) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.boostDecodeRefines range

/-- On supported years, encoding has the civil encoder's validity and result. -/
theorem encodeCpp?_eq (date : CivilDate) :
    encodeCpp? date = if DateRange date then date.toEpochDay? else none := by
  by_cases range : DateRange date
  · by_cases valid : date.Valid
    · rw [ite_eq_left range, encodeCpp?_refines valid range, julianDay_exact valid]
    · simp [encodeCpp?, CivilDate.toEpochDay?, range, valid]
  · simp [encodeCpp?, range]

/-- Every accepted day decodes exactly. Out-of-range input yields `none`. -/
theorem decodeCpp?_eq (day : Int) :
    decodeCpp? day = if DayRange day then some (CivilDate.ofEpochDay day) else none := by
  by_cases range : DayRange day
  · rw [ite_eq_left range, decodeCpp?_refines range, decode_exact]
  · simp [decodeCpp?, range]

end Boost

namespace NeriSchneider

/-- The unbounded encoder uses the Unix epoch and is exact on every valid date. -/
theorem encode_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.neriEncode valid

/-- Before applying the fixed-width bounds, the mathematical decode is exact on all integers. -/
theorem decode_exact (day : Int) : decode day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.DateConversionReferences.neriDecode day

/-- The advertised encoder dates cover a proper subinterval of the decoder's days. -/
theorem dateRange_iff (date : CivilDate) (valid : date.Valid) :
    DateRange date ↔ EncodeDayRange (encode date) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.neriRange valid

/-- On the supported dates, the unsigned arithmetic and signed result refine the encoder. -/
theorem encodeCpp?_refines {date : CivilDate} (valid : date.Valid) (range : DateRange date) :
    encodeCpp? date = some (encode date) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.neriEncodeRefines valid range

/-- On the supported days, the reciprocal and fixed-width operations refine the decoder. -/
theorem decodeCpp?_refines {day : Int} (range : DayRange day) :
    decodeCpp? day = some (decode day) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.neriDecodeRefines range

/-- On supported dates, encoding has the civil encoder's validity and result. -/
theorem encodeCpp?_eq (date : CivilDate) :
    encodeCpp? date = if DateRange date then date.toEpochDay? else none := by
  by_cases range : DateRange date
  · by_cases valid : date.Valid
    · rw [ite_eq_left range, encodeCpp?_refines valid range, encode_exact valid]
    · simp [encodeCpp?, CivilDate.toEpochDay?, range, valid]
  · simp [encodeCpp?, range]

/-- Every accepted day decodes exactly. Out-of-range input yields `none`. -/
theorem decodeCpp?_eq (day : Int) :
    decodeCpp? day = if DayRange day then some (CivilDate.ofEpochDay day) else none := by
  by_cases range : DayRange day
  · rw [ite_eq_left range, decodeCpp?_refines range, decode_exact]
  · simp [decodeCpp?, range]

end NeriSchneider

/-- On the common fixed-width domain the normalized signed difference is zero. -/
theorem decodedEpochDayError_cpp (day : Int) (boost : Boost.DayRange day) :
    decodedEpochDayError (Boost.decodeCpp? day) (NeriSchneider.decodeCpp? day) = some 0 := by
  have lo := boost.1
  have hi := boost.2
  have neri : NeriSchneider.DayRange day := ⟨by omega, by omega⟩
  simp [Boost.decodeCpp?_eq, NeriSchneider.decodeCpp?_eq, boost, neri, decodedEpochDayError,
    CivilDate.toEpochDay?_ofEpochDay]

/-- Both unbounded mathematical decoders have zero normalized error on all integers. -/
theorem decodedEpochDayError_math (day : Int) :
    decodedEpochDayError (some (Boost.decode day)) (some (NeriSchneider.decode day)) = some 0 := by
  simp [Boost.decode_exact, NeriSchneider.decode_exact, decodedEpochDayError,
    CivilDate.toEpochDay?_ofEpochDay]

namespace LLVM

/-- The pinned port's signed remainder subtracts 2048 from the packed numerator
    precisely for a negative March-based year with nonzero remainder modulo four.
    This is a statement about the packed numerator, before extraction of fields. -/
theorem packedMonthDay_eq (year shift yearPart : Int) :
    packedMonthDay year shift yearPart = packedMonthDayLowBits year shift yearPart -
      (if year < 0 ∧ year % 4 ≠ 0 then 2048 else 0) :=
  Proofs.Numeric.Gregorian.DateConversionReferences.llvmPackedMonthDay year shift yearPart

end LLVM

end Silmaril.Numeric.Gregorian.DateConversionReferences

module

public import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Boundaries
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Calendar
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Phase
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.FixedWidth
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Inverse

/-! Exact intervals, source refinement and comparisons for fast32 v2. -/

public section

namespace Silmaril.Numeric.Gregorian.BenjoffeFast32V2

/-- The century reciprocal computes the complete Gregorian padding. -/
theorem julian_eq {rev : Int} (lo : 0 ≤ rev) (hi : rev ≤ 1163050697) :
    Internal.julian rev = rev + (4 * rev / 146097) - (4 * rev / 146097) / 4 :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.julian_eq lo hi

/-- The year reciprocal, with its source sign, gives the backwards year minus one. -/
theorem high_year {jul : Int} (lo : 0 < jul) (hi : jul ≤ 1163074580) :
    Internal.yearProduct jul / 4294967296 = -(4 * jul / 1461) - 1 :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.high_year lo hi

/-- Each decoder interval is representable by the signed 32-bit source input. -/
theorem dayRange_fitsInt32 (p : Profile) {day : Int} (h : p.DayRange day) : FitsInt32 day := by
  obtain ⟨lo, hi⟩ := h
  cases p <;> dsimp [Profile.lower, Profile.upper, FitsInt32] at * <;> omega

/-- All three unbounded profiles agree with the civil decoder on their intervals. -/
theorem decode_exact (p : Profile) {day : Int} (h : p.DayRange day) :
    decode p day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.decode_exact p h

/-- The C++20 model refines the unbounded kernel for both comparison widths. -/
theorem decodeCpp_refines (p : Profile) (width : CompareWidth) {day : Int} (h : p.DayRange day) :
    decodeCpp p width day = decode p day :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.decodeCpp_refines p width h

/-- Every admitted source day produces the common civil date. -/
theorem decodeCpp_exact (p : Profile) (width : CompareWidth) {day : Int} (h : p.DayRange day) :
    decodeCpp p width day = CivilDate.ofEpochDay day :=
  (decodeCpp_refines p width h).trans (decode_exact p h)

/-- The checked decoder returns a civil date exactly on its profile's interval. -/
theorem decodeCpp?_eq (p : Profile) (width : CompareWidth) (day : Int) :
    decodeCpp? p width day = if p.DayRange day then some (CivilDate.ofEpochDay day) else none := by
  by_cases h : p.DayRange day <;> simp [decodeCpp?, h, decodeCpp_exact]

/-- Both arithmetic branches have the same decoded observation throughout the interval. -/
theorem decodeCpp_width_eq (p : Profile) {day : Int} (h : p.DayRange day) :
    decodeCpp p .w32 day = decodeCpp p .w64 day :=
  (decodeCpp_exact p .w32 h).trans (decodeCpp_exact p .w64 h).symm

/-- Immediately below the interval the source result is a valid date one day early.
For B this is the first day advertised by the header. -/
theorem lower_failure (p : Profile) (width : CompareWidth) :
    (decodeCpp p width (p.lower - 1)).toEpochDay? = some (p.lower - 2) :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.lower_failure p width

/-- Immediately above the interval the source result is a valid date one day late. -/
theorem upper_failure (p : Profile) (width : CompareWidth) :
    (decodeCpp p width (p.upper + 1)).toEpochDay? = some (p.upper + 2) :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.upper_failure p width

/-- Every contiguous exact interval containing epoch day zero is contained in the profile's interval. -/
theorem maximal_interval (p : Profile) (width : CompareWidth) {lo hi : Int}
    (zero : lo ≤ 0 ∧ 0 ≤ hi)
    (exactOn : ∀ day, lo ≤ day → day ≤ hi → decodeCpp p width day = CivilDate.ofEpochDay day) :
    p.lower ≤ lo ∧ hi ≤ p.upper :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.maximal_interval p width zero exactOn

/-- The fixed-width Boost reference agrees on the common admitted days. -/
theorem decodeCpp?_eq_boost (p : Profile) (width : CompareWidth) {day : Int}
    (h : p.DayRange day) (boost : DateConversionReferences.Boost.DayRange day) :
    decodeCpp? p width day = DateConversionReferences.Boost.decodeCpp? day := by
  simp [decodeCpp?_eq, DateConversionReferences.Boost.decodeCpp?_eq, h, boost]

/-- The fixed-width Neri–Schneider reference agrees on the common admitted days. -/
theorem decodeCpp?_eq_neri (p : Profile) (width : CompareWidth) {day : Int}
    (h : p.DayRange day) (neri : DateConversionReferences.NeriSchneider.DayRange day) :
    decodeCpp? p width day = DateConversionReferences.NeriSchneider.decodeCpp? day := by
  simp [decodeCpp?_eq, DateConversionReferences.NeriSchneider.decodeCpp?_eq, h, neri]

/-- The mathematical inverse encodes every valid civil date. -/
theorem encode_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.encode_exact valid

/-- The source inverse's signed input and intermediate expressions are representable. -/
theorem encodeCpp_signed_fits {date : CivilDate} {day : Int}
    (encoded : date.toEpochDay? = some day) (range : FitsInt32 day) :
    FitsInt32 date.year ∧ FitsInt32 (date.year + 5880000) ∧
    FitsInt32 (979 * (date.month : Int)) ∧
    FitsInt32 (979 * (date.month : Int) + if date.month ≤ 2 then 8829 else -2919) :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.encodeCpp_signed_fits encoded range

/-- The shared C++ inverse is exact across the full signed 32-bit output range. -/
theorem encodeCpp_exact {date : CivilDate} {day : Int}
    (encoded : date.toEpochDay? = some day) (range : FitsInt32 day) : encodeCpp date = day :=
  Proofs.Numeric.Gregorian.BenjoffeFast32V2.encodeCpp_exact encoded range

/-- The source inverse recovers each admitted decoder input. -/
theorem encodeCpp_decodeCpp (p : Profile) (width : CompareWidth) {day : Int} (h : p.DayRange day) :
    encodeCpp (decodeCpp p width day) = day := by
  rw [decodeCpp_exact p width h]
  exact encodeCpp_exact (CivilDate.toEpochDay?_ofEpochDay day) (dayRange_fitsInt32 p h)

end Silmaril.Numeric.Gregorian.BenjoffeFast32V2

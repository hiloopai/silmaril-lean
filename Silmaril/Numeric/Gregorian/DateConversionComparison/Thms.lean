module

public import Silmaril.Numeric.Gregorian.DateConversionComparison.Defs
public import Silmaril.Numeric.BenJoffeFastDate64.Thms
public import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
public import Silmaril.Numeric.Gregorian.Joffe.Thms
import Silmaril.Proofs.Numeric.Gregorian.DateConversionComparison.Domains
import Init.Data.SInt.Lemmas

/-! # Cross-family agreement on signed Unix epoch days -/

public section

namespace Silmaril.Numeric.Gregorian.DateConversionComparison

open DateConversionReferences

theorem DecodeAgreement.date_eq {day : Int} {left right : Option CivilDate}
    (h : DecodeAgreement day left right) : left = right :=
  h.left_eq.trans h.right_eq.symm

/-- If both dates are supplied as civil fields, their fields agree. -/
theorem DecodeAgreement.civilDate_eq {day : Int} {left right : CivilDate}
    (h : DecodeAgreement day (some left) (some right)) : left = right :=
  Option.some.inj h.date_eq

/-- Normalize both successful decodes with the checked civil encoder before subtracting. -/
theorem DecodeAgreement.error_eq {day : Int} {left right : Option CivilDate}
    (h : DecodeAgreement day left right) : decodedEpochDayError left right = some 0 := by
  rw [h.left_eq, h.right_eq]
  simp [decodedEpochDayError, CivilDate.toEpochDay?_ofEpochDay]

theorem article1_dayRange_of_boost {day : Int} (range : Boost.DayRange day) :
    Article1DayRange day :=
  Proofs.Numeric.Gregorian.DateConversionComparison.article1_dayRange_of_boost range

theorem neri_dayRange_of_article1 {day : Int} (range : Article1DayRange day) :
    NeriSchneider.DayRange day :=
  Proofs.Numeric.Gregorian.DateConversionComparison.neri_dayRange_of_article1 range

theorem int32_dayRange_of_neri {day : Int} (range : NeriSchneider.DayRange day) :
    Int32DayRange day :=
  Proofs.Numeric.Gregorian.DateConversionComparison.int32_dayRange_of_neri range

theorem wide_dayRange_of_int32 {day : Int} (range : Int32DayRange day) :
    BenJoffeFastDate64.InRange day :=
  Proofs.Numeric.Gregorian.DateConversionComparison.wide_dayRange_of_int32 range

theorem int32_dayRange_toInt (day : Int32) : Int32DayRange day.toInt :=
  ⟨day.le_toInt, day.toInt_le⟩

/-- Every integer in the signed Int32 interval has an identical signed word input. -/
theorem int32_toInt_ofInt {day : Int} (range : Int32DayRange day) : (Int32.ofInt day).toInt = day :=
  Proofs.Numeric.Gregorian.DateConversionComparison.int32_toInt_ofInt range

/-- Every day in the wide mathematical proof domain has an identical signed word input. -/
theorem wide_toInt_ofInt {day : Int} (range : BenJoffeFastDate64.InRange day) :
    (BitVec.ofInt 64 day).toInt = day :=
  Proofs.Numeric.Gregorian.DateConversionComparison.wide_toInt_ofInt range

theorem wide_dayRange_of_neri {day : Int} (range : NeriSchneider.DayRange day) :
    BenJoffeFastDate64.InRange day :=
  wide_dayRange_of_int32 (int32_dayRange_of_neri range)

theorem neri_dayRange_of_boost {day : Int} (range : Boost.DayRange day) :
    NeriSchneider.DayRange day :=
  neri_dayRange_of_article1 (article1_dayRange_of_boost range)

/-- The wide/Boost word intersection is the entire Boost decoder interval. -/
theorem wide_boost_dayRange_iff (day : Int) :
    BenJoffeFastDate64.InRange day ∧ Boost.DayRange day ↔ Boost.DayRange day :=
  ⟨And.right, fun h => ⟨wide_dayRange_of_neri (neri_dayRange_of_boost h), h⟩⟩

/-- The wide/Neri–Schneider word intersection is the entire supplement decoder interval. -/
theorem wide_neri_dayRange_iff (day : Int) :
    BenJoffeFastDate64.InRange day ∧ NeriSchneider.DayRange day ↔ NeriSchneider.DayRange day :=
  ⟨And.right, fun h => ⟨wide_dayRange_of_neri h, h⟩⟩

private theorem wide_word_of_int32 (profile : BenJoffeFastDate64.Profile) (day : Int32) :
    BenJoffeFastDate64.decodeWord profile (BitVec.ofInt 64 day.toInt) =
      CivilDate.ofEpochDay day.toInt := by
  have range := wide_dayRange_of_int32 (int32_dayRange_toInt day)
  have signed : (BitVec.ofInt 64 day.toInt).toInt = day.toInt := wide_toInt_ofInt range
  exact (BenJoffeFastDate64.decodeWord_eq profile _ (signed.symm ▸ range)).trans
    (congrArg CivilDate.ofEpochDay signed)

/-! ## Mathematical decoders -/

/-- Boost's mathematical decoder is exact on all integers, so the overlap is the wide interval. -/
theorem wide_boost_decode_math (profile : BenJoffeFastDate64.Profile) {day : Int}
    (range : BenJoffeFastDate64.InRange day) :
    DecodeAgreement day (some (BenJoffeFastDate64.decode profile day)) (some (Boost.decode day)) :=
  ⟨congrArg some (BenJoffeFastDate64.decode_eq profile range),
    congrArg some (Boost.decode_exact day)⟩

/-- Neri–Schneider's mathematical decoder is exact on all integers.
The overlap is the wide interval. -/
theorem wide_neri_decode_math (profile : BenJoffeFastDate64.Profile) {day : Int}
    (range : BenJoffeFastDate64.InRange day) :
    DecodeAgreement day (some (BenJoffeFastDate64.decode profile day))
      (some (NeriSchneider.decode day)) :=
  ⟨congrArg some (BenJoffeFastDate64.decode_eq profile range),
    congrArg some (NeriSchneider.decode_exact day)⟩

theorem article1_wide_decode_math (profile : BenJoffeFastDate64.Profile) {day : Int}
    (range : BenJoffeFastDate64.InRange day) :
    DecodeAgreement day (some (Joffe.article1 day))
      (some (BenJoffeFastDate64.decode profile day)) :=
  ⟨congrArg some (Joffe.article1_eq_ofEpochDay day),
    congrArg some (BenJoffeFastDate64.decode_eq profile range)⟩

theorem article2_wide_decode_math (profile : BenJoffeFastDate64.Profile) {day : Int}
    (range : BenJoffeFastDate64.InRange day) :
    DecodeAgreement day (some (Joffe.article2 day))
      (some (BenJoffeFastDate64.decode profile day)) :=
  ⟨congrArg some (Joffe.article2_eq_ofEpochDay day),
    congrArg some (BenJoffeFastDate64.decode_eq profile range)⟩

theorem article1_boost_decode_math (day : Int) :
    DecodeAgreement day (some (Joffe.article1 day)) (some (Boost.decode day)) :=
  ⟨congrArg some (Joffe.article1_eq_ofEpochDay day), congrArg some (Boost.decode_exact day)⟩

theorem article1_neri_decode_math (day : Int) :
    DecodeAgreement day (some (Joffe.article1 day)) (some (NeriSchneider.decode day)) :=
  ⟨congrArg some (Joffe.article1_eq_ofEpochDay day),
    congrArg some (NeriSchneider.decode_exact day)⟩

theorem article2_boost_decode_math (day : Int) :
    DecodeAgreement day (some (Joffe.article2 day)) (some (Boost.decode day)) :=
  ⟨congrArg some (Joffe.article2_eq_ofEpochDay day), congrArg some (Boost.decode_exact day)⟩

theorem article2_neri_decode_math (day : Int) :
    DecodeAgreement day (some (Joffe.article2 day)) (some (NeriSchneider.decode day)) :=
  ⟨congrArg some (Joffe.article2_eq_ofEpochDay day),
    congrArg some (NeriSchneider.decode_exact day)⟩

theorem article1_article2_decode_math (day : Int) :
    DecodeAgreement day (some (Joffe.article1 day)) (some (Joffe.article2 day)) :=
  ⟨congrArg some (Joffe.article1_eq_ofEpochDay day),
    congrArg some (Joffe.article2_eq_ofEpochDay day)⟩

theorem boost_neri_decode_math (day : Int) :
    DecodeAgreement day (some (Boost.decode day)) (some (NeriSchneider.decode day)) :=
  ⟨congrArg some (Boost.decode_exact day), congrArg some (NeriSchneider.decode_exact day)⟩

/-! ## Word decoders -/

theorem wide_boost_decode_word (profile : BenJoffeFastDate64.Profile) (day : BitVec 64)
    (range : BenJoffeFastDate64.InRange day.toInt ∧ Boost.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (BenJoffeFastDate64.decodeWord profile day))
      (Boost.decodeCpp? day.toInt) :=
  ⟨congrArg some (BenJoffeFastDate64.decodeWord_eq profile day range.1),
    by rw [Boost.decodeCpp?_eq, ite_eq_left range.2]⟩

theorem wide_neri_decode_word (profile : BenJoffeFastDate64.Profile) (day : BitVec 64)
    (range : BenJoffeFastDate64.InRange day.toInt ∧ NeriSchneider.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (BenJoffeFastDate64.decodeWord profile day))
      (NeriSchneider.decodeCpp? day.toInt) :=
  ⟨congrArg some (BenJoffeFastDate64.decodeWord_eq profile day range.1),
    by rw [NeriSchneider.decodeCpp?_eq, ite_eq_left range.2]⟩

/-- Every signed Int32 day fits in either wide profile's proved range. -/
theorem article2_wide_decode_word (profile : BenJoffeFastDate64.Profile) (day : Int32) :
    DecodeAgreement day.toInt (some (Joffe.article2Word day))
      (some (BenJoffeFastDate64.decodeWord profile (BitVec.ofInt 64 day.toInt))) :=
  ⟨congrArg some (Joffe.article2Word_eq_ofEpochDay day),
    congrArg some (wide_word_of_int32 profile day)⟩

/-- Article 1's word guard determines the intersection with the wide range. -/
theorem article1_wide_decode_word (profile : BenJoffeFastDate64.Profile) (day : Int32)
    (range : Article1DayRange day.toInt) :
    DecodeAgreement day.toInt (some (Joffe.article1Word day))
      (some (BenJoffeFastDate64.decodeWord profile (BitVec.ofInt 64 day.toInt))) :=
  ⟨congrArg some (Joffe.article1Word_eq_ofEpochDay day range.1 range.2),
    congrArg some (wide_word_of_int32 profile day)⟩

/-- The narrower Boost guard determines this intersection. -/
theorem article1_boost_decode_word (day : Int32) (range : Boost.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (Joffe.article1Word day)) (Boost.decodeCpp? day.toInt) := by
  have article1 := article1_dayRange_of_boost range
  exact ⟨congrArg some (Joffe.article1Word_eq_ofEpochDay day article1.1 article1.2),
    by rw [Boost.decodeCpp?_eq, ite_eq_left range]⟩

/-- The narrower Article 1 guard determines this intersection. -/
theorem article1_neri_decode_word (day : Int32) (range : Article1DayRange day.toInt) :
    DecodeAgreement day.toInt (some (Joffe.article1Word day)) (NeriSchneider.decodeCpp? day.toInt) :=
  ⟨congrArg some (Joffe.article1Word_eq_ofEpochDay day range.1 range.2),
    by rw [NeriSchneider.decodeCpp?_eq, ite_eq_left (neri_dayRange_of_article1 range)]⟩

theorem article2_boost_decode_word (day : Int32) (range : Boost.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (Joffe.article2Word day)) (Boost.decodeCpp? day.toInt) :=
  ⟨congrArg some (Joffe.article2Word_eq_ofEpochDay day),
    by rw [Boost.decodeCpp?_eq, ite_eq_left range]⟩

theorem article2_neri_decode_word (day : Int32) (range : NeriSchneider.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (Joffe.article2Word day)) (NeriSchneider.decodeCpp? day.toInt) :=
  ⟨congrArg some (Joffe.article2Word_eq_ofEpochDay day),
    by rw [NeriSchneider.decodeCpp?_eq, ite_eq_left range]⟩

theorem article1_article2_decode_word (day : Int32) (range : Article1DayRange day.toInt) :
    DecodeAgreement day.toInt (some (Joffe.article1Word day)) (some (Joffe.article2Word day)) :=
  ⟨congrArg some (Joffe.article1Word_eq_ofEpochDay day range.1 range.2),
    congrArg some (Joffe.article2Word_eq_ofEpochDay day)⟩

theorem boost_neri_decode_word (day : Int) (range : Boost.DayRange day) :
    DecodeAgreement day (Boost.decodeCpp? day) (NeriSchneider.decodeCpp? day) :=
  ⟨by rw [Boost.decodeCpp?_eq, ite_eq_left range],
    by rw [NeriSchneider.decodeCpp?_eq, ite_eq_left (neri_dayRange_of_boost range)]⟩

/-! ## Encoders -/

/-- Subtract Boost's Julian day for 1970-01-01 (2440588) before comparing. -/
theorem wide_boost_encode_math {date : CivilDate} (valid : date.Valid) :
    BenJoffeFastDate64.encode date = Boost.julianDay date - Boost.unixJulianDay :=
  Option.some.inj ((BenJoffeFastDate64.encode_eq valid).symm.trans (Boost.julianDay_exact valid))

theorem wide_neri_encode_math {date : CivilDate} (valid : date.Valid) :
    BenJoffeFastDate64.encode date = NeriSchneider.encode date :=
  Option.some.inj <| (BenJoffeFastDate64.encode_eq valid).symm.trans (NeriSchneider.encode_exact valid)

theorem article_wide_encode_math {date : CivilDate} (valid : date.Valid) :
    Joffe.encode date = BenJoffeFastDate64.encode date :=
  Joffe.encode_eq_toEpochDay (BenJoffeFastDate64.encode_eq valid)

/-- The wide inverse has no width guard, so the checked overlap is Boost's valid date range. -/
theorem wide_boost_encode_cpp {date : CivilDate} (valid : date.Valid)
    (range : Boost.DateRange date) :
    some (BenJoffeFastDate64.encode date) = Boost.encodeCpp? date := by
  rw [Boost.encodeCpp?_refines valid range, wide_boost_encode_math valid]

/-- The overlap uses the supplement's encoder bound, which is narrower than its decoder bound. -/
theorem wide_neri_encode_cpp {date : CivilDate} (valid : date.Valid)
    (range : NeriSchneider.DateRange date) :
    some (BenJoffeFastDate64.encode date) = NeriSchneider.encodeCpp? date := by
  rw [NeriSchneider.encodeCpp?_refines valid range, wide_neri_encode_math valid]

/-- The shared Article 1 and 2 word inverse agrees with the wide inverse for successful civil
encoding to a representable signed Int32 day. -/
theorem article_wide_encode_word (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay)
    (range : Int32DayRange epochDay) :
    (Joffe.encodeWord year month day).toInt = BenJoffeFastDate64.encode
      ⟨year.toInt, month.toNat, day.toNat⟩ := by
  have valid := CivilDate.ofEpochDay_toEpochDay? h ▸ CivilDate.ofEpochDay_valid epochDay
  rw [Joffe.encodeWord_eq_toEpochDay year month day h range.1 range.2]
  exact Option.some.inj (h.symm.trans (BenJoffeFastDate64.encode_eq valid))

end Silmaril.Numeric.Gregorian.DateConversionComparison

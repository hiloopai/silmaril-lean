module

public import Silmaril.Numeric.Gregorian.NeriSchneiderEras.Defs
public import Silmaril.Numeric.Gregorian.DateConversionComparison.Thms
import Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras.Decode
import Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras.Encode
import Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras.Compare

/-! # Civil observations of the Article 2 Neri–Schneider eras converter -/

public section

namespace Silmaril.Numeric.Gregorian.NeriSchneiderEras

open DateConversionComparison DateConversionReferences

/-- Euclidean era transport is exact on every signed integer day. -/
theorem decode_exact (day : Int) : decode day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.decode_exact day

/-- Every Int32 input has a valid date. Below `-2147468786`, its civil day is
the input plus `2^32`. From that threshold upward it is the input itself. -/
theorem decodeWord_eq (day : Int32) :
    decodeWord day = CivilDate.ofEpochDay (effectiveDay day) :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.decodeWord_eq day

theorem decodeWord_toEpochDay (day : Int32) :
    (decodeWord day).toEpochDay? = some (effectiveDay day) := by
  rw [decodeWord_eq, CivilDate.toEpochDay?_ofEpochDay]

theorem decodeWord_exact_iff (day : Int32) :
    decodeWord day = CivilDate.ofEpochDay day.toInt ↔ -dayBias ≤ day.toInt :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.decodeWord_exact_iff day

/-- The integer inverse agrees with the checked encoder for every valid date. -/
theorem encode_exact {date : CivilDate} (valid : date.Valid) :
    date.toEpochDay? = some (encode date) :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.encode_exact valid

/-- For valid dates, the inverse guard selects exactly the stated interval
of signed civil days. The bounds are inclusive. -/
theorem encodeRange_iff {date : CivilDate} {day : Int} (h : date.toEpochDay? = some day) :
    EncodeRange date ↔ -2147468786 ≤ day ∧ day ≤ 2147483647 :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.encodeRange_iff h

/-- With an aligned March year, the inverse returns the civil day modulo `2^32`. -/
theorem encodeWord_eq (year : Int32) (month day : UInt32)
    (valid : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).Valid)
    (aligned : AlignedYear ⟨year.toInt, month.toNat, day.toNat⟩) :
    encodeWord year month day = Int32.ofInt (encode ⟨year.toInt, month.toNat, day.toNat⟩) :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.encodeWord_eq year month day valid aligned

/-- With a representable signed day as well, the inverse observes the exact civil day. -/
theorem encodeWord_toInt (year : Int32) (month day : UInt32)
    (range : EncodeRange ⟨year.toInt, month.toNat, day.toNat⟩) :
    (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? =
      some (encodeWord year month day).toInt := by
  rw [encodeWord_eq year month day range.1 range.2.1, int32_toInt_ofInt range.2.2]
  exact encode_exact range.1

/-- On valid source fields, the inverse has the exact signed civil day
precisely on its guard. -/
theorem encodeWord_exact_iff (year : Int32) (month day : UInt32)
    (valid : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).Valid) :
    let date : CivilDate := ⟨year.toInt, month.toNat, day.toNat⟩
    (encodeWord year month day).toInt = encode date ↔ EncodeRange date :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.encodeWord_exact_iff year month day valid

/-- The guard gives correct civil readback through the source decoder. -/
theorem decodeWord_encodeWord (year : Int32) (month day : UInt32)
    (range : EncodeRange ⟨year.toInt, month.toNat, day.toNat⟩) :
    decodeWord (encodeWord year month day) = ⟨year.toInt, month.toNat, day.toNat⟩ := by
  have encoded := encodeWord_toInt year month day range
  rw [(decodeWord_exact_iff _).2 ((encodeRange_iff encoded).1 range).1]
  exact CivilDate.ofEpochDay_toEpochDay? encoded

/-- Re-encoding recovers the input bits, including those of the wrapped lower tail. -/
theorem encodeWord_decodeWord (day : Int32) :
    let date := decodeWord day
    encodeWord (Int32.ofInt date.year) (UInt32.ofNat date.month) (UInt32.ofNat date.day) = day :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.encodeWord_decodeWord day

/-- Exact date and zero normalized error on the entire ordinary Boost decoder guard. -/
theorem boost_agree (day : Int32) (range : Boost.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (decodeWord day)) (Boost.decodeCpp? day.toInt) :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.boost_agree day range

/-- Exact date and zero normalized error on the entire ordinary Neri–Schneider guard. -/
theorem neri_agree (day : Int32) (range : NeriSchneider.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (decodeWord day)) (NeriSchneider.decodeCpp? day.toInt) :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.neri_agree day range

/-- Above the era decoder's wrap threshold, both Article 2 decoders observe the input day. -/
theorem article2_agree (day : Int32) (lo : -dayBias ≤ day.toInt) :
    DecodeAgreement day.toInt (some (decodeWord day)) (some (Joffe.article2Word day)) :=
  ⟨congrArg some ((decodeWord_exact_iff day).2 lo), congrArg some (Joffe.article2Word_eq_ofEpochDay day)⟩

/-- Signed civil-day difference, eras converter minus Joffe's default Article 2 decoder. -/
theorem article2_error (day : Int32) :
    decodedEpochDayError (some (decodeWord day)) (some (Joffe.article2Word day)) =
      some (if -dayBias ≤ day.toInt then 0 else 4294967296) :=
  Proofs.Numeric.Gregorian.NeriSchneiderEras.article2_error day

end Silmaril.Numeric.Gregorian.NeriSchneiderEras

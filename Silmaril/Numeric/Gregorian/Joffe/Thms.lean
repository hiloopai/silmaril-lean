module

public import Silmaril.Numeric.Gregorian.Joffe.Defs
public import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.Joffe.Arithmetic
import Silmaril.Proofs.Numeric.Gregorian.Joffe.Words

/-! # Exactness of Joffe's 32-bit Julian Map and default bucket conversion -/

public section

namespace Silmaril.Numeric.Gregorian.Joffe

/-- The integer Julian Map is exact on the entire signed timeline, including
    the narrow source interval `[-12699422, 1061020353]`. -/
theorem article1_eq_ofEpochDay (day : Int) : article1 day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.Joffe.article1_eq day

/-- The source-width Julian Map refines the integer algorithm on its narrow interval. -/
theorem article1Word_eq_article1 (day : Int32)
    (lo : -12699422 ≤ day.toInt) (hi : day.toInt ≤ 1061020353) :
    article1Word day = article1 day.toInt :=
  Proofs.Numeric.Gregorian.Joffe.article1Word_eq day lo hi

/-- Both endpoints of the narrow interval are admitted by the word decoder. -/
theorem article1Word_eq_ofEpochDay (day : Int32)
    (lo : -12699422 ≤ day.toInt) (hi : day.toInt ≤ 1061020353) :
    article1Word day = CivilDate.ofEpochDay day.toInt := by
  rw [article1Word_eq_article1 day lo hi, article1_eq_ofEpochDay]

/-- The word decoder returns a valid date with signed civil-day error zero. -/
theorem article1Word_civilDayError (day : Int32)
    (lo : -12699422 ≤ day.toInt) (hi : day.toInt ≤ 1061020353) :
    (article1Word day).toEpochDay?.map (fun decoded => decoded - day.toInt) = some 0 := by
  rw [article1Word_eq_ofEpochDay day lo hi, CivilDate.toEpochDay?_ofEpochDay]
  simp

/-- The signed Int32 interval becomes 4096 unsigned buckets of size `2^20`.
    Subtracting seven Gregorian eras per bucket leaves the stated reduced day. -/
theorem article2_bucket_bounds (day : Int) (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    let u := day + 2147483648
    let b := u / 1048576
    let r := u % 1048576
    u = b * 1048576 + r ∧ 0 ≤ b ∧ b ≤ 4095 ∧ 0 ≤ r ∧ r < 1048576 ∧
      u - 1022679 * b = b * 25897 + r ∧
      0 ≤ u - 1022679 * b ∧ u - 1022679 * b ≤ 107096790 :=
  Proofs.Numeric.Gregorian.Joffe.bucket_bounds day lo hi

/-- The integer bucket formula is exact on the entire signed timeline,
    including the full signed Int32 interval. -/
theorem article2_eq_ofEpochDay (day : Int) : article2 day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.Joffe.article2_eq day

/-- The default bucket word decoder refines the integer algorithm for every Int32 word. -/
theorem article2Word_eq_article2 (day : Int32) : article2Word day = article2 day.toInt :=
  Proofs.Numeric.Gregorian.Joffe.article2Word_eq day

/-- The observed word result is the reference civil date on the full signed Int32 interval. -/
theorem article2Word_eq_ofEpochDay (day : Int32) :
    article2Word day = CivilDate.ofEpochDay day.toInt := by
  rw [article2Word_eq_article2, article2_eq_ofEpochDay]

/-- The integer inverse agrees with every successful checked civil encoding. -/
theorem encode_eq_toEpochDay {date : CivilDate} {day : Int} (h : date.toEpochDay? = some day) :
    encode date = day :=
  Proofs.Numeric.Gregorian.Joffe.encode_eq h

/-- The shared source inverse agrees with checked civil encoding whenever the
    fields form a valid Gregorian date and the epoch day fits signed Int32. -/
theorem encodeWord_eq_toEpochDay (year : Int32) (month day : UInt32) {epochDay : Int}
    (h : (⟨year.toInt, month.toNat, day.toNat⟩ : CivilDate).toEpochDay? = some epochDay)
    (lo : -2147483648 ≤ epochDay) (hi : epochDay ≤ 2147483647) :
    (encodeWord year month day).toInt = epochDay :=
  Proofs.Numeric.Gregorian.Joffe.encodeWord_eq year month day h lo hi

end Silmaril.Numeric.Gregorian.Joffe

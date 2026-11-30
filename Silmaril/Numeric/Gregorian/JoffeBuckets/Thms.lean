module

public import Silmaril.Numeric.Gregorian.JoffeBuckets.Defs
public import Silmaril.Numeric.Gregorian.Joffe.Thms
import Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets.L1
import Silmaril.Proofs.Numeric.Gregorian.JoffeBuckets.Appendix

/-! # Exactness and width limits of Joffe's L1 and Appendix A decoders -/

public section

namespace Silmaril.Numeric.Gregorian.JoffeBuckets

/-- All eight literal day/year pairs. Entry 4 uses the signed representative
    of the positive lifted day displacement, differing by one word modulus. -/
theorem l1_offsets (bucket : Fin 8) :
    let eras := l1EraShift (bucket.val : Int)
    (l1DayOffset bucket).toInt =
      719468 + 146097 * eras - (if bucket.val = 4 then 4294967296 else 0) ∧
    (l1YearOffset bucket).toInt = 400 * eras :=
  Proofs.Numeric.Gregorian.JoffeBuckets.l1_offsets bucket

/-- The logical shift gives the integer bucket and fits in three bits before indexing. -/
theorem l1_bucket_word (day : Int32) :
    ((l1BucketWord day).val : Int) = l1Bucket day.toInt ∧
    (l1BucketWord day).val = (day.toUInt32 >>> 29).toNat :=
  Proofs.Numeric.Gregorian.JoffeBuckets.l1_bucket_word day

/-- The L1 March coordinate stays within the Julian Map word interval on all Int32 inputs. -/
theorem l1_reduced_bounds (day : Int) (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    let bucket := l1Bucket day
    let j := (bucket + 4) % 8
    let r := day % 536870912
    let days := day + 719468 + 146097 * l1EraShift bucket
    0 ≤ bucket ∧ bucket < 8 ∧ day = (j - 4) * 536870912 + r ∧
      days = 719468 + (j - 4) * 110534 + r ∧ 277332 ≤ days ∧ days ≤ 537921981 :=
  Proofs.Numeric.Gregorian.JoffeBuckets.l1_reduced_bounds day lo hi

/-- The lifted L1 formula is exact on the entire signed timeline. -/
theorem l1_eq_ofEpochDay (day : Int) : l1 day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.JoffeBuckets.l1_eq day

theorem l1Word_eq_l1 (day : Int32) : l1Word day = l1 day.toInt :=
  Proofs.Numeric.Gregorian.JoffeBuckets.l1Word_eq day

theorem l1Word_eq_ofEpochDay (day : Int32) : l1Word day = CivilDate.ofEpochDay day.toInt := by
  rw [l1Word_eq_l1, l1_eq_ofEpochDay]

/-- L1 and the default Article 2 source have identical civil observations on Int32. -/
theorem l1Word_eq_article2Word (day : Int32) : l1Word day = Joffe.article2Word day := by
  rw [l1Word_eq_ofEpochDay, Joffe.article2Word_eq_ofEpochDay]

theorem l1Word_toEpochDay? (day : Int32) : (l1Word day).toEpochDay? = some day.toInt := by
  rw [l1Word_eq_ofEpochDay, CivilDate.toEpochDay?_ofEpochDay]

/-- Exponents up to 17 contain no full era. The default alignment fits the
    Article 1 word interval exactly for 19–29. The unpadded quarter-day word
    and Appendix A's more conservative table yield the same classification. -/
theorem appendix_limits (bits : Fin 32) :
    (erasPerBucket bits = 0 ↔ bits.val ≤ 17) ∧
    (maxMarchDay bits ≤ 1073719775 ↔ 19 ≤ bits.val ∧ bits.val ≤ 29) ∧
    (4 * maxMarchDay bits + 3 < 4294967296 ↔ 19 ≤ bits.val ∧ bits.val ≤ 29) ∧
    (4 * appendixTableMax bits + 3 < 4294967296 ↔ 19 ≤ bits.val ∧ bits.val ≤ 29) :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendix_limits bits

/-- The printed maximum uses the era stride in place of the full bucket size.
    Its larger alignment still bounds the actual March coordinate. -/
theorem appendix_table_bound (bits : Fin 32) :
    appendixTableMax bits = maxMarchDay bits + 588233 - bucketRemainder bits ∧
      maxMarchDay bits ≤ appendixTableMax bits :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendix_table_bound bits

/-- The residual grows by the per-bucket remainder. The final bucket and
    final remainder give the maximum used for the word-width proof. -/
theorem appendix_reduced_bounds (bits : Fin 32) (day : Int)
    (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    let u := day + 2147483648
    let b := u / bucketSize bits
    let t := u % bucketSize bits
    let eras := b * erasPerBucket bits
    let days := u - 146097 * eras + 131235
    u = b * bucketSize bits + t ∧ 0 ≤ b ∧ b < bucketCount bits ∧
      0 ≤ t ∧ t < bucketSize bits ∧ days = b * bucketRemainder bits + t + 131235 ∧
      131235 ≤ days ∧ days ≤ maxMarchDay bits ∧ 0 ≤ eras ∧ eras ≤ 29398 :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendix_reduced_bounds bits day lo hi

theorem appendix_max_attained (bits : Fin 32) :
    4294967295 - 146097 * (4294967295 / bucketSize bits * erasPerBucket bits) + 131235 =
      maxMarchDay bits :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendix_max_attained bits

/-- The integer family is exact even for widths whose quarter-day word wraps. -/
theorem appendix_eq_ofEpochDay (bits : Fin 32) (day : Int) :
    appendix bits day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendix_eq bits day

theorem appendixWord_eq_appendix (bits : Fin 32)
    (lower : 19 ≤ bits.val) (upper : bits.val ≤ 29) (day : Int32) :
    appendixWord bits day = appendix bits day.toInt :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendixWord_eq bits lower upper day

theorem appendixWord_eq_ofEpochDay (bits : Fin 32)
    (lower : 19 ≤ bits.val) (upper : bits.val ≤ 29) (day : Int32) :
    appendixWord bits day = CivilDate.ofEpochDay day.toInt := by
  rw [appendixWord_eq_appendix bits lower upper, appendix_eq_ofEpochDay]

theorem appendixWord_twenty (day : Int32) : appendixWord 20 day = Joffe.article2Word day := rfl

/-- The positive signed endpoint is a wrong-date witness for every other legal shift. -/
theorem appendix_outside_fails (bits : Fin 32) (outside : bits.val < 19 ∨ 29 < bits.val) :
    appendixWord bits 2147483647 ≠ CivilDate.ofEpochDay 2147483647 :=
  Proofs.Numeric.Gregorian.JoffeBuckets.appendix_outside_fails bits outside

/-- Exact classification of full signed Int32 coverage for the Appendix A word family. -/
theorem appendixWord_exact_iff (bits : Fin 32) :
    (∀ day : Int32, appendixWord bits day = CivilDate.ofEpochDay day.toInt) ↔
      19 ≤ bits.val ∧ bits.val ≤ 29 := by
  constructor
  · intro h
    by_cases covered : 19 ≤ bits.val ∧ bits.val ≤ 29
    · exact covered
    · exact False.elim (appendix_outside_fails bits (by omega) (h 2147483647))
  · rintro ⟨lower, upper⟩ day
    exact appendixWord_eq_ofEpochDay bits lower upper day

end Silmaril.Numeric.Gregorian.JoffeBuckets

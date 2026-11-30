module

public import Silmaril.Numeric.Gregorian.Easter.Defs
import Silmaril.Proofs.Numeric.Gregorian.Easter.Computus
import Silmaril.Proofs.Numeric.Gregorian.Easter.Source
import Silmaril.Proofs.Numeric.Gregorian.Easter.Narrow

/-! # Gregorian Easter correctness and source profile contracts -/

public section

namespace Silmaril.Numeric.Gregorian.Easter

/-- The corrected paschal full moon lies between March 21 and April 18. -/
theorem fullMoonOffset_bounds (year : Int) :
    -1 ≤ fullMoonOffset year ∧ fullMoonOffset year ≤ 27 :=
  Proofs.Numeric.Gregorian.Easter.fullMoonOffset_bounds year

/-- The canonical Easter offset lies between March 22 and April 25, inclusive. -/
theorem offset_bounds (year : Int) : 0 ≤ offset year ∧ offset year ≤ 34 :=
  Proofs.Numeric.Gregorian.Easter.offset_bounds year

/-- Any offset in the Easter interval yields valid Gregorian fields. -/
theorem dateOfOffset_valid (year days : Int) (lo : 0 ≤ days) (hi : days ≤ 34) :
    (dateOfOffset year days).Valid :=
  Proofs.Numeric.Gregorian.Easter.dateOfOffset_valid year days lo hi

/-- The civil observation is exactly the indicated number of days after March 22. -/
theorem dateOfOffset_toEpochDay (year days : Int) (lo : 0 ≤ days) (hi : days ≤ 34) :
    (dateOfOffset year days).toEpochDay? = some (march22 year + days) :=
  Proofs.Numeric.Gregorian.Easter.dateOfOffset_toEpochDay year days lo hi

/-- Canonical Easter is a valid date in the given astronomical year. -/
theorem date_valid (year : Int) : (date year).Valid :=
  dateOfOffset_valid year _ (offset_bounds year).1 (offset_bounds year).2

/-- The Easter day index is the civil encoding of the Easter date. -/
theorem date_toEpochDay (year : Int) : (date year).toEpochDay? = some (dayIndex year) :=
  dateOfOffset_toEpochDay year _ (offset_bounds year).1 (offset_bounds year).2

/-- Easter lies in the inclusive civil interval from March 22 to April 25. -/
theorem dayIndex_bounds (year : Int) : march22 year ≤ dayIndex year ∧
    dayIndex year ≤ march22 year + 34 := by
  have := offset_bounds year
  unfold dayIndex Silmaril.Numeric.DayIndex
  omega

/-- Easter is a Sunday in the common day index's ISO numbering. -/
theorem weekday_dayIndex (year : Int) : (dayIndex year).weekday = 7 :=
  Proofs.Numeric.Gregorian.Easter.weekday_dayIndex year

/-- The Easter offset repeats under every signed multiple of 5,700,000 years. -/
theorem offset_period (year periods : Int) :
    offset (year + 5700000 * periods) = offset year :=
  Proofs.Numeric.Gregorian.Easter.offset_period year periods

namespace Source

/-- The pinned main C++ model agrees on its entire inclusive claimed interval. -/
theorem mainOffset_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 16663835) :
    mainOffset year = offset year :=
  Proofs.Numeric.Gregorian.Easter.mainOffset_eq year lo hi

/-- The article's readable pseudocode agrees through the largest signed Int32 year. -/
theorem articleOffset_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 2147483647) :
    articleOffset year = offset year :=
  Proofs.Numeric.Gregorian.Easter.articleOffset_eq year lo hi

/-- The pinned readable C++ model agrees on its own inclusive claimed interval. -/
theorem readableOffset_eq (year : Int) (lo : -73803600 ≤ year) (hi : year ≤ 70208581) :
    readableOffset year = offset year :=
  Proofs.Numeric.Gregorian.Easter.readableOffset_eq year lo hi

/-- The pinned packed-table C++ model agrees on its inclusive claimed interval. -/
theorem narrowOffset_eq (year : Int) (lo : 1894 ≤ year) (hi : year ≤ 2199) :
    narrowOffset year = offset year :=
  Proofs.Numeric.Gregorian.Easter.narrowOffset_eq year lo hi

/-- The pinned Reingold–Dershowitz C++ comparator agrees on nonnegative years
    through the largest input for which the signed addition `year + year / 4` fits. -/
theorem comparatorOffset_eq (year : Int) (lo : 0 ≤ year) (hi : year ≤ 1717986918) :
    comparatorOffset year = offset year :=
  Proofs.Numeric.Gregorian.Easter.comparatorOffset_eq year lo hi

/-- The article and the two wide C++ profiles observe the same offset on their overlap. -/
theorem wideOffsets_agree (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 16663835) :
    mainOffset year = articleOffset year ∧ mainOffset year = readableOffset year := by
  rw [mainOffset_eq year lo hi, articleOffset_eq year lo (by omega),
    readableOffset_eq year (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- Interpreting the main C++ offset gives the canonical Gregorian civil date. -/
theorem mainDate_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 16663835) :
    dateOfOffset year (mainOffset year) = date year := by
  rw [mainOffset_eq year lo hi, date]

/-- The optional packed month/day observation agrees on the main interval. -/
theorem packedDate_eq (year : Int) (lo : -11103600 ≤ year) (hi : year ≤ 16663835) :
    packedDate year = date year :=
  Proofs.Numeric.Gregorian.Easter.packedDate_eq year lo hi

end Source
end Silmaril.Numeric.Gregorian.Easter

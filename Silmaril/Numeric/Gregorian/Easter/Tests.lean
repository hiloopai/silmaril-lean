module

import Silmaril.Numeric.Gregorian.Easter.Thms

/-! # Boundary regressions and axiom audit for Gregorian Easter -/

open Silmaril.Numeric DayIndex Gregorian Easter Easter.Source

-- The canonical civil interval is attained, and the computus uses astronomical year numbering.
example : date 1818 = ⟨1818, 3, 22⟩ ∧ date 1943 = ⟨1943, 4, 25⟩ := by decide
example : date 0 = ⟨0, 4, 9⟩ ∧ date 2026 = ⟨2026, 4, 5⟩ := by decide
example : (date 2026).toEpochDay? = some 20548 ∧ (dayIndex 2026).weekday = 7 := by
  rw [date_toEpochDay]
  decide

-- Main endpoints, with the mod-30 reciprocal carry near the upper edge.
example : mainOffset (-11103600) = 32 ∧ mainOffset 16663835 = 14 ∧
    mainOffset 16663817 = 1 := by decide
example : mainOffset (-11103601) = 29 ∧ offset (-11103601) = 13 := by decide
example : mainOffset 16663836 = 4294967294 ∧ offset 16663836 = 5 := by decide
example : packedDate 1818 = ⟨1818, 3, 22⟩ ∧ packedDate 1943 = ⟨1943, 4, 25⟩ := by decide

-- The readable variants have distinct guards. Only the C++ one uses the biased weekday reciprocal.
example : articleOffset (-11103600) = 32 ∧ articleOffset 2147483647 = 23 := by decide
example : readableOffset (-73803600) = 32 ∧ readableOffset 70208581 = 17 := by decide
example : readableOffset (-73803601) = 9 ∧ offset (-73803601) = 13 := by decide
example : readableOffset 70208582 = 1 ∧ offset 70208582 = 2 := by decide

-- All profiles agree at the ends of the narrow profile's overlap.
example : ∀ j : Fin 2,
    let year : Int := if j.val = 0 then 1894 else 2199
    mainOffset year = narrowOffset year ∧ articleOffset year = narrowOffset year ∧
      readableOffset year = narrowOffset year ∧ comparatorOffset year = narrowOffset year := by decide
example : narrowOffset 1893 = 18 ∧ offset 1893 = 11 := by decide
example : narrowOffset 2200 = 8 ∧ offset 2200 = 15 := by decide

-- The compressed C++ comparator uses truncation on negative inputs.
example : comparatorOffset (-11103600) = 0 ∧ offset (-11103600) = 32 := by decide
example : comparatorOffset 1717986918 = 19 ∧ offset 1717986918 = 19 := by decide

-- Pin the transitive axiom set of every exported theorem.

/-- info: 'Silmaril.Numeric.Gregorian.Easter.fullMoonOffset_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fullMoonOffset_bounds

/-- info: 'Silmaril.Numeric.Gregorian.Easter.offset_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offset_bounds

/-- info: 'Silmaril.Numeric.Gregorian.Easter.dateOfOffset_valid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dateOfOffset_valid

/-- info: 'Silmaril.Numeric.Gregorian.Easter.dateOfOffset_toEpochDay' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dateOfOffset_toEpochDay

/-- info: 'Silmaril.Numeric.Gregorian.Easter.date_valid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms date_valid

/-- info: 'Silmaril.Numeric.Gregorian.Easter.date_toEpochDay' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms date_toEpochDay

/-- info: 'Silmaril.Numeric.Gregorian.Easter.dayIndex_bounds' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dayIndex_bounds

/-- info: 'Silmaril.Numeric.Gregorian.Easter.weekday_dayIndex' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weekday_dayIndex

/-- info: 'Silmaril.Numeric.Gregorian.Easter.offset_period' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms offset_period

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.mainOffset_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.mainOffset_eq

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.articleOffset_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.articleOffset_eq

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.readableOffset_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.readableOffset_eq

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.narrowOffset_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.narrowOffset_eq

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.comparatorOffset_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.comparatorOffset_eq

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.wideOffsets_agree' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.wideOffsets_agree

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.mainDate_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.mainDate_eq

/-- info: 'Silmaril.Numeric.Gregorian.Easter.Source.packedDate_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Source.packedDate_eq

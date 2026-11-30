module

import Silmaril.Numeric.Gregorian.JoffeFast32.Thms
meta import Silmaril.Numeric.Gregorian.JoffeFast32.Defs
meta import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs

namespace Silmaril.Numeric.Gregorian.JoffeFast32

open DateConversionReferences (decodedEpochDayError)

private def branches : List Branch := [.other, .arm64]

private def narrowSamples : List (Int × CivilDate) :=
  [(-1062459328, ⟨-2906945, 3, 1⟩), (-1062459327, ⟨-2906945, 3, 2⟩),
    (-1, ⟨1969, 12, 31⟩), (0, ⟨1970, 1, 1⟩), (1, ⟨1970, 1, 2⟩),
    (11260484, ⟨32800, 2, 28⟩), (11260485, ⟨32800, 2, 29⟩)]

private def wideSamples : List (Int × CivilDate) :=
  [(-2147483648, ⟨-5877641, 6, 23⟩), (-2147483647, ⟨-5877641, 6, 24⟩),
    (-2147468787, ⟨-5877600, 2, 29⟩), (-2147468786, ⟨-5877600, 3, 1⟩),
    (-2147468785, ⟨-5877600, 3, 2⟩), (2147483646, ⟨5881580, 7, 10⟩),
    (2147483647, ⟨5881580, 7, 11⟩)]

#guard branches.all fun branch =>
  narrowSamples.all fun (day, date) =>
    decodeNarrow? branch day == some date && encodeCpp? date == some day

#guard branches.all fun branch =>
  (wideSamples ++ narrowSamples).all fun (day, date) =>
    decodeWide? branch day == some date && encodeCpp? date == some day

-- Signed Int32 endpoints and their outer neighbors are tested through the
-- checked interface. The inner neighbors are in wideSamples.
#guard branches.all fun branch =>
  decodeWide? branch (-2147483649) == none && decodeWide? branch 2147483648 == none

#guard branches.all fun branch =>
  decodeNarrow? branch (-1062459329) == none && decodeNarrow? branch 11260486 == none

-- Narrow endpoint neighbors distinguish an invalid result from a valid wrong
-- date. The raw lower result depends on the month adjustment branch.
example : decodeNarrow .other (-1062459329) = ⟨-2906946, 49166, 28⟩ := by decide
example : decodeNarrow .arm64 (-1062459329) = ⟨-2906945, 49154, 28⟩ := by decide
example (branch : Branch) : decodeNarrow branch 11260486 = ⟨32558, 9, 14⟩ := by
  cases branch <;> decide

#guard branches.all fun branch =>
  let lower := decodeNarrow branch (-1062459329)
  let upper := decodeNarrow branch 11260486
  !lower.valid &&
    decodedEpochDayError (some lower) (decodeWide? branch (-1062459329)) == none &&
    upper.valid &&
    decodedEpochDayError (some upper) (decodeWide? branch 11260486) == some (-88192)

-- The historical defect starts at the March boundary for this bucket. Retain
-- the old result, its corrected tuple and the signed civil error for both branches.
example (branch : Branch) : decodeWideBeforeFix branch (-2147468786) = ⟨-5877842, 9, 14⟩ := by
  cases branch <;> decide

example (branch : Branch) : decodeWide branch (-2147468786) = ⟨-5877600, 3, 1⟩ := by
  cases branch <;> decide

#guard branches.all fun branch =>
  [(-2147468787, 0), (-2147468786, -88192), (-2147468785, -88192)].all fun (day, error) =>
    decodedEpochDayError (some (decodeWideBeforeFix branch day)) (decodeWide? branch day) == some error

end Silmaril.Numeric.Gregorian.JoffeFast32

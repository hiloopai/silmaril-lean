module

import Silmaril.Numeric.Gregorian.DateConversionComparison.Thms
meta import Silmaril.Numeric.BenJoffeFastDate64.Words
meta import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs
meta import Silmaril.Numeric.Gregorian.Joffe.Defs

open Silmaril.Numeric
open Gregorian
open Gregorian.DateConversionReferences

private def checkWord (decode : Int → Option CivilDate) (profile : BenJoffeFastDate64.Profile)
    (entry : Int × CivilDate) : Bool :=
  let (day, expected) := entry
  let word := BitVec.ofInt 64 day
  let left := some (BenJoffeFastDate64.decodeWord profile word)
  let right := decode word.toInt
  decide (word.toInt = day ∧ left = some expected ∧ right = some expected ∧
    decodedEpochDayError left right = some 0)

private def boostDays : List (Int × CivilDate) :=
  [ (-208188, ⟨1400, 1, 1⟩)
  , (-1, ⟨1969, 12, 31⟩)
  , (0, ⟨1970, 1, 1⟩)
  , (11016, ⟨2000, 2, 29⟩)
  , (2932896, ⟨9999, 12, 31⟩) ]

private def neriDays : List (Int × CivilDate) :=
  [ (-12699422, ⟨-32800, 3, 1⟩)
  , (-719469, ⟨0, 2, 29⟩)
  , (-208189, ⟨1399, 12, 31⟩)
  , (2932897, ⟨10000, 1, 1⟩)
  , (1061020390, ⟨2906945, 2, 28⟩)
  , (1061020391, ⟨2906945, 3, 1⟩)
  , (1061042401, ⟨2907005, 6, 5⟩) ]

#guard boostDays.all (checkWord Boost.decodeCpp? .arm)
#guard boostDays.all (checkWord Boost.decodeCpp? .other)
#guard neriDays.all (checkWord NeriSchneider.decodeCpp? .arm)
#guard neriDays.all (checkWord NeriSchneider.decodeCpp? .other)

private def checkMath (profile : BenJoffeFastDate64.Profile) (day : Int) : Bool :=
  let left := some (BenJoffeFastDate64.decode profile day)
  let boost := some (Boost.decode day)
  let neri := some (NeriSchneider.decode day)
  decide (left = boost ∧ left = neri ∧ decodedEpochDayError left boost = some 0 ∧
    decodedEpochDayError left neri = some 0)

#guard [BenJoffeFastDate64.minDay, BenJoffeFastDate64.maxDay].all (checkMath .arm)
#guard [BenJoffeFastDate64.minDay, BenJoffeFastDate64.maxDay].all (checkMath .other)

-- The checked decoders return no candidate on the days adjacent to their guards.
#guard Boost.decodeCpp? (-208189) == none && Boost.decodeCpp? 2932897 == none
#guard NeriSchneider.decodeCpp? (-12699423) == none && NeriSchneider.decodeCpp? 1061042402 == none

-- The raw wide word model returns an invalid candidate just below its proof domain.
private def invalidWideCandidate (profile : BenJoffeFastDate64.Profile) : Bool :=
  let day := BenJoffeFastDate64.minDay - 1
  let date := BenJoffeFastDate64.decodeWord profile (BitVec.ofInt 64 day)
  decide (¬ BenJoffeFastDate64.InRange day ∧ date = ⟨-1890599303900, 2, 29⟩ ∧ ¬ date.Valid ∧
    decodedEpochDayError (some date) (some (Boost.decode day)) = none)

#guard invalidWideCandidate .arm
#guard invalidWideCandidate .other

-- Unsigned wrap at the upper adjacent input yields a different valid date.
private def wrappedWideCandidate (profile : BenJoffeFastDate64.Profile) : Bool :=
  let day := BenJoffeFastDate64.maxDay + 1
  let date := BenJoffeFastDate64.decodeWord profile (BitVec.ofInt 64 day)
  decide (¬ BenJoffeFastDate64.InRange day ∧ date = ⟨853526005011, 10, 22⟩ ∧ date.Valid ∧
    date ≠ Boost.decode day)

#guard wrappedWideCandidate .arm
#guard wrappedWideCandidate .other

-- The normalized Boost encode and the wide inverse use day zero at the Unix epoch.
#guard Boost.julianDay ⟨1970, 1, 1⟩ == 2440588
#guard Boost.encodeCpp? ⟨1970, 1, 1⟩ == some (BenJoffeFastDate64.encode ⟨1970, 1, 1⟩)
#guard NeriSchneider.encodeCpp? ⟨2906945, 2, 28⟩ ==
  some (BenJoffeFastDate64.encode ⟨2906945, 2, 28⟩)
#guard NeriSchneider.encodeCpp? ⟨2906945, 3, 1⟩ == none

private def checkArticleWord (decode : Int32 → CivilDate) (profile : BenJoffeFastDate64.Profile)
    (entry : Int32 × CivilDate) : Bool :=
  let (day, expected) := entry
  let wideDay := BitVec.ofInt 64 day.toInt
  let article := some (decode day)
  let wide := some (BenJoffeFastDate64.decodeWord profile wideDay)
  decide (wideDay.toInt = day.toInt ∧ article = some expected ∧ wide = some expected ∧
    decodedEpochDayError article wide = some 0)

private def article1Days : List (Int32 × CivilDate) :=
  [ (-12699422, ⟨-32800, 3, 1⟩)
  , (-719469, ⟨0, 2, 29⟩)
  , (1061020353, ⟨2906945, 1, 22⟩) ]

private def article2Days : List (Int32 × CivilDate) :=
  [ (-2147483648, ⟨-5877641, 6, 23⟩)
  , (2147483647, ⟨5881580, 7, 11⟩) ]

#guard article1Days.all (checkArticleWord Joffe.article1Word .arm)
#guard article1Days.all (checkArticleWord Joffe.article1Word .other)
#guard article2Days.all (checkArticleWord Joffe.article2Word .arm)
#guard article2Days.all (checkArticleWord Joffe.article2Word .other)
#guard article2Days.all (fun (day, expected) =>
  Joffe.article1 day.toInt == expected && Joffe.article2 day.toInt == expected)

-- Article 1's raw word calculation wraps immediately outside its guard.
#guard Joffe.article1Word (-12699423) == ⟨-32740, 7, 12⟩
#guard Joffe.article2Word (-12699423) == ⟨-32800, 2, 29⟩
#guard Joffe.article1Word 1061020354 == ⟨-32800, 3, 1⟩
#guard NeriSchneider.decodeCpp? 1061020354 == some ⟨2906945, 1, 23⟩
#guard Joffe.article2Word 1061020354 == ⟨2906945, 1, 23⟩

-- The shared source inverse covers the same signed endpoint days as Article 2's decoder.
#guard (Joffe.encodeWord (-5877641) 6 23).toInt == BenJoffeFastDate64.encode ⟨-5877641, 6, 23⟩
#guard (Joffe.encodeWord 5881580 7 11).toInt == BenJoffeFastDate64.encode ⟨5881580, 7, 11⟩

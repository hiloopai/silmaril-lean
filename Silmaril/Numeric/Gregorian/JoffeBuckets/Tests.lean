module

import Silmaril.Numeric.Gregorian.JoffeBuckets.Thms
meta import Silmaril.Numeric.Gregorian.JoffeBuckets.Defs

/-! Boundary fixtures for the L1 source and the Appendix A family. -/

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeBuckets

-- Both signed endpoints and their neighbors, all seven interior seams and
-- both neighbors, plus common and leap centuries. The literals come from the pinned C++20 header.
#guard ([
   ((-2147483648), ⟨-5877641, 6, 23⟩),
   ((-2147483647), ⟨-5877641, 6, 24⟩),
   ((-1610612737), ⟨-4407738, 2, 7⟩),
   ((-1610612736), ⟨-4407738, 2, 8⟩),
   ((-1610612735), ⟨-4407738, 2, 9⟩),
   ((-1073741825), ⟨-2937836, 9, 25⟩),
   ((-1073741824), ⟨-2937836, 9, 26⟩),
   ((-1073741823), ⟨-2937836, 9, 27⟩),
   ((-536870913), ⟨-1467933, 5, 14⟩),
   ((-536870912), ⟨-1467933, 5, 15⟩),
   ((-536870911), ⟨-1467933, 5, 16⟩),
   ((-1), ⟨1969, 12, 31⟩),
   (0, ⟨1970, 1, 1⟩),
   (1, ⟨1970, 1, 2⟩),
   (536870911, ⟨1471872, 8, 18⟩),
   (536870912, ⟨1471872, 8, 19⟩),
   (536870913, ⟨1471872, 8, 20⟩),
   (1073741823, ⟨2941775, 4, 6⟩),
   (1073741824, ⟨2941775, 4, 7⟩),
   (1073741825, ⟨2941775, 4, 8⟩),
   (1610612735, ⟨4411677, 11, 22⟩),
   (1610612736, ⟨4411677, 11, 23⟩),
   (1610612737, ⟨4411677, 11, 24⟩),
   (2147483646, ⟨5881580, 7, 10⟩),
   (2147483647, ⟨5881580, 7, 11⟩),
   ((-865566), ⟨-400, 2, 29⟩),
   ((-755994), ⟨-100, 2, 28⟩),
   ((-755993), ⟨-100, 3, 1⟩),
   ((-719469), ⟨0, 2, 29⟩),
   ((-719468), ⟨0, 3, 1⟩),
   ((-25509), ⟨1900, 2, 28⟩),
   ((-25508), ⟨1900, 3, 1⟩),
   (11016, ⟨2000, 2, 29⟩)] : List (Int32 × CivilDate)).all
  (fun (day, expected) =>
    l1Word day == expected && Joffe.article2Word day == expected &&
      Joffe.encodeWord (Int32.ofInt expected.year) (UInt32.ofNat expected.month)
        (UInt32.ofNat expected.day) == day)

-- The first and last interior bucket seams and both Int32 endpoints at every supported width.
#guard (List.range 11).all fun index =>
  let bits := Fin.ofNat 32 (index + 19)
  let s := bucketSize bits
  let days : List Int := [-2147483648, -2147483648 + s - 1, -2147483648 + s,
    -2147483648 + s + 1, 2147483648 - s - 1, 2147483648 - s, 2147483648 - s + 1, 2147483647]
  days.all fun day =>
    let w := Int32.ofInt day
    appendixWord bits w == Joffe.article2Word w

-- No era fits at 17. At 18, 30 and 31 the real maximum breaks the quarter-day word.
#guard erasPerBucket 17 = 0
#guard maxMarchDay 18 = 1901591379
#guard maxMarchDay 23 = 39731211
#guard maxMarchDay 29 = 537775884
#guard maxMarchDay 30 = 1074097971
#guard appendixWord 17 2147483647 = ⟨-5877641, 6, 22⟩
#guard appendixWord 18 2147483647 = ⟨2941775, 4, 6⟩
#guard appendixWord 30 2147483647 = ⟨2941775, 4, 6⟩
#guard appendixWord 31 2147483647 = ⟨1969, 12, 31⟩

-- The maximum column printed by Appendix A, from exponents 18 through 30.
#guard ([
    1902063565, 705559185, 107790361, 108787143, 110780707, 40258365, 48524815,
    46649493, 70949473, 137957655, 269928661, 538253583, 1074611233] : List Int)
  == (List.range 13).map (fun index => appendixTableMax (Fin.ofNat 32 (index + 18)))

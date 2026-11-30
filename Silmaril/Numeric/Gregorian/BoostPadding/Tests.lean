module

import Silmaril.Numeric.Gregorian.BoostPadding.Thms
meta import Silmaril.Numeric.Gregorian.BoostPadding.Defs
meta import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs

/-! C++20 replay fixtures for the forward and inverse source boundaries. -/

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BoostPadding
open Silmaril.Numeric.Gregorian.DateConversionReferences

#guard ([
    (-2472632, ⟨-4800, 3, 1⟩), (-2472631, ⟨-4800, 3, 2⟩),
    (-208188, ⟨1400, 1, 1⟩), (-25509, ⟨1900, 2, 28⟩),
    (-25508, ⟨1900, 3, 1⟩), (0, ⟨1970, 1, 1⟩), (11016, ⟨2000, 2, 29⟩),
    (2932896, ⟨9999, 12, 31⟩), (1071247142, ⟨2934945, 1, 21⟩),
    (1071247143, ⟨2934945, 1, 22⟩)] : List (Int32 × CivilDate)).all
  (fun (d, date) => decodeWord1 d == some date && decodeWord2 d == some date)

-- Both lower neighbors alias a valid date. At the first upper wrap version 1
-- produces invalid fields, while version 2 aliases the March origin.
#guard decodeWord1 (-2472633) == some ⟨-4740, 7, 12⟩
#guard decodeWord2 (-2472633) == some ⟨-4740, 7, 12⟩
#guard decodeWord1 1071247144 == some ⟨696992, 4293563715, 858993473⟩
#guard decodeWord2 1071247144 == some ⟨-4800, 3, 1⟩
#guard decodedEpochDayError (decodeWord1 1071247144) (some (CivilDate.ofEpochDay 1071247144)) == none
#guard decodedEpochDayError (decodeWord2 1071247144) (some (CivilDate.ofEpochDay 1071247144)) ==
  some (-1073719776)

-- The raw models return candidates up to the separate signed-overflow threshold.
#guard (decodeWord1 2145011015).isSome && (decodeWord2 2145011015).isSome
#guard (decodeWord1 2145011016).isNone && (decodeWord2 2145011016).isNone

-- Narrowing at either end aliases a date from the other end of the inverse's interval.
#guard ([
    ((-4800, 2, 29), 21463899), ((-4800, 3, 1), -2472632),
    ((60736, 2, 29), 21463899), ((60736, 3, 1), -2472632),
    ((1900, 2, 29), -25508)] : List ((Int32 × UInt32 × UInt32) × Int)).all
  (fun ((year, month, day), expected) =>
    encodeWord1 year month day == some expected && encodeWord2 year month day == some expected)
#guard (⟨1900, 2, 29⟩ : CivilDate).toEpochDay? == none
#guard (encodeWord1 2147478848 3 1).isNone && (encodeWord2 2147478848 3 1).isNone
#guard (encodeWord1 (-2147483648) 15 1).isNone && (encodeWord2 (-2147483648) 15 1).isNone

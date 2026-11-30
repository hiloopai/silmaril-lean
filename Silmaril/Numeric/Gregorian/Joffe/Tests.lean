module

import Silmaril.Numeric.Gregorian.Joffe.Thms
meta import Silmaril.Numeric.Gregorian.Joffe.Defs

/-! Executable regressions for the two pinned C++20 word profiles. -/

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.Joffe

-- The narrow range, its interior neighbors and the adjacent wrapping inputs.
#guard article1Word (-12699423) = ⟨-32740, 7, 12⟩
#guard article1Word (-12699422) = ⟨-32800, 3, 1⟩
#guard article1Word (-12699421) = ⟨-32800, 3, 2⟩
#guard article1Word 1061020352 = ⟨2906945, 1, 21⟩
#guard article1Word 1061020353 = ⟨2906945, 1, 22⟩
#guard article1Word 1061020354 = ⟨-32800, 3, 1⟩
#guard article1 1061020354 = ⟨2906945, 1, 23⟩

-- First and last input buckets, both inside-neighbors of the signed extrema,
-- and both sides of the first and last internal bucket boundaries.
#guard article2Word (-2147483648) = ⟨-5877641, 6, 23⟩
#guard article2Word 2147483647 = ⟨5881580, 7, 11⟩
#guard ([-2147483647, -2146435073, -2146435072, -2146435071,
    2146435071, 2146435072, 2146435073, 2147483646] : List Int32).all
  (fun day => article2Word day == CivilDate.ofEpochDay day.toInt)

-- BCE, common centuries, leap centuries, and the Unix epoch.
#guard article1Word (-865566) = ⟨-400, 2, 29⟩
#guard article1Word (-755994) = ⟨-100, 2, 28⟩
#guard article1Word (-755993) = ⟨-100, 3, 1⟩
#guard article1Word (-719529) = ⟨-1, 12, 31⟩
#guard article2Word (-719469) = ⟨0, 2, 29⟩
#guard article2Word (-719468) = ⟨0, 3, 1⟩
#guard article1Word (-25509) = ⟨1900, 2, 28⟩
#guard article1Word (-25508) = ⟨1900, 3, 1⟩
#guard article1Word (-1) = ⟨1969, 12, 31⟩
#guard article2Word 0 = ⟨1970, 1, 1⟩
#guard article2Word 11016 = ⟨2000, 2, 29⟩

-- The shared inverse uses signed input fields and crosses the UInt32 sum boundary.
#guard encodeWord (-5877641) 6 23 = -2147483648
#guard encodeWord 5881580 7 11 = 2147483647
#guard encodeWord (-32800) 3 1 = -12699422
#guard encodeWord 2906945 1 22 = 1061020353
#guard encodeWord (-400) 2 29 = -865566
#guard encodeWord 0 2 29 = -719469
#guard encodeWord 1900 3 1 = -25508
#guard encodeWord 1969 12 31 = -1
#guard encodeWord 1970 1 1 = 0
#guard encodeWord 2000 2 29 = 11016

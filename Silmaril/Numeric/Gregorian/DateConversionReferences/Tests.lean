module

import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
meta import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.DateConversionReferences

private def checkDate (encode : CivilDate → Option Int) (decode : Int → Option CivilDate)
    (entry : Int × CivilDate) : Bool :=
  let (day, date) := entry
  encode date == some day && decode day == some date && date.toEpochDay? == some day

-- Earliest and latest Boost dates, Unix epoch, common and leap centuries.
#guard ([
  (-208188, ⟨1400, 1, 1⟩),
  (-25509, ⟨1900, 2, 28⟩),
  (-25508, ⟨1900, 3, 1⟩),
  (-1, ⟨1969, 12, 31⟩),
  (0, ⟨1970, 1, 1⟩),
  (789, ⟨1972, 2, 29⟩),
  (11016, ⟨2000, 2, 29⟩),
  (11017, ⟨2000, 3, 1⟩),
  (2932896, ⟨9999, 12, 31⟩)]
  ).all (checkDate Boost.encodeCpp? Boost.decodeCpp?)
#guard Boost.julianDay ⟨1970, 1, 1⟩ == 2440588
#guard Boost.encodeCpp? ⟨1399, 12, 31⟩ == none
#guard Boost.encodeCpp? ⟨10000, 1, 1⟩ == none
#guard Boost.decodeCpp? (-208189) == none
#guard Boost.decodeCpp? 2932897 == none
#guard Boost.encodeCpp? ⟨1900, 2, 29⟩ == none
#guard Boost.encodeCpp? ⟨2100, 2, 29⟩ == none

-- The unsigned shifts and signed result conversion carry dates across year zero.
#guard ([
  (-12699422, ⟨-32800, 3, 1⟩),
  (-865566, ⟨-400, 2, 29⟩),
  (-719529, ⟨-1, 12, 31⟩),
  (-719528, ⟨0, 1, 1⟩),
  (-719469, ⟨0, 2, 29⟩),
  (-719468, ⟨0, 3, 1⟩),
  (0, ⟨1970, 1, 1⟩),
  (1061020390, ⟨2906945, 2, 28⟩)]
  ).all (checkDate NeriSchneider.encodeCpp? NeriSchneider.decodeCpp?)
#guard NeriSchneider.encodeCpp? ⟨-32800, 2, 29⟩ == none
#guard NeriSchneider.encodeCpp? ⟨-100, 2, 29⟩ == none
#guard NeriSchneider.encodeCpp? ⟨1970, 0, 1⟩ == none
#guard NeriSchneider.encodeCpp? ⟨1970, 1, 0⟩ == none
#guard NeriSchneider.encodeCpp? ⟨2906945, 3, 1⟩ == none
#guard NeriSchneider.decodeCpp? 1061020391 == some ⟨2906945, 3, 1⟩
#guard NeriSchneider.decodeCpp? (-12699423) == none
#guard NeriSchneider.decodeCpp? 1061042401 == some ⟨2907005, 6, 5⟩
#guard NeriSchneider.decodeCpp? 1061042402 == none
#guard decodedEpochDayError (Boost.decodeCpp? 11016) (NeriSchneider.decodeCpp? 11016) == some 0
#guard decodedEpochDayError (Boost.decodeCpp? (-719469)) (NeriSchneider.decodeCpp? (-719469)) == none

-- Project the pinned LLVM decoder's arithmetic to its raw date fields for
-- these epoch-day fixtures. The C++ month assertion follows this projection.
private def llvmDateFields (pack : Int → Int → Int → Int) (day : Int) : CivilDate :=
  let rev := 146097 * 4726498270 - 719469 - day
  let cen := rev * 505054698555331 / 18446744073709551616
  let jul := rev + cen - cen / 4
  let num := jul * 50504432782230121
  let year := 400 * 4726498270 - 1 - num / 18446744073709551616
  let low := num % 18446744073709551616
  let yearPart := low * 782432 / 18446744073709551616
  let bump := yearPart < 126464
  let packed := pack year (if bump then 191360 else 977792) yearPart
  let d := packed % 65536 * 8619973866219416 / 18446744073709551616
  ⟨year + (if bump then 1 else 0), (packed / 65536).toNat, (d + 1).toNat⟩

#guard llvmDateFields LLVM.packedMonthDay (-719529) == ⟨-1, 12, 30⟩
#guard decodedEpochDayError (some (llvmDateFields LLVM.packedMonthDay (-719529)))
  (NeriSchneider.decodeCpp? (-719529)) == some (-1)
#guard llvmDateFields LLVM.packedMonthDay (-719528) == ⟨0, 0, 31⟩
#guard decodedEpochDayError (some (llvmDateFields LLVM.packedMonthDay (-719528)))
  (NeriSchneider.decodeCpp? (-719528)) == none
#guard llvmDateFields LLVM.packedMonthDay (-719469) == ⟨0, 2, 28⟩
#guard llvmDateFields LLVM.packedMonthDayLowBits (-719528) == ⟨0, 1, 1⟩
#guard llvmDateFields LLVM.packedMonthDay (-719468) == ⟨0, 3, 1⟩
#guard llvmDateFields LLVM.packedMonthDay 0 == ⟨1970, 1, 1⟩

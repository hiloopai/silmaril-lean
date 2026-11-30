module

import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Thms
meta import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
meta import Silmaril.Numeric.Gregorian.Joffe.Defs
meta import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2

private def widths : List CompareWidth := [.w32, .w64]

private def boundary (p : Profile) (lo hi : CivilDate)
    (early late : CivilDate) : Bool := widths.all fun width =>
  decodeCpp? p width p.lower == some lo &&
  decodeCpp? p width p.upper == some hi &&
  decodeCpp? p width (p.lower - 1) == none &&
  decodeCpp? p width (p.upper + 1) == none &&
  decodeCpp p width (p.lower - 1) == early &&
  decodeCpp p width (p.upper + 1) == late &&
  lo == CivilDate.ofEpochDay p.lower && hi == CivilDate.ofEpochDay p.upper &&
  early.toEpochDay? == some (p.lower - 2) && late.toEpochDay? == some (p.upper + 2)

#guard boundary .a ⟨-284449, 7, 13⟩ ⟨284449, 1, 30⟩ ⟨-284449, 7, 11⟩ ⟨284449, 2, 1⟩
#guard boundary .b ⟨-1587925, 7, 5⟩ ⟨1587745, 2, 19⟩ ⟨-1587925, 7, 3⟩ ⟨1587745, 2, 21⟩
#guard boundary .c ⟨-1529309, 7, 29⟩ ⟨1529013, 1, 30⟩ ⟨-1529309, 7, 27⟩ ⟨1529013, 2, 1⟩

private def profiles : List Profile := [.a, .b, .c]

private def checkCommon (days : List Int) (reference : Int → Option CivilDate) : Bool :=
  profiles.all fun p => widths.all fun width => days.all fun day =>
    let date := CivilDate.ofEpochDay day
    reference day == some date && decodeCpp? p width day == some date && encodeCpp date == day

#guard checkCommon [-208188, -25509, -25508, -1, 0, 789, 11016, 11017, 2932896]
  DateConversionReferences.Boost.decodeCpp?
#guard checkCommon [-12699422, -865566, -719529, -719528, -719469, -719468, 0]
  DateConversionReferences.NeriSchneider.decodeCpp?

#guard encodeCpp ⟨-5877641, 6, 23⟩ == -2147483648
#guard encodeCpp ⟨5881580, 7, 11⟩ == 2147483647

-- The integer pins captured by the C++ probe also agree with exact decimal rationals.
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Internal in
#guard centuryMul == 2^49 / 146097 && yearMul == -(2^39 / 1461 + 1)

#guard profiles.all fun p =>
  p.yearPartMul == (p.monthSize * 1461 * 5) / (4 * 153) + 1 &&
  p.dayMul == (4294967296 * 153) / (5 * p.monthSize)

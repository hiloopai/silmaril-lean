module

public import Silmaril.Numeric.Gregorian.DateConversionComparison.Defs
public import Silmaril.Numeric.BenJoffeFastDate64.Thms
import Init.Data.SInt.Lemmas

public section

namespace Silmaril.Proofs.Numeric.Gregorian.DateConversionComparison

open Silmaril.Numeric
open Gregorian.DateConversionComparison
open Gregorian.DateConversionReferences

theorem article1_dayRange_of_boost {day : Int} (range : Boost.DayRange day) :
    Article1DayRange day := by
  unfold Boost.DayRange at range
  unfold Article1DayRange
  omega

theorem neri_dayRange_of_article1 {day : Int} (range : Article1DayRange day) :
    NeriSchneider.DayRange day := by
  unfold Article1DayRange at range
  unfold NeriSchneider.DayRange
  omega

theorem int32_dayRange_of_neri {day : Int} (range : NeriSchneider.DayRange day) :
    Int32DayRange day := by
  unfold NeriSchneider.DayRange at range
  unfold Int32DayRange
  omega

theorem wide_dayRange_of_int32 {day : Int} (range : Int32DayRange day) :
    BenJoffeFastDate64.InRange day := by
  unfold Int32DayRange at range
  unfold BenJoffeFastDate64.InRange BenJoffeFastDate64.minDay BenJoffeFastDate64.maxDay
  omega

theorem wide_toInt_ofInt {day : Int} (range : BenJoffeFastDate64.InRange day) :
    (BitVec.ofInt 64 day).toInt = day := by
  unfold BenJoffeFastDate64.InRange BenJoffeFastDate64.minDay BenJoffeFastDate64.maxDay at range
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem int32_toInt_ofInt {day : Int} (range : Int32DayRange day) :
    (Int32.ofInt day).toInt = day :=
  Int32.toInt_ofInt_of_le range.1 (Int.lt_of_le_of_lt range.2 (by decide))

end Silmaril.Proofs.Numeric.Gregorian.DateConversionComparison

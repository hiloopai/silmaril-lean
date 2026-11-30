module

import Silmaril.Numeric.Gregorian.JoffeJanuary.Thms
meta import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
meta import Silmaril.Numeric.Gregorian.ISODate.Defs

namespace Silmaril.Numeric.Gregorian.JoffeJanuary

private def checkLeap (year : Int) (expected : Bool) : Bool :=
  let i16 := Int16.ofInt year
  let i32 := Int32.ofInt year
  let i64 := Int64.ofInt year
  [centuryLeap year, quarterCenturyLeap year, neri16 i16, fuzzy16 i16, fuzzy32 i32,
    fuzzy64 i64, unrolled32 i32, huffner16 i16, huffnerAbs32 i32].all (· == expected)

#guard checkLeap (-32768) true
#guard checkLeap (-400) true
#guard checkLeap (-100) false
#guard checkLeap (-4) true
#guard checkLeap (-1) false
#guard checkLeap 0 true
#guard checkLeap 1900 false
#guard checkLeap 2000 true
#guard checkLeap 2100 false
#guard checkLeap 32767 false
#guard fuzzy32 (-2147483648) && huffnerAbs32 (-2147483648) && unrolled32 (-2147483648)
#guard !fuzzy32 2147483647 && !huffnerAbs32 2147483647
#guard fuzzy64 (-9223372036854775808) && !fuzzy64 9223372036854775807
#guard fuzzyUnsigned32 4294967200 && !fuzzyUnsigned32 4294967295
#guard !huffner32 102499 && huffner32 102500
#guard !huffner64 5965232499 && huffner64 5965232500

private def checkMonth (date : OrdinalDate) (expected : CivilDate) : Bool :=
  let leap := isLeapYear date.year
  decide (date.toCivil? = some expected ∧ ordinalToCivil .arm date leap = expected ∧
    ordinalToCivil .other date leap = expected ∧ prattOrdinalToCivil date leap = expected)

#guard checkMonth ⟨-100, 59⟩ ⟨-100, 2, 28⟩
#guard checkMonth ⟨-100, 60⟩ ⟨-100, 3, 1⟩
#guard checkMonth ⟨0, 1⟩ ⟨0, 1, 1⟩
#guard checkMonth ⟨0, 59⟩ ⟨0, 2, 28⟩
#guard checkMonth ⟨0, 60⟩ ⟨0, 2, 29⟩
#guard checkMonth ⟨0, 61⟩ ⟨0, 3, 1⟩
#guard checkMonth ⟨0, 366⟩ ⟨0, 12, 31⟩
#guard ((⟨1900, 366⟩ : OrdinalDate).toCivil?).isNone
#guard ((⟨2000, 0⟩ : OrdinalDate).toCivil?).isNone
#guard !(printedOrdinalToCivil .arm ⟨1900, 59⟩ false).valid
#guard !(printedOrdinalToCivil .other ⟨2000, 60⟩ true).valid

private def checkDay (day : Int32) (expected : OrdinalDate) (leap : Bool) : Bool :=
  decide (ordinalFast32 day = (expected, leap) ∧ ordinalFast64 day = (expected, leap) ∧
    timeRsOrdinal day = (expected, leap))

#guard checkDay (-865626) ⟨-401, 365⟩ false
#guard checkDay (-865625) ⟨-400, 1⟩ true
#guard checkDay (-756052) ⟨-100, 1⟩ false
#guard checkDay (-755994) ⟨-100, 59⟩ false
#guard checkDay (-755993) ⟨-100, 60⟩ false
#guard checkDay (-719529) ⟨-1, 365⟩ false
#guard checkDay (-719528) ⟨0, 1⟩ true
#guard checkDay (-719469) ⟨0, 60⟩ true
#guard checkDay (-719468) ⟨0, 61⟩ true
#guard checkDay (-719162) ⟨1, 1⟩ false
#guard checkDay (-1) ⟨1969, 365⟩ false
#guard checkDay 0 ⟨1970, 1⟩ false
#guard checkDay (-25509) ⟨1900, 59⟩ false
#guard checkDay 11016 ⟨2000, 60⟩ true
#guard checkDay 11017 ⟨2000, 61⟩ true

#guard decide (ordinalFast32 (-869850215) = (⟨-2379599, 1⟩, false))
#guard decide (ordinalFast32 869848022 = (⟨2383532, 365⟩, true))
#guard decide (ordinalFast32 (-869850216) ≠ ordinalFast64 (-869850216))
#guard decide (ordinalFast32 869848023 ≠ ordinalFast64 869848023)
#guard decide (ordinalFast64 (-2147483648) = (⟨-5877641, 174⟩, false))
#guard decide (ordinalFast64 2147483647 = (⟨5881580, 193⟩, true))
#guard decide (timeRsOrdinal (-365961968) = (⟨-1000000, 61⟩, true))
#guard decide (timeRsOrdinal 707779855 = (⟨1939805, 156⟩, false))

end Silmaril.Numeric.Gregorian.JoffeJanuary

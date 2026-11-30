module

public import Silmaril.Numeric.Gregorian.DateConversionReferences.Defs

/-! # Common observations and signed day domains for Gregorian conversions -/

@[expose] public section

namespace Silmaril.Numeric.Gregorian.DateConversionComparison

/-- Both decoders return the civil date at the same signed Unix epoch day. -/
structure DecodeAgreement (day : Int) (left right : Option CivilDate) : Prop where
  left_eq : left = some (CivilDate.ofEpochDay day)
  right_eq : right = some (CivilDate.ofEpochDay day)

/-- Article 1's proved source-width decoder interval. -/
def Article1DayRange (day : Int) : Prop := -12699422 ≤ day ∧ day ≤ 1061020353

/-- The signed input interval of Article 2 and the shared source inverse's result interval. -/
def Int32DayRange (day : Int) : Prop := -2147483648 ≤ day ∧ day ≤ 2147483647

end Silmaril.Numeric.Gregorian.DateConversionComparison

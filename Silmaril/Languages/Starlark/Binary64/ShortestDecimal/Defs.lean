module

public import Silmaril.Numeric.Ieee754.Decimal
public import Silmaril.Numeric.Ieee754.Binary64Signs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Ieee754.Binary64Signs (magnitudeBits)

/-- Nearest-even cell on the nonnegative axis, for sign-clear finite words only.
Zero has no predecessor on this axis and owns the tie with the least subnormal. -/
def magnitudeRoundtripCell (word : UInt64) : Decimal.Interval :=
  if word = 0 then ⟨0, Decimal.rational 1 / 2, true⟩ else Decimal.roundingInterval word

/-- Numeric result before any language-specific notation, retaining the sign
of zero. A positive coefficient has no trailing decimal zeros. -/
structure ShortestDecimal where
  negative : Bool
  number : Decimal.Number
  deriving DecidableEq, Repr

/-- Exact binary64 decimal selection only. Nonfinites, notation, exponent
spelling and all interpolation decisions are outside this function. -/
def shortestDecimal? (bits : UInt64) : Option ShortestDecimal :=
  let word := magnitudeBits bits
  let negative := (F64.ofBits bits).signBit
  if word.toNat > 0x7fefffffffffffff then none
  else some ⟨negative, if word = 0 then ⟨0, 0⟩ else (Decimal.shortest word).normalize⟩

end Silmaril.Languages.Starlark.Binary64

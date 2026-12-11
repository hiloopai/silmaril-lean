module

public import Silmaril.Logic.Lem.Library.Strings.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Thms

/-! # The signed display equation of both prover selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings

/-- String_extra.stringFromInt and stringFromInteger after the two
Num magnitude conversions. Neither live source body is an external. -/
def signedDecimal (i : Int) : List UInt8 :=
  if i < 0 then 45 :: decimal i.natAbs else decimal i.natAbs

end Silmaril.Logic.Lem.Library.Strings

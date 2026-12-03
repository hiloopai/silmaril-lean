module

public import Silmaril.Languages.Starlark.Binary64.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

def decimalScale : Nat := 10 ^ 6
def decimalDenominator : Nat := 2 ^ 1074

def decimalRound (magnitude : Nat) : Nat :=
  let scaled := magnitude * decimalScale
  let quotient := scaled / decimalDenominator
  let remainder := scaled % decimalDenominator
  if decimalDenominator < remainder * 2 then quotient + 1
  else if decimalDenominator = remainder * 2 ∧ quotient % 2 = 1 then quotient + 1
  else quotient

def decimalDigits (value width : Nat) : List Char :=
  let digits := Nat.toDigits 10 value
  (List.replicate (width - digits.length) '0') ++ digits

def decimalFixedText (negative : Bool) (rounded : Nat) : String :=
  let whole := rounded / decimalScale
  let fraction := rounded % decimalScale
  let sign := if negative then "-" else ""
  sign ++ String.ofList (Nat.toDigits 10 whole) ++ "." ++
    String.ofList (decimalDigits fraction 6)

/-- Pinned Go forwards F to strconv, which emits the literal %F for
finite inputs. Starlark handles the nonfinite spellings before that call. -/
def decimalFloatText (upper : Bool) (bits : UInt64) : String :=
  match decode bits with
  | .negativeInfinity => "-inf"
  | .positiveInfinity => "+inf"
  | .nan => "nan"
  | .finite units =>
    if upper then "%F" else decimalFixedText (bits.toNat ≥ 2 ^ 63) (decimalRound units.natAbs)

end Silmaril.Languages.Starlark.Binary64

module

public import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Defs
import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

/-- Only the sign, coefficient and exponent are needed by the public layout
rules. The exact rational search is a private import of this module. -/
structure GeneralDecimal where
  negative : Bool
  coefficient : Nat
  exponent : Int

@[no_expose] def generalCandidate (bits : UInt64) : Option GeneralDecimal :=
  (shortestDecimal? bits).map fun selected =>
    ⟨selected.negative, selected.number.coefficient, selected.number.exponent⟩

def generalZeros (count : Nat) : String := String.ofList (List.replicate count '0')

def generalMantissa : List Char → String
  | first :: next :: rest => String.ofList (first :: '.' :: next :: rest)
  | digits => String.ofList digits

/-- Format the selected digit sequence; `point` is the number of positions
before the decimal point in fixed notation, possibly negative. -/
def generalLayout (upper : Bool) (digits : List Char) (point : Int) : String :=
  if point ≤ -4 ∨ 6 < point then
    generalMantissa digits ++ scientificExponentText upper (point - 1)
  else if point ≤ 0 then
    "0." ++ generalZeros (-point).toNat ++ String.ofList digits
  else if point.toNat < digits.length then
    String.ofList (digits.take point.toNat) ++ "." ++ String.ofList (digits.drop point.toNat)
  else String.ofList digits ++ generalZeros (point.toNat - digits.length) ++ ".0"

def generalDecimalText (upper : Bool) (selected : GeneralDecimal) : String :=
  let sign := if selected.negative then "-" else ""
  if selected.coefficient = 0 then sign ++ "0.0"
  else
    let digits := Nat.toDigits 10 selected.coefficient
    sign ++ generalLayout upper digits ((digits.length : Int) + selected.exponent)

/-- Pinned Go's general percent layout, applied to a separately selected
exact shortest candidate. This is not the stock `str`/`repr` dispatcher. -/
def generalFloatText (upper : Bool) (bits : UInt64) : String :=
  match generalCandidate bits with
  | some selected => generalDecimalText upper selected
  | none =>
    if abs bits = 0x7ff0000000000000 then
      if 2 ^ 63 ≤ bits.toNat then "-inf" else "+inf"
    else "nan"

end Silmaril.Languages.Starlark.Binary64

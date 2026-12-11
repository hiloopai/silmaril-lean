module

public import Silmaril.Logic.Lem.Library.Numbers.Integral

/-! # Equations for the two Num_extra string conversions

These describe the ordinary definitions and are never installed as library
values. Use the scalar byte-string carrier. A total interpretation of
`failwith "integerOfChar: unexpected character"` at type integer supplies
one value, shared by all failed character matches.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Decimal

abbrev Digit (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

def ofChar (failure : Int) (c : UInt8) : Int :=
  if Digit c then (c.toNat : Int) - 48 else failure

/-- The first character carries the units in integerOfStringHelper. -/
def helper (failure : Int) (s : List UInt8) : Int :=
  s.foldr (fun c k => ofChar failure c + 10 * k) 0

def magnitude (s : List UInt8) : List UInt8 :=
  if s.head? = some 45 then s.tail else s

def signed (s : List UInt8) (n : Int) : Int :=
  if s.head? = some 45 then -n else n

/-- HOL4 strips at most one minus sign, then calls naturalOfString. -/
def hol (s : List UInt8) : Int := signed s (toNum (magnitude s))

/-- Isabelle reverses the bytes after removing the optional sign. -/
def isabelle (failure : Int) (s : List UInt8) : Int :=
  signed s (helper failure (magnitude s).reverse)

end Silmaril.Logic.Lem.Library.Numbers.Decimal

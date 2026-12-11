module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs

/-! # Equations for Num's signed powers

The ordinary recursive bodies step towards zero. At a negative exponent
they use division, so an unspecified inverse of zero matters at every step.
The formulas here describe solutions. They install no operations.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Powers
variable {α : Type} [Monoid α]

def Equation (divide : α → α → α) (f : α → Int → α) : Prop :=
  ∀ b e, f b e = if e = 0 then 1 else
    if e > 0 then f b (e - 1) * b else divide (f b (e + 1)) b

def value (inv : α → α) (b : α) (e : Int) : α :=
  if e < 0 then (inv b) ^ e.natAbs else b ^ e.natAbs

def rational (p : Profile) (z : p.choice Rat) :=
  value (Rational.divide p z 1)

end Silmaril.Logic.Lem.Library.Numbers.Powers

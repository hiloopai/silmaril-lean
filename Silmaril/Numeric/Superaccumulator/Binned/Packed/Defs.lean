module

public import Silmaril.Numeric.Superaccumulator.Binned.Defs
public import Silmaril.Numeric.Ieee754.Defs

/-! # Finite packed binary sums and dot products -/

@[expose] public section

namespace Silmaril.Numeric.Superaccumulator.Binned

open Ieee754 Ieee754.Std

variable {F : Interchange}

/-- Largest shift for a single operand. Exponent fields 0 and 1 share shift 0. -/
def lastIndex (F : Interchange) : Nat := F.expMax - 2

/-- Read the sign, exponent and trailing bits once. Restore the implicit bit
only for normals. Reject infinities and all NaNs. -/
def unpack? (x : Binary F) : Option Term :=
  let b := x.fields
  if b.exp = F.expMax then none else
    let m := if b.exp = 0 then b.frac else 2 ^ F.t + b.frac
    some ⟨b.exp - 1, if b.sign then -(m : Int) else (m : Int)⟩

def product? (x y : Binary F) : Option Term := do
  let a ← unpack? x
  let b ← unpack? y
  return a.product b

def sum? (xs : List (Binary F)) : Option Acc :=
  collect? unpack? xs

/-- Pairs avoid truncation of unequal-length lists. No packed multiplication. -/
def dot? (xs : List (Binary F × Binary F)) : Option Acc :=
  collect? (fun xy => product? xy.1 xy.2) xs

/-- Scale for sums. Dot products use its square. -/
def quantum (F : Interchange) : ℚ := 2 ^ F.fmt.qmin

def scaled (unit : ℚ) (a : Acc) : ℚ := (grid a : ℚ) * unit

/-- Reference observation through the IEEE decoder, outside the accumulation path. -/
def finiteValue? (x : Binary F) : Option ℚ :=
  match x.datum with
  | .fin s m => some (Std.signed s m)
  | _ => none

def exactProduct? (xy : Binary F × Binary F) : Option ℚ := do
  return (← finiteValue? xy.1) * (← finiteValue? xy.2)

end Silmaril.Numeric.Superaccumulator.Binned

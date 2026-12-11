module

public import Silmaril.Numeric.Expansion.Filter.Defs

/-! # Guarded nearest-even binary64 operations for geometric filters -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Filter.Packed

open Silmaril.Numeric.Ieee754

/-- Lean's binary64 model uses integer significands and exponents for the IEEE operations. -/
@[inline] def core (x : Binary64) : F64 := Binary64.equivF64 x
@[inline] def word (x : F64) : Binary64 := Binary64.equivF64.symm x

abbrev Normal (x : Binary64) : Prop := Finite x ∧ x.fields.exp ≠ 0
abbrev Zero (x : Binary64) : Prop := x.fields.exp = 0 ∧ x.fields.frac = 0

/-- Clear the sign without decoding a rational value. -/
@[inline] def magnitude (x : Binary64) : Binary64 := word (core x).abs

/-- Zero is safe only for equal operands, including opposite signed zeros. -/
def sub? (x y : Binary64) : Option Binary64 :=
  let r := word ((core x).sub (core y))
  if Normal r ∨ (Zero r ∧ (core x).equal (core y)) then some r else none

/-- In particular, reject a nonzero product that rounded all the way to zero. -/
def mul? (x y : Binary64) : Option Binary64 :=
  let r := word ((core x).mul (core y))
  if Normal r ∨ (Zero r ∧ (Zero x ∨ Zero y)) then some r else none

/-- Rounded sum of the absolute values of two packed products. -/
def sumAbs? (x y : Binary64) : Option Binary64 :=
  let r := word ((core (magnitude x)).add (core (magnitude y)))
  if Normal r then some r else none

/-- Binary64 unit roundoff. This and the following definitions are proof quantities only. -/
def u : ℚ := 2 ^ (-53 : ℤ)

/-- Relative error measured against the *rounded* value. -/
def v : ℚ := u / (1 - u)

def Close (q r : ℚ) : Prop := |q - r| ≤ v * |r|

end Silmaril.Numeric.Expansion.Filter.Packed

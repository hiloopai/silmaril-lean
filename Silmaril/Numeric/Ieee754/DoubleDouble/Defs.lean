module

public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Exact.Defs

/-! Finite double-double reference arithmetic with exact rational intermediates. -/

@[expose] public section

namespace Silmaril.Numeric.Ieee754

/-- An ordered pair of encodings. Construction alone implies neither finiteness nor normalization. -/
structure DoubleDouble where
  hi : Binary64
  lo : Binary64
  deriving DecidableEq, Repr

namespace DoubleDouble

/-- Both zeros give zero. Infinity and either class of NaN give `none`. -/
def value? (x : Binary64) : Option ℚ :=
  match x.datum with
  | .fin s m => some (Std.signed s m)
  | _ => none

def toRat? (x : DoubleDouble) : Option ℚ := do
  return (← value? x.hi) + (← value? x.lo)

def toDyadic? (x : DoubleDouble) : Option Exact.Dyadic :=
  x.toRat?.bind Exact.Dyadic.ofRat?

def toDecimal? (x : DoubleDouble) : Option Exact.Decimal :=
  x.toDyadic?.map Exact.Dyadic.toDecimal

/-- One binary64 rounding with gradual underflow. Rational zero rounds to positive zero. -/
def rn (q : ℚ) : Binary64 := (Binary.ofRatWith .nearestTiesToEven q).value

/-- The high word is the nearest-even encoding of the *represented* sum.
This resolves midpoint ties and uses the correct spacing on each side of a power of two. -/
def Normalized (x : DoubleDouble) : Prop :=
  ∃ q, x.toRat? = some q ∧ x.hi = rn q

/-- Round the exact input, then round the exact residual. Reject high-word overflow.
For a general rational, rounding the residual can move the sum to a midpoint. -/
def split? (q : ℚ) : Option DoubleDouble := do
  let hi := rn q
  let h ← value? hi
  return ⟨hi, rn (q - h)⟩

/-- Error-free reference transform on two finite binary64 inputs when the high round is finite. -/
def normalize? (x : DoubleDouble) : Option DoubleDouble := x.toRat?.bind split?

/-- Reference addition. Normalize the two rounded words to settle possible midpoint ties. -/
def add? (x y : DoubleDouble) : Option DoubleDouble := do
  let a ← x.toRat?
  let b ← y.toRat?
  let z ← split? (a + b)
  z.normalize?

end DoubleDouble
end Silmaril.Numeric.Ieee754

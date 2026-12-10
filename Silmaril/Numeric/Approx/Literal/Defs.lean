module

public import Silmaril.Numeric.Approx.Core.Defs
public import Silmaril.Numeric.Ieee754.Std.Format

/-! # Exact input to scientific literal conversion -/

@[expose] public section

namespace Silmaril.Numeric.Approx

/-- The last three arguments are Lean's `OfScientific` arguments.
The first supplies the operand sign, including for zero. -/
structure Literal where
  neg : Bool
  m : Nat
  negExp : Bool
  e : Nat
  deriving DecidableEq, Repr

namespace Literal

def exponent (l : Literal) : Int := if l.negExp then -(l.e : Int) else l.e

def magnitude (l : Literal) : ℚ := l.m * 10 ^ l.exponent

def value (l : Literal) : ℚ := Ieee754.Std.signed l.neg l.magnitude

/-- Preserve the exact input without requiring a finite precision format. -/
def exact (l : Literal) : Exact.Decimal :=
  Exact.Decimal.ofScaled (if l.neg then -(l.m : Int) else l.m) l.exponent

/-- Lean negates *after* elaborating the unsigned literal. -/
def notationValue {α : Type*} [OfScientific α] [Neg α] (l : Literal) : α :=
  let y := OfScientific.ofScientific l.m l.negExp l.e
  if l.neg then -y else y

/-- For point carriers this requires exact representation. -/
def Contains {α : Type*} [Enclosure α] (l : Literal) (x : α) : Prop :=
  Value.finite l.value ∈ enclose x

end Literal
end Silmaril.Numeric.Approx

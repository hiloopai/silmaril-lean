module

public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Defs

/-! # Lossless scalar projections and finite double-double operands -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Formats

/-- Evidence that the public checked dyadic conversion succeeds on finite data. -/
def HasDyadicValue (d : Ieee754.Std.Datum) : Prop :=
  ∀ s m, d = .fin s m → (Exact.Dyadic.ofRat? (Ieee754.Std.signed s m)).isSome

/-- Only the finite branch projects a scalar. There is no fallback for a
failed conversion and no change to the input encoding. -/
def dyadicDatum (d : Ieee754.Std.Datum) (valid : HasDyadicValue d) : General Dyadic :=
  match d, valid with
  | .nan _, _ => .nan
  | .inf s, _ => if s then ⊥ else ⊤
  | .fin s m, h =>
    .num (Extended.finite ((Exact.Dyadic.ofRat? (Ieee754.Std.signed s m)).get (h s m rfl)))

/-- Use the IEEE decimal carrier's own scalar projection for finite cohort members. -/
def decimalView {F : Ieee754.DecimalFormat} : Ieee754.Decimal F → General Exact.Decimal
  | .nan .. => .nan
  | .inf s => if s then ⊥ else ⊤
  | .finite s n h =>
    .num (Extended.finite ((Ieee754.Decimal.finite s n h).toExact?.get rfl))

/-- Arbitrary finite words. The high word need not be nearest to the sum. -/
structure FiniteDoubleDouble where
  raw : Ieee754.DoubleDouble
  valid : raw.toRat?.isSome
  deriving DecidableEq, Repr

namespace FiniteDoubleDouble

def ofRaw? (x : Ieee754.DoubleDouble) : Option FiniteDoubleDouble :=
  if h : x.toRat?.isSome then some ⟨x, h⟩ else none

def toRat (x : FiniteDoubleDouble) : ℚ := x.raw.toRat?.get x.valid

instance : RealView FiniteDoubleDouble := ⟨fun x => x.toRat⟩
instance : ExactView FiniteDoubleDouble ℚ := ⟨toRat, fun _ => rfl⟩

end FiniteDoubleDouble

/-- The input quantum changes with the decade and is clamped below the
least normal. The two nearest directions get half a quantum. -/
def decimalBudget (F : Ieee754.DecimalFormat) (mode : Ieee754.RoundingMode) (q : ℚ) : ℚ :=
  let spacing := Ieee754.Decimal.power (Ieee754.Decimal.qexp F |q|)
  match mode with
  | .nearestTiesToEven | .nearestTiesToAway => spacing / 2
  | .towardZero | .towardNegative | .towardPositive => spacing

end Silmaril.Numeric.Approx.Formats

module

public import Silmaril.Numeric.Approx.Literal.Ball.Defs
public import Silmaril.Numeric.Approx.Ball.Binary.Defs

/-! # One conversion of a signed scientific input -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Literal

open Ieee754

def binary (l : Literal) (F : Std.Interchange) (mode : RoundingMode) : Result (Binary F) :=
  Binary.ofScientificWith mode l.neg l.m l.negExp l.e

/-- Retain the preferred quantum when possible. -/
def decimal (l : Literal) (F : DecimalFormat) (mode : RoundingMode) : Result (Decimal F) :=
  Decimal.ofScientificWith mode l.neg l.m l.negExp l.e

/-- Full x87 precision with tininess after rounding. -/
def extended (l : Literal) (mode : RoundingMode) : Result X87Extended80 :=
  let out := Std.roundQ .x87Extended .afterRounding mode l.neg l.magnitude
  ⟨X87Extended80.ofFields (Std.X87.encode out.1), out.2⟩

/-- A checked Q conversion uses the signed rational before the range check. -/
def fixed? (l : Literal) (F : FixedPoint.Format) (mode : RoundingMode) :
    Option (FixedPoint.Number F) :=
  FixedPoint.Number.round? F mode l.value

/-- Half a quantum for either nearest mode, one quantum for a directed mode. -/
def radiusBound (mode : RoundingMode) (quantum : ℚ) : ℚ :=
  match mode with
  | .nearestTiesToEven | .nearestTiesToAway => quantum / 2
  | _ => quantum

/-- Store the displacement with a single outward rounding. Center policy is explicit. -/
def binaryBall? {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
    (l : Literal) (F : Std.Interchange) (c : C) : Option (Ball C (Binary F)) :=
  (Ball.mk l.value (0 : ℚ)).withBinaryRadius? F c

end Silmaril.Numeric.Approx.Literal

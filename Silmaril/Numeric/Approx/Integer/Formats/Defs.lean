module

public import Silmaril.Numeric.Approx.Integer.Defs
public import Silmaril.Numeric.Approx.Formats.Defs

/-! Integer inputs to the public conversions. Flags remain on the original results. -/

@[expose] public section

namespace Silmaril.Numeric.Approx

open Ieee754

def binaryInt (F : Std.Interchange) (m : RoundingMode) (z : ℤ) : Option (Binary F) :=
  some (Binary.ofRatWith m z).value

def decimalInt (F : DecimalFormat) (m : RoundingMode) (z : ℤ) : Option (Decimal F) :=
  some (Decimal.ofRatWith m z).value

def checkedDecimalInt (F : DecimalFormat) (z : ℤ) : Option (Decimal F) :=
  Decimal.ofRat? z

def checkedFixedInt (F : FixedPoint.Format) (z : ℤ) : Option (FixedPoint.Number F) :=
  FixedPoint.Number.ofRat? F z

/-- Magnitude of the least exact integer on a Q grid. -/
def fixedLower (F : FixedPoint.Format) : ℕ := ⌊-(F.storage.minValue : ℚ) * F.step⌋₊

/-- Greatest exact integer on a Q grid. -/
def fixedUpper (F : FixedPoint.Format) : ℕ := ⌊(F.storage.maxValue : ℚ) * F.step⌋₊

end Silmaril.Numeric.Approx

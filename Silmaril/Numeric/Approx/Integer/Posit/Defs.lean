module

public import Silmaril.Numeric.Approx.Integer.Defs
public import Silmaril.Numeric.Unum.TypeIII.Defs

/-! The two integer input policies of the 2022 posit format. -/

@[expose] public section

namespace Silmaril.Numeric.Approx

open Unum.TypeIII

/-- Reject values outside the exact image. -/
def checkedPositInt {n : ℕ} (h : 2 ≤ n) (z : ℤ) : Option (Posit n) :=
  Posit.ofRat? h z

/-- Round once by the posit decision threshold, saturating at the extremes. -/
def positInt {n : ℕ} (h : 2 ≤ n) (z : ℤ) : Option (Posit n) :=
  some (Posit.roundRat h z)

end Silmaril.Numeric.Approx

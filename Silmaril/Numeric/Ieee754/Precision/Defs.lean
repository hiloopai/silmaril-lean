module

public import Silmaril.Numeric.Ieee754.Std.Format

/-! # Nearest-even error for exact rational magnitudes -/

@[expose] public section

namespace Silmaril.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754.Std

/-- The standard magnitude rounder before the overflow check. -/
abbrev nearest (f : BinFormat) (neg : Bool) (x : ℚ) : ℚ :=
  f.grid.roundMagQ .nearestTiesToEven neg x

/-- Half the least quantum below the least normal, and unit roundoff times
the exact magnitude otherwise. The branch is determined *before* rounding. -/
def errorBound (f : BinFormat) (x : ℚ) : ℚ :=
  if x < 2 ^ f.emin then 2 ^ (f.emin - (f.prec : ℤ)) else x * 2 ^ (-(f.prec : ℤ))

end Silmaril.Numeric.Ieee754.Precision

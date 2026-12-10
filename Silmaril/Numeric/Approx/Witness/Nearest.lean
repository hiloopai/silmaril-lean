module

public import Silmaril.Numeric.Approx.Witness.IEEE
public import Silmaril.Numeric.Ieee754.Precision.Defs

/-! # Nearest-even arithmetic on erased real witnesses -/

@[expose] public section

namespace Silmaril.Numeric.Approx.ErasedWitness

open Ieee754

/-- Signed grid rounding before overflow handling. For range checks and budget evaluation
only. The operation itself keeps its own sign of zero and flags. -/
def rounded (f : Std.BinFormat) (q : ℚ) : ℚ :=
  let neg := decide (q < 0)
  Std.signed neg (Precision.nearest f neg |q|)

/-- Inputs a, b, c approximate x, y, z. The second rounding occurs at a + rounded(b*c). -/
def addMulBudget (f : Std.BinFormat) (a b c : ℚ) (z ex ey ez : ℝ) : ℝ :=
  (Precision.errorBound f |a + rounded f (b * c)| : ℝ) +
    (ex + ((Precision.errorBound f |b * c| : ℝ) + (ey * |z| + |(b : ℝ)| * ez)))

abbrev BinaryReal (F : Std.Interchange) := ErasedWitness (Binary F) ℝ

variable {F : Std.Interchange}

/-- Two nearest-even deliveries. Bind accumulates the IEEE flags from both operations. -/
def binaryAddMul (x y z : BinaryReal F) : Result (BinaryReal F) :=
  (liftResult (Binary.mulWith .nearestTiesToEven) (.mk (· * ·)) y z).bind fun p =>
    liftResult (Binary.addWith .nearestTiesToEven) (.mk (· + ·)) x p

@[simp] theorem binaryAddMul_value (x y z : BinaryReal F) :
    (binaryAddMul x y z).value = x + y * z := rfl

/-- Projection commutes with both deliveries and flag accumulation, including exceptional inputs. -/
theorem project_binaryAddMul (x y z : BinaryReal F) :
    (binaryAddMul x y z).map approx =
      (Binary.mulWith .nearestTiesToEven y.approx z.approx).bind
        (Binary.addWith .nearestTiesToEven x.approx) := rfl

end Silmaril.Numeric.Approx.ErasedWitness

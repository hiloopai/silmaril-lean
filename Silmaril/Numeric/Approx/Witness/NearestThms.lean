module

public import Silmaril.Numeric.Approx.Witness.Nearest
public import Silmaril.Numeric.Approx.Witness.IEEEThms
import Silmaril.Proofs.Numeric.Approx.Witness.Nearest

/-! End-to-end error of nonfused nearest-even arithmetic, including gradual underflow. -/

public section

namespace Silmaril.Numeric.Approx.ErasedWitness

open Ieee754
open Witness (Finite error)

variable {a b c : ℚ} {ex ey ez : ℝ} {F : Std.Interchange}

/-- From finite input certificates and two rational range checks. The second check
uses the nearest-even product. By `binaryAddMul_value` this also bounds the
flag-accumulating computation. -/
theorem error_binary_add_mul_rne {x y z : BinaryReal F}
    (hx : Finite x a x.actual.out ex) (hy : Finite y b y.actual.out ey)
    (hz : Finite z c z.actual.out ez)
    (hm : |b * c| ≤ F.fmt.maxFinite) (ha : |a + rounded F.fmt (b * c)| ≤ F.fmt.maxFinite) :
    error (x + y * z) ≤ ENNReal.ofReal (addMulBudget F.fmt a b c z.actual.out ex ey ez) :=
  Proofs.Numeric.Approx.Witness.binary_add_mul hx hy hz hm ha

/-- Both x87 reference operations succeed and keep their individual flags. RC=00
and the same supported PC are used throughout. The precision selects the range and budget. -/
theorem error_x87_add_mul_rne {x y z : X87Real} {pc : BitVec 2} {f : Std.BinFormat}
    (hc : (Witness.X87.encoding? pc).map Std.Encoding.fmt = some f)
    (hx : Finite x a x.actual.out ex) (hy : Finite y b y.actual.out ey)
    (hz : Finite z c z.actual.out ez)
    (hm : |b * c| ≤ f.maxFinite)
    (ha : |a + rounded f (b * c)| ≤ f.maxFinite) :
    ∃ p r, x87? .mul pc 0 y z = some p ∧ x87? .add pc 0 x p.value = some r ∧
      error r.value ≤ ENNReal.ofReal (addMulBudget f a b c z.actual.out ex ey ez) :=
  Proofs.Numeric.Approx.Witness.x87_add_mul hc hx hy hz hm ha

end Silmaril.Numeric.Approx.ErasedWitness

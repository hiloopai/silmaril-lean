module

public import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Proofs.Numeric.Interval.Reflection

/-! # Reflecting a directed IEEE sum through zero -/

public section

namespace Silmaril.Numeric.Interval

open Ieee754

variable {F : Std.Interchange}

theorem datum_neg (x : Binary F) : (-x).datum = x.datum.neg :=
  Proofs.Numeric.Interval.Reflection.datum_neg x

/-- Reflection commutes with delivery of a signed magnitude, including overflow. -/
theorem reflect_num (s : Bool) (m : ℚ) :
    let up := Binary.deliver F .towardPositive (.num (!s) m)
    let down := Binary.deliver F .towardNegative (.num s m)
    up.value = -down.value ∧ up.flags = down.flags :=
  Proofs.Numeric.Interval.Reflection.reflect_num s m

/-- Bit equality includes the sign of an exact zero. The five flags agree. -/
theorem reflected_add {x y : Binary F} {a b : Bool} {m n : ℚ}
    (hx : x.datum = .fin a m) (hy : y.datum = .fin b n) :
    let up := Binary.addWith .towardPositive (-x) (-y)
    let down := Binary.addWith .towardNegative x y
    up.value = -down.value ∧ up.flags = down.flags :=
  Proofs.Numeric.Interval.Reflection.reflected_add hx hy

end Silmaril.Numeric.Interval

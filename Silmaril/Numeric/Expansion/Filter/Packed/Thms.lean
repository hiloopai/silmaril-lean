module

public import Silmaril.Numeric.Expansion.Filter.Packed.Defs
import Silmaril.Proofs.Numeric.Expansion.Filter.Packed.Rounding

/-! # Backward error bounds from packed binary64 result tests -/

public section

namespace Silmaril.Numeric.Expansion.Filter.Packed

open Silmaril.Numeric.Ieee754

theorem sub_spec {x y r : Binary64} (hx : Finite x) (hy : Finite y) (h : sub? x y = some r) :
    Finite r ∧ Close (value x - value y) (value r) :=
  Proofs.Numeric.Expansion.Filter.Packed.sub_spec hx hy h

theorem mul_spec {x y r : Binary64} (hx : Finite x) (hy : Finite y) (h : mul? x y = some r) :
    Finite r ∧ Close (value x * value y) (value r) :=
  Proofs.Numeric.Expansion.Filter.Packed.mul_spec hx hy h

theorem sumAbs_spec {x y r : Binary64} (hx : Finite x) (hy : Finite y) (h : sumAbs? x y = some r) :
    Finite r ∧ Close (|value x| + |value y|) (value r) :=
  Proofs.Numeric.Expansion.Filter.Packed.sumAbs_spec hx hy h

theorem compare_magnitude {t c : Binary64} (ht : Finite t) (hc : Finite c) :
    (core t).lessThan (core (magnitude c)) = true ↔ value t < |value c| :=
  Proofs.Numeric.Expansion.Filter.Packed.compare_magnitude ht hc

theorem signed_value {x : Binary64} (hx : Finite x) :
    value x = if x.fields.sign then -|value x| else |value x| :=
  Proofs.Numeric.Expansion.Filter.Packed.signed_value hx

end Silmaril.Numeric.Expansion.Filter.Packed

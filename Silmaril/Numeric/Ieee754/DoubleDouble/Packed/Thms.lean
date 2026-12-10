module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Packed.Defs
public import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Thms
import Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Packed.Normalize

/-! FastTwoSum eligibility and bitwise agreement with both normalization APIs. -/

public section

namespace Silmaril.Numeric.Ieee754.DoubleDouble.Packed

/-- The guard needs neither an exponent restriction nor a subtraction range check. -/
theorem tryNormalize_iff (x : DoubleDouble) :
    (∃ z, tryNormalize? x = some z) ↔ ∃ a b h, value? x.hi = some a ∧
      value? x.lo = some b ∧ |b| ≤ |a| ∧ value? (x.hi + x.lo) = some h :=
  Proofs.Numeric.Ieee754.DoubleDouble.Packed.tryNormalize_iff x

/-- An input-only sufficient range. The actual guard can accept sums just above this limit. -/
theorem tryNormalize_of_le {x : DoubleDouble} {a b : ℚ} (ha : value? x.hi = some a)
    (hb : value? x.lo = some b) (ho : |b| ≤ |a|) (hm : |a + b| ≤ Std.Interchange.binary64.fmt.maxFinite) :
    ∃ z, tryNormalize? x = some z ∧ x.normalize? = some z :=
  Proofs.Numeric.Ieee754.DoubleDouble.Packed.tryNormalize_of_le ha hb ho hm

/-- The packed path alone produces the same two encodings as reference normalization. -/
theorem tryNormalize_spec {x z : DoubleDouble} (hz : tryNormalize? x = some z) :
    x.normalize? = some z :=
  Proofs.Numeric.Ieee754.DoubleDouble.Packed.tryNormalize_spec hz

/-- Full result equality includes rejection and the five final flags of the checked
reference. There is no claim about flags raised by the individual packed operations. -/
theorem normalize_eq (x : DoubleDouble) :
    normalize x = x.toRat?.elim Checked.invalid Checked.ofRat :=
  Proofs.Numeric.Ieee754.DoubleDouble.Packed.normalize_eq x

/-- Erasing status gives the original reference API, including on failure. -/
theorem normalize_value (x : DoubleDouble) : (normalize x).value = x.normalize? :=
  Proofs.Numeric.Ieee754.DoubleDouble.Packed.normalize_value x

theorem normalize_spec {x z : DoubleDouble} (hz : (normalize x).value = some z) :
    z.toRat? = x.toRat? ∧ z.Normalized ∧ (normalize x).flags = Flags.empty :=
  Proofs.Numeric.Ieee754.DoubleDouble.Packed.normalize_spec hz

end Silmaril.Numeric.Ieee754.DoubleDouble.Packed

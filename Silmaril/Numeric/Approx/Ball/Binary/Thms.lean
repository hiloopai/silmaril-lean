module

public import Silmaril.Numeric.Approx.Ball.Binary.Defs
public import Silmaril.Numeric.Approx.Ball.Thms
import Silmaril.Proofs.Numeric.Approx.Ball.Binary.Storage

/-! # Certified outward rounding of binary radii -/

public section

namespace Silmaril.Numeric.Approx.Ball

open Silmaril.Numeric.Ieee754

variable {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
variable {F : Std.Interchange} {src : Ball ℚ ℚ} {c : C} {dst : Ball C (Binary F)}

/-- The rounded radius represents a finite upper bound, independently of the center space. -/
theorem binaryRadius_outward {r : ℚ} (h0 : 0 ≤ r) (hm : r ≤ F.fmt.maxFinite) :
    ∃ u : ℚ, toValue (Binary.ofRatWith (F := F) .towardPositive r).value = Value.finite u ∧
      r ≤ u :=
  Proofs.Numeric.Approx.Ball.binaryRadius_outward h0 hm

/-- Characterize successful storage, including the exact encoded output. -/
theorem withBinaryRadius?_eq_some_iff :
    src.withBinaryRadius? F c = some dst ↔ ∃ q : ℚ,
      toGeneralExact (κ := ℚ) c = .num (Extended.finite q) ∧ 0 ≤ src.radius ∧
      src.radius + |src.center - q| ≤ F.fmt.maxFinite ∧
      dst = ⟨c, (Binary.ofRatWith .towardPositive (src.radius + |src.center - q|)).value⟩ :=
  Proofs.Numeric.Approx.Ball.withBinaryRadius?_eq_some_iff

/-- The stored fields can always be read back for the next arithmetic step. -/
theorem withBinaryRadius?_readback (h : src.withBinaryRadius? F c = some dst) :
    ∃ b : Ball ℚ ℚ, dst.toRat? = some b ∧ src.radius + |src.center - b.center| ≤ b.radius :=
  Proofs.Numeric.Approx.Ball.withBinaryRadius?_readback h

/-- Every observation in the exact input ball survives successful storage. -/
theorem enclose_subset_withBinaryRadius? (h : src.withBinaryRadius? F c = some dst) :
    enclose src ⊆ enclose dst :=
  Proofs.Numeric.Approx.Ball.enclose_subset_withBinaryRadius? h

end Silmaril.Numeric.Approx.Ball

module

public import Silmaril.Machine.VectorMath.Lanes.Thms
public import Silmaril.Numeric.Approx.Ball.Binary.Thms

/-! # Transfer of checked FMA enclosures to vector lanes -/

public section
namespace Silmaril.Machine.VectorMath
open Numeric Numeric.Ieee754 Numeric.Approx

/-- Reuse an outward-rounded certificate at a scalar FMA center for a
matching output lane. No assumption on equality of exception flags.
The exact input balls may have different centers from the FP operands. -/
theorem FP.fma_enclosure {F R : Std.Interchange} {n : Nat} (r : FP.Output F n)
    (i : Fin n) (m : RoundingMode) (x y z : Binary F)
    (lane : (r i).value = (Binary.fmaWith m x y z).value)
    {a b c : Ball ℚ ℚ} {dst : Ball (Binary F) (Binary R)}
    (ok : ((a.mulRat b).addRat c).withBinaryRadius? R (Binary.fmaWith m x y z).value = some dst)
    {u v w : ℝ} (hu : Value.finite u ∈ enclose a) (hv : Value.finite v ∈ enclose b)
    (hw : Value.finite w ∈ enclose c) :
    dst.center = (r i).value ∧ Value.finite (u * v + w) ∈ enclose dst := by
  obtain ⟨_, _, _, _, rfl⟩ := Ball.withBinaryRadius?_eq_some_iff.mp ok
  exact ⟨lane.symm, Ball.enclose_subset_withBinaryRadius? ok (Ball.addRat_mem (Ball.mulRat_mem hu hv) hw)⟩

end Silmaril.Machine.VectorMath

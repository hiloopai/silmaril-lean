module

public import Silmaril.Machine.VectorMath.Integer.Defs

public section
namespace Silmaril.Proofs.Machine.VectorMath
open Silmaril.Machine.VectorMath

theorem unsignedSatAdd_value {w : Nat} (x y : BitVec w) :
    (unsignedSatAdd x y).toNat = min (x.toNat + y.toNat) (2^w - 1) := by
  unfold unsignedSatAdd
  split
  · rename_i h
    rw [BitVec.toNat_allOnes]
    simp only [BitVec.uaddOverflow, decide_eq_true_eq] at h
    omega
  · rename_i h
    rw [BitVec.toNat_add_of_not_uaddOverflow h]
    simp only [BitVec.uaddOverflow, decide_eq_true_eq] at h
    omega

theorem half_lt {w : Nat} (mode : Rvv.Vxrm) (x y : BitVec w) :
    mode.half (x.toNat + y.toNat) < 2^w := by
  have hx := x.isLt
  have hy := y.isLt
  cases mode <;> simp only [Rvv.Vxrm.half] <;> split <;> omega

end Silmaril.Proofs.Machine.VectorMath

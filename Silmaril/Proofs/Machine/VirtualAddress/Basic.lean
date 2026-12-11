module

public import Silmaril.Machine.VirtualAddress.Defs

public section

namespace Silmaril.Machine.VirtualAddress.Proofs

theorem canonical_iff_signExtend (w : Width) (r : UInt64) :
    Canonical w r ↔ (r.toBitVec.setWidth w.bits).signExtend 64 = r.toBitVec := by
  have h := r.toBitVec.isLt
  simp only [Canonical, InRange, Width.halfSize, UInt64.toNat,
    ← BitVec.toNat_inj, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
    BitVec.toNat_setWidth, decide_eq_true_eq]
  split <;> cases w <;> simp only [Width.bits, Nat.reduceSub, Nat.reducePow] at * <;> omega

end Silmaril.Machine.VirtualAddress.Proofs

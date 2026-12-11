module

public import Silmaril.Machine.VectorMath.Integer.Defs
public import Silmaril.Machine.VectorMath.RVV.Thms
import Silmaril.Proofs.Machine.VectorMath.Integer.Bounds

public section
namespace Silmaril.Machine.VectorMath

theorem unsignedSatAdd_value {w : Nat} (x y : BitVec w) :
    (unsignedSatAdd x y).toNat = min (x.toNat + y.toNat) (2^w - 1) :=
  Proofs.Machine.VectorMath.unsignedSatAdd_value x y

theorem Neon.qcAfterUqadd_iff {e : Element} (qc : Bool) (x y : Neon.Data e) :
    Neon.qcAfterUqadd qc x y = true ↔
      qc = true ∨ ∃ i, 2^e.bits ≤ (x i).toNat + (y i).toNat := by
  simp [Neon.qcAfterUqadd, BitVec.uaddOverflow]

theorem Sve.mla_lane {s : Sve.Shape} (pg : Sve.Pred s) (acc x y : Sve.Data s)
    (i : Fin s.lanes) : Sve.mla pg acc x y i = acc i + (if pg i then x i * y i else 0) := by
  cases h : pg i <;> simp [Sve.mla, Sve.select, Numeric.Vec.select, Numeric.Vec.zipWith3, h]

namespace Rvv
variable {s : Shape} (c : Control s) (ones : Mask s) (old x y : Data s)

theorem vxsatAfterVsaddu_iff (vxsat : Bool) :
    vxsatAfterVsaddu c vxsat x y = true ↔ vxsat = true ∨
      ∃ i, c.active i = true ∧ 2^s.sew.bits ≤ (x i).toNat + (y i).toNat := by
  simp [vxsatAfterVsaddu, BitVec.uaddOverflow]

theorem vsaddu_active (i : Fin s.vlmax) (h : c.active i = true) :
    (vsaddu c ones old x y i).toNat = min ((x i).toNat + (y i).toNat) (2^s.sew.bits - 1) := by
  simpa [vsaddu, write, Numeric.Vec.zipWith, h] using unsignedSatAdd_value (x i) (y i)

theorem vmacc_full (hv : c.vl.val = s.vlmax) (hm : ∀ i, c.enabled i = true) :
    vmacc c ones old x y = fun i => old i + x i * y i :=
  data_full c ((write_range c _ _ _).mp ⟨ones, rfl⟩) hv hm

theorem Vxrm.tie_parity (n : Nat) (tie : n % 2 = 1) :
    Vxrm.rne.half n % 2 = 0 ∧ Vxrm.rod.half n % 2 = 1 := by
  simp [Vxrm.half, tie]; omega

theorem Vxrm.half_lt {w : Nat} (mode : Vxrm) (a b : BitVec w) :
    mode.half (a.toNat + b.toNat) < 2^w :=
  Proofs.Machine.VectorMath.half_lt mode a b

theorem vaaddu_active (mode : Vxrm) (i : Fin s.vlmax) (h : c.active i = true) :
    (vaaddu c ones mode old x y i).toNat = mode.half ((x i).toNat + (y i).toNat) := by
  simp [vaaddu, write, h, Nat.mod_eq_of_lt (mode.half_lt (x i) (y i))]

end Rvv
end Silmaril.Machine.VectorMath

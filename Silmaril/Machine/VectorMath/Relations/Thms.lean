module

public import Silmaril.Machine.VectorMath.Relations.Defs
public import Silmaril.Machine.VectorMath.FP.Thms
public import Silmaril.X86.Datatype.Vec.Defs
import Silmaril.X86.Datatype.Vec.Thms
import Silmaril.Proofs.Machine.VectorMath.Relations.Packed

public section
namespace Silmaril.Machine.VectorMath.Relations
open Numeric Numeric.Ieee754

namespace Packed
variable {F : Std.Interchange} {n : Nat} (p : Packed F n) (m : FP.ArmMode)

/-- The count witness transports each logical input to its low-lane-first slot. -/
theorem read_packVec (x : FP.Values F n) :
    p.read (p.layout.lanes.packVec Binary.bits (Vec.gather (Fin.cast p.count.symm) x)) = x := by
  funext i
  simp [read, Vec.gather, X86.Intrinsics.FP.read, X86.Datatype.Packed.get_packVec]

/-- Includes all five IEEE flags. Inactive NaNs need no qualification. -/
theorem observed_lane (h : p.NonNaN m) (i : Fin n) :
    p.observed m i = if p.active i then p.vector.riscv m.val i else Result.pure (p.off i) :=
  Proofs.Machine.VectorMath.Relations.observed_lane p m h i

/-- Value agreement does not require matching tininess conventions. -/
theorem arm_active_value (h : p.NonNaN m) (i : Fin n) (a : p.active i = true) :
    (p.observed m i).value = (p.vector.arm m i).value := by
  rw [p.observed_lane m h, ite_eq_left a, p.vector.arm_value]

theorem arm_active (h : p.NonNaN m) (u : p.SameUnderflow m) (i : Fin n)
    (a : p.active i = true) : p.observed m i = p.vector.arm m i := by
  rw [p.observed_lane m h, ite_eq_left a]
  exact ((p.vector.arm_eq_iff m i).mpr (u i a)).symm

end Packed

theorem neon_eq {e : Element} (f : FP.Format e) (p : Packed f.ieee (Neon.lanes e))
    (m : FP.ArmMode) (a : ∀ i, p.active i = true) (h : p.NonNaN m) (u : p.SameUnderflow m) :
    Neon.fp f m p.vector = p.observed m :=
  funext fun i => (p.arm_active m h u i (a i)).symm

theorem sve_eq {s : Sve.Shape} (f : FP.Format s.element) (p : Packed f.ieee s.lanes)
    (m : FP.ArmMode) (h : p.NonNaN m) (u : p.SameUnderflow m) :
    Sve.fp f m p.active p.off p.vector = p.observed m := by
  funext i; cases a : p.active i
  · simp [Sve.fp_lane, p.observed_lane m h, a]
  · simp [Sve.fp_lane, a, p.arm_active m h u i a]

theorem sve_eq_iff {s : Sve.Shape} (f : FP.Format s.element) (p : Packed f.ieee s.lanes)
    (m : FP.ArmMode) (h : p.NonNaN m) :
    Sve.fp f m p.active p.off p.vector = p.observed m ↔ p.SameUnderflow m := by
  refine ⟨fun eq i a => (p.vector.arm_eq_iff m i).mp ?_, sve_eq f p m h⟩
  simpa [Sve.fp_lane, a, p.observed_lane m h] using congrFun eq i

/-- The compared mask includes the VL cutoff. The inactive condition covers
both undisturbed and agnostic choices, including tails and VL = 0. -/
theorem rvv_eq {s : Rvv.Shape} (f : FP.Format s.sew) (p : Packed f.ieee s.vlmax)
    (m : FP.ArmMode) (c : Rvv.Control s) (ones : Rvv.Mask s) (old : FP.Values f.ieee s.vlmax)
    (h : p.NonNaN m) (active : c.active = p.active)
    (off : ∀ i, p.active i = false →
      (if c.inactive i = .agnostic ∧ ones i then ⟨BitVec.allOnes _⟩ else old i) = p.off i) :
    Rvv.fp f m.val c ones old p.vector = p.observed m := by
  funext i; cases a : p.active i
  · simp only [Rvv.fp_lane, p.observed_lane m h, active, a, Bool.false_eq_true,
      ↓reduceIte, off i a]
  · simp [Rvv.fp_lane, p.observed_lane m h, active, a]

end Silmaril.Machine.VectorMath.Relations

module

public import Silmaril.Machine.VectorMath.FP.Defs
public import Silmaril.Machine.VectorMath.RVV.Thms
public import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Vec.IEEE.Thms

public section
namespace Silmaril.Machine.VectorMath
open Numeric Numeric.Ieee754

namespace FP
variable {F : Std.Interchange} {n : Nat}

theorem Format.width {e : Element} (f : Format e) : f.ieee.w + f.ieee.t + 1 = e.bits := by
  cases f <;> rfl

theorem raised_iff (r : Output F n) (e : Exception) :
    (raised r).contains e = true ↔ ∃ i, (r i).flags.contains e = true := by
  simp [raised]

/-- Tininess changes only the underflow flag, including for inexact results. -/
theorem armDeliver_update (mode : ArmMode) (x : Std.Exact ℚ) :
    armDeliver F mode x =
      { Binary.deliver F mode.val x with
        flags.underflow := (armDeliver F mode x).flags.underflow } := by
  cases x <;> rfl

/-- Portable kernels give exactly the scalar delivery, including encoding and flags. -/
theorem Op.riscv_eq_deliver (op : Op F n) (m : RoundingMode) :
    op.riscv m = Vec.map (Binary.deliver F m) (op.outcome m) := by
  cases op <;> rfl

theorem Op.arm_value (op : Op F n) (m : ArmMode) (i : Fin n) :
    (op.arm m i).value = (op.riscv m.val i).value := by
  rw [op.riscv_eq_deliver]
  have eq := congrArg Result.value (armDeliver_update (F := F) m (op.outcome m.val i))
  exact eq

theorem Op.arm_eq_iff (op : Op F n) (m : ArmMode) (i : Fin n) :
    op.arm m i = op.riscv m.val i ↔
      (op.arm m i).flags.underflow = (op.riscv m.val i).flags.underflow := by
  rw [op.riscv_eq_deliver]; refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact (armDeliver_update m _).trans (congrArg (fun b =>
    { Binary.deliver F m.val (op.outcome m.val i) with flags.underflow := b }) h)

end FP

theorem Sve.fp_lane {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode)
    (pg : Sve.Pred s) (off : FP.Values f.ieee s.lanes) (op : FP.Op f.ieee s.lanes)
    (i : Fin s.lanes) :
    Sve.fp f m pg off op i = if pg i then op.arm m i else Result.pure (off i) :=
  Vec.IEEE.masked_apply _ _ _ _

theorem Sve.fp_raised {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode)
    (pg : Sve.Pred s) (off : FP.Values f.ieee s.lanes) (op : FP.Op f.ieee s.lanes)
    (e : Exception) :
    (FP.raised (Sve.fp f m pg off op)).contains e = true ↔
      ∃ i, pg i = true ∧ (op.arm m i).flags.contains e = true := by
  rw [FP.raised_iff]; apply exists_congr; intro i
  cases h : pg i <;> simp [Sve.fp_lane, Result.pure, h]

namespace Rvv
variable {s : Shape} (f : FP.Format s.sew) (m : RoundingMode) (c : Control s)
  (ones : Mask s) (old : FP.Values f.ieee s.vlmax) (op : FP.Op f.ieee s.vlmax)

/-- Complete result, with the agnostic choice applying only to inactive data. -/
theorem fp_lane (i : Fin s.vlmax) :
    fp f m c ones old op i = if c.active i then op.riscv m i else
      Result.pure (if c.inactive i = .agnostic ∧ ones i then ⟨BitVec.allOnes _⟩ else old i) :=
  Vec.IEEE.masked_apply _ _ _ _

theorem fp_zero (hz : c.vl.val = 0) :
    fp f m c ones old op = Vec.map Result.pure old := by
  funext i
  simp [fp_lane, Control.active, Control.inactive, hz, Vec.map]

theorem fp_raised (e : Exception) :
    (FP.raised (fp f m c ones old op)).contains e = true ↔
      ∃ i, c.active i = true ∧ (op.riscv m i).flags.contains e = true := by
  rw [FP.raised_iff]; apply exists_congr; intro i
  cases h : c.active i <;> simp [fp_lane, Result.pure, h]

/-- The flag union uses only active scalar deliveries, independently of
the inactive destination and the agnostic choices. -/
theorem fp_raised_deliver :
    FP.raised (fp f m c ones old op) = Flags.ofFunction (fun e =>
      (List.finRange s.vlmax).any fun i =>
        c.active i && (Binary.deliver f.ieee m (op.outcome m i)).flags.contains e) := by
  apply Flags.ext; intro e
  apply Bool.eq_iff_iff.mpr
  simp [fp_raised, op.riscv_eq_deliver, Vec.map]

theorem fp_write :
    (fun i => (fp f m c ones old op i).value.bits.setWidth s.sew.bits) =
      write c ones (fun i => (old i).bits.setWidth _) (fun i => (op.riscv m i).value.bits.setWidth _) := by
  funext i
  rw [fp_lane]; unfold write; split <;> simp only [Result.pure]
  split <;> simp; rw [f.width, BitVec.setWidth_eq]

theorem fp_fma_active (x y : FP.Values f.ieee s.vlmax) (i : Fin s.vlmax)
    (h : c.active i = true) :
    let r := fp f m c ones old (.fma x y old) i
    (r.value.fields, r.flags) =
      Std.Isa.riscv.fma f.ieee.encoding m (x i).fields (y i).fields (old i).fields := by
  simp only [fp_lane, h, ↓reduceIte]
  exact Binary.fmaWith_riscv m _ _ _

end Rvv
end Silmaril.Machine.VectorMath

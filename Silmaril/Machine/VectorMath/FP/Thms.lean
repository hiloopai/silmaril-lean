module

public import Silmaril.Machine.VectorMath.FP.Defs
public import Silmaril.Machine.VectorMath.RVV.Thms
public import Silmaril.Numeric.Ieee754.Thms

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

theorem Op.arm_value (op : Op F n) (m : ArmMode) (i : Fin n) :
    (op.arm m i).value = (op.riscv m.val i).value := by
  have eq := congrArg Result.value (armDeliver_update (F := F) m (op.outcome m.val i))
  exact eq

theorem Op.arm_eq_iff (op : Op F n) (m : ArmMode) (i : Fin n) :
    op.arm m i = op.riscv m.val i ↔
      (op.arm m i).flags.underflow = (op.riscv m.val i).flags.underflow := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact (armDeliver_update m _).trans (congrArg (fun b =>
    { op.riscv m.val i with flags.underflow := b }) h)

end FP

theorem Sve.fp_raised {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode)
    (pg : Sve.Pred s) (off : FP.Values f.ieee s.lanes) (op : FP.Op f.ieee s.lanes)
    (e : Exception) :
    (FP.raised (Sve.fp f m pg off op)).contains e = true ↔
      ∃ i, pg i = true ∧ (op.arm m i).flags.contains e = true := by
  rw [FP.raised_iff]; apply exists_congr; intro i
  cases h : pg i <;> simp [Sve.fp, Vec.select, Vec.map, Result.pure, h]

namespace Rvv
variable {s : Shape} (f : FP.Format s.sew) (m : RoundingMode) (c : Control s)
  (ones : Mask s) (old : FP.Values f.ieee s.vlmax) (op : FP.Op f.ieee s.vlmax)

theorem fp_raised (e : Exception) :
    (FP.raised (fp f m c ones old op)).contains e = true ↔
      ∃ i, c.active i = true ∧ (op.riscv m i).flags.contains e = true := by
  rw [FP.raised_iff]; apply exists_congr; intro i
  cases h : c.active i <;> simp [fp, Vec.select, Result.pure, h]

theorem fp_write :
    (fun i => (fp f m c ones old op i).value.bits.setWidth s.sew.bits) =
      write c ones (fun i => (old i).bits.setWidth _) (fun i => (op.riscv m i).value.bits.setWidth _) := by
  funext i
  unfold fp Vec.select write; split <;> simp only [Result.pure]
  split <;> simp; rw [f.width, BitVec.setWidth_eq]

theorem fp_fma_active (x y : FP.Values f.ieee s.vlmax) (i : Fin s.vlmax)
    (h : c.active i = true) :
    let r := fp f m c ones old (.fma x y old) i
    (r.value.fields, r.flags) =
      Std.Isa.riscv.fma f.ieee.encoding m (x i).fields (y i).fields (old i).fields := by
  simp only [fp, Vec.select, h, ↓reduceIte]
  exact Binary.fmaWith_riscv m _ _ _

end Rvv
end Silmaril.Machine.VectorMath

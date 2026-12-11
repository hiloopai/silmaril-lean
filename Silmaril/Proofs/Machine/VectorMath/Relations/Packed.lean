module

public import Silmaril.Machine.VectorMath.Relations.Defs
import Silmaril.X86.Intrinsics.FP.Thms

public section
namespace Silmaril.Proofs.Machine.VectorMath.Relations
open Silmaril.Machine.VectorMath Silmaril.Machine.VectorMath.Relations Numeric Numeric.Ieee754

variable {F : Std.Interchange} {n : Nat}

private theorem eval (op : Arithmetic) (x y : FP.Values F n) (m : FP.ArmMode) (i : Fin n)
    (h : (Std.deliverQ F.fmt .afterRounding m.val
      ((op.vector x y).outcome m.val i)).1.isNaN = false) :
    op.x86.eval m.val (x i) (y i) = (op.vector x y).riscv m.val i := by
  cases op <;> exact X86.Intrinsics.FP.ofOutcome_runOp m.val [(x i).fields, (y i).fields] _ h

theorem observed_lane (p : Packed F n) (m : FP.ArmMode) (h : p.NonNaN m) (i : Fin n) :
    p.observed m i = if p.active i then p.vector.riscv m.val i else Result.pure (p.off i) := by
  simp only [Packed.observed, Packed.read, Vec.gather, X86.Intrinsics.FP.arith,
    X86.Intrinsics.FP.read_run, X86.Intrinsics.FP.flags_run]
  by_cases a : p.active i = true
  · rw [ite_eq_left a]
    rw [p.layout.lane_active .packed p.x p.old p.mask _ _ (Fin.cast p.count i) rfl a]
    exact eval p.op (p.read p.x) (p.read p.y) m i (h i a)
  · rw [ite_eq_right a]
    rw [p.layout.lane_inactive .packed p.x p.old p.mask _ _ (Fin.cast p.count i) rfl (Bool.eq_false_iff.mpr a)]
    rfl

end Silmaril.Proofs.Machine.VectorMath.Relations

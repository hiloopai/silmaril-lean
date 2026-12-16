module

public import Silmaril.SSA.GimpleRTL.Defs

public section
namespace Silmaril.Proofs.SSA.GimpleRTL
open Silmaril.SSA.Selection Silmaril.SSA.GimpleRTL

private theorem shift_mul_two (x : Word) : x <<< 1 = x * 2 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

theorem step_expand (a : Assign) (s : Regs) : a.expand.step s = a.step s := by
  cases a with
  | copy | plus => rfl
  | mult d x y =>
    by_cases h : y = .imm ⟨2⟩ <;>
      simp only [Assign.expand, ↓reduceIte, h, SetSI.step, Assign.step, Rtx.eval,
        Operand.read, shift_mul_two]

theorem reads_expand (a : Assign) : a.expand.rhs.reads = a.reads := by
  cases a with
  | copy | plus => rfl
  | mult d x y =>
    by_cases h : y = .imm ⟨2⟩ <;>
      simp only [Assign.expand, ↓reduceIte, h, Assign.reads, Rtx.reads,
        Operand.reads, List.append_nil]

end Silmaril.Proofs.SSA.GimpleRTL

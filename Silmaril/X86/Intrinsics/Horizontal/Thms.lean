module

public import Silmaril.X86.Intrinsics.Horizontal.Defs
public import Silmaril.X86.Intrinsics.Permute.Thms

public section

namespace Silmaril.X86.Intrinsics

open Numeric.Ieee754

theorem pairSource_block (per j : Nat) (h : per = 2 ∨ per = 4 ∨ per = 8) :
    (pairSource per j).2 / per = j / per ∧
      ((pairSource per j).2 + 1) / per = j / per := by
  rcases h with rfl | rfl | rfl <;> simp only [pairSource] <;> omega

namespace FP

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F) (rc : RoundingMode)
  (x y : BitVec bits) (i : p.Index)

theorem read_horizontal (sub : Bool) :
    p.read (p.horizontal sub rc x y).value i =
      let pair := pairSource (128 / (F.w + F.t + 1)) i.val
      let source := if pair.1 then x else y
      ((if sub then Op.sub else Op.add).eval rc
        (p.pick source pair.2) (p.pick source (pair.2 + 1))).value :=
  p.read_pack _ i

theorem sumPair_flags (a b : Result (Binary F)) (e : Exception) :
    (sumPair rc a b).flags.contains e = true ↔
      a.flags.contains e = true ∨ b.flags.contains e = true ∨
        (Op.add.eval rc a.value b.value).flags.contains e = true := by
  simp [sumPair, Result.bind]

theorem read_dot (imm : BitVec 8) :
    p.read (p.dot imm rc x y).value i =
      let per := 128 / (F.w + F.t + 1)
      if imm.getLsbD (i.val % per) then (p.dotBlock imm rc x y (i.val / per)).value else ⟨0⟩ :=
  p.read_pack _ i

theorem flags_dot (imm : BitVec 8) :
    (p.dot imm rc x y).flags i =
      (p.dotBlock imm rc x y (i.val / (128 / (F.w + F.t + 1)))).flags := rfl

end FP
end Silmaril.X86.Intrinsics

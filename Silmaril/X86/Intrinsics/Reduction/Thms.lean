module

public import Silmaril.X86.Intrinsics.Reduction.Defs

public section

namespace Silmaril.X86.Intrinsics.Reduction

open Datatype Numeric Numeric.Ieee754

variable {α : Type} {n bits : Nat} {F : Std.Interchange} {s : WordSize}

theorem width_slots (w : Width) (size : WordSize) :
    2 ^ (w.bits / size.bits).log2 = w.bits / size.bits := by
  cases w <;> cases size <;> decide +kernel

theorem stage_at (op : α → α → α) (d : Nat) (v : Vec α (2^(d+1))) (i : Fin (2^d)) :
    stage op d v i = op (v ⟨i.val, by rw [pow_succ]; omega⟩)
      (v ⟨i.val + 2^d, by rw [pow_succ]; omega⟩) := rfl

theorem tree_four (op : α → α → α) (v : Vec α 4) :
    tree op 2 v = op (op (v 0) (v 2)) (op (v 1) (v 3)) := rfl

theorem leaves_congr (m : Mask) (fill : α) (x y : Vec α n)
    (h : ∀ i, m.active i.val = true → x i = y i) :
    leaves m fill x = leaves m fill y := by
  funext j
  unfold leaves
  split <;> simp_all

/-- Equality of both value and accumulated exceptions. -/
theorem fp_congr (p : FP bits F) (op : FloatOp) (rc : RoundingMode) (x y : BitVec bits)
    (m : Mask) (h : ∀ i, m.active i.val = true → p.read x i = p.read y i) :
    fp p op rc x m = fp p op rc y m := by
  unfold fp
  apply congrArg (tree _ _) (leaves_congr _ _ _ _ ?_)
  intro i a; rw [h i a]

theorem words_congr (p : Words bits s) (op : IntOp) (x y : BitVec bits)
    (m : Mask) (h : ∀ i, m.active i.val = true → p.lanes.get x i = p.lanes.get y i) :
    words p op x m = words p op y m :=
  congrArg (tree _ _) (leaves_congr _ _ _ _ h)

end Silmaril.X86.Intrinsics.Reduction

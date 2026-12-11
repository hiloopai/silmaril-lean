module

public import Silmaril.X86.Intrinsics.VecBridge.Defs
import Silmaril.X86.Intrinsics.FP.Thms

public section

namespace Silmaril.Proofs.X86.Intrinsics.VecBridge

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.X86.Intrinsics
open Silmaril.X86.Intrinsics.VecBridge

variable {bits n : Nat} {F : Std.Interchange}

theorem run_observe (p : FP bits F) (form : Form bits) (upper old : BitVec bits)
    (m : Mask) (sae : Bool) (f : p.Index → Result (Binary F)) :
    p.run form upper old m sae f = observe p form upper old m sae f := by
  have eq : p.lane form upper old m sae f =
      Vec.IEEE.masked (active form m)
        (Vec.map (fun r => if sae then Result.pure r.value else r) f)
        (pass p form upper old m) := by
    funext i
    cases c : form.copies i.val <;> cases a : m.active i.val <;>
      simp [FP.lane, Vec.IEEE.masked, Vec.select, Vec.map, active, pass, c, a]
  unfold FP.run
  rw [eq]
  rfl

theorem agrees (op : FP.Op) (rc : RoundingMode) (x y : Vec (Binary F) n) (i : Fin n)
    (h : nonNaN op rc (x i) (y i)) :
    op.eval rc (x i) (y i) = portable op rc x y i := by
  cases op
  case sqrt =>
    unfold nonNaN Binary.datum at h
    simp only [FP.Op.eval, Std.Isa.sqrt, Std.runSqrt, Std.Isa.x86SSE, Std.Interchange.encoding,
      h, Bool.false_eq_true, ↓reduceIte]
    rfl
  all_goals exact FP.ofOutcome_runOp rc [(x i).fields, (y i).fields] _ h

end Silmaril.Proofs.X86.Intrinsics.VecBridge

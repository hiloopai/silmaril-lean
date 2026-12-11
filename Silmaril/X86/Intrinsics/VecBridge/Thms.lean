module

public import Silmaril.X86.Intrinsics.VecBridge.Defs
public import Silmaril.X86.Intrinsics.Words.Thms
public import Silmaril.X86.Datatype.Vec.Thms
public import Silmaril.Numeric.Vec.IEEE.Thms
import Silmaril.Proofs.X86.Intrinsics.VecBridge.Basic

public section

namespace Silmaril.X86.Intrinsics.VecBridge

open Numeric Numeric.Ieee754 Datatype

attribute [devectorize] FP.read_pack FP.read_run FP.flags_run FP.read_arith FP.flags_arith
  FP.writeK_bit Words.get_write Words.get_arith Words.get_shift Words.movMask_bit
  Words.get_fromMask Words.cmp_bit

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F) (form : Form bits)
  (x y old : BitVec bits) (m : Mask)

theorem read_eq_unpackVec :
    p.read x = p.lanes.unpackVec (Binary.mk (F := F)) x := rfl

theorem run_observe (sae : Bool) (f : p.Index → Result (Binary F)) :
    p.run form x old m sae f = observe p form x old m sae f :=
  Proofs.X86.Intrinsics.VecBridge.run_observe p form x old m sae f

/-- No hypothesis on masked or copied lanes. Embedded rounding still silences
the portable flags; supplied rounding retains them. -/
theorem arith_portable (op : FP.Op) (rc : Rounding)
    (h : ∀ i : p.Index, form.copies i.val = false → m.active i.val = true →
      nonNaN op rc.mode (p.read x i) (p.read y i)) :
    p.arith op rc x y form m old =
      observe p form x old m rc.sae (portable op rc.mode (p.read x) (p.read y)) := by
  rw [← run_observe]; apply FP.run_congr
  exact fun i c a => Proofs.X86.Intrinsics.VecBridge.agrees op rc.mode _ _ i (h i c a)

theorem words_select {s : WordSize} (q : Words bits s) (op : Words.Op) :
    q.arith op x y m old =
      q.lanes.packVec id (Vec.select (fun i => m.active i.val)
        (Vec.zipWith (op.eval s) (q.lanes.get x) (q.lanes.get y))
        (Vec.map m.fallback (q.lanes.get old))) := rfl

end Silmaril.X86.Intrinsics.VecBridge

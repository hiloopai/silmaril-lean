module

public import Silmaril.X86.Intrinsics.Words.Defs
public import Silmaril.X86.Intrinsics.Compare.Thms

public section

namespace Silmaril.X86.Intrinsics.Words

open Datatype Numeric

variable {bits : Nat} {s : WordSize} (p : Words bits s) (i : p.Index)
  (x y old : BitVec bits) (m : Mask)

@[simp] theorem get_write (f : p.Index → BitVec s.bits) :
    p.lanes.get (p.write m old f) i =
      if m.active i.val then f i else m.fallback (p.lanes.get old i) :=
  p.lanes.get_pack _ i

theorem write_congr (f g : p.Index → BitVec s.bits)
    (h : ∀ j, m.active j.val = true → f j = g j) :
    p.write m old f = p.write m old g := by
  apply p.lanes.ext
  intro j
  cases a : m.active j.val <;> simp [a, h]

theorem get_arith (op : Op) :
    p.lanes.get (p.arith op x y) i = op.eval s (p.lanes.get x i) (p.lanes.get y i) :=
  p.lanes.get_pack _ i

theorem read_addSat (sg : Signedness) :
    p.read sg (p.arith (.addSat sg) x y) i =
      Integer.ofIntSaturating (s.format sg) ((p.read sg x i).toInt + (p.read sg y i).toInt) := by
  unfold read; rw [get_arith]; rfl

theorem get_shift (op : Shift) (count : Count bits) :
    p.lanes.get (p.shift op count x y) i =
      op.eval (p.lanes.get x i) (p.lanes.get y i) (p.countAt count i) :=
  p.lanes.get_pack _ i

theorem cmp_bit (sg : Signedness) (imm : BitVec 8) :
    (p.cmp sg imm x y m).getLsbD i.val =
      (m.active i.val && FP.predicate (imm &&& 7)
        (some (compare (p.read sg x i).toInt (p.read sg y i).toInt))) :=
  maskBits_get _ i

theorem movMask_bit : (p.movMask x).getLsbD i.val = (p.lanes.get x i).msb :=
  maskBits_get _ i

theorem get_fromMask (k : BitVec 64) :
    p.lanes.get (p.fromMask k) i = if k.getLsbD i.val then -1 else 0 :=
  p.lanes.get_pack _ i

end Silmaril.X86.Intrinsics.Words

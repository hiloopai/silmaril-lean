module

public import Silmaril.X86.Intrinsics.Permute.Defs
public import Silmaril.X86.Intrinsics.Words.Thms
import Silmaril.Proofs.X86.Intrinsics.Permute.Basic

public section

namespace Silmaril.X86.Intrinsics.Words

open Datatype

variable {bits : Nat} {s : WordSize} (p : Words bits s) (x y ctrl : BitVec bits)

@[simp] theorem pick_index (i : p.Index) : p.pick x i.val = p.lanes.get x i := by
  simp [pick, i.isLt]

theorem get_shuffle (op : Shuffle) (imm : BitVec 8) (i : p.Index) :
    p.lanes.get (p.shuffle op x y ctrl imm) i = p.shuffled op x y ctrl imm i :=
  p.lanes.get_pack _ i

theorem byte_selector_block (j c : Nat) :
    (j / 16 * 16 + c % 16) / 16 = j / 16 := by omega

theorem get_pshufb (b : Words bits .byte) (i : b.Index) :
    b.lanes.get (b.shuffle .bytes x 0 ctrl) i =
      if (b.lanes.get ctrl i).msb then 0
      else b.pick x (i.val / 16 * 16 + (b.lanes.get ctrl i).toNat % 16) :=
  b.get_shuffle x 0 ctrl .bytes 0 i

theorem get_permute (i : p.Index) :
    p.lanes.get (p.shuffle .perm x 0 ctrl) i =
      p.pick x ((p.lanes.get ctrl i).toNat % (bits / s.bits)) :=
  p.get_shuffle x 0 ctrl .perm 0 i

/-- With the same selection mask, expansion recovers every selected input
and is independent of the compressed vector's tail. -/
theorem expand_compress (tail old : BitVec bits) (m : Mask) :
    p.expand (p.compress x tail m) old m = p.blendK old x m :=
  Proofs.X86.Intrinsics.expand_compress p x tail old m

end Silmaril.X86.Intrinsics.Words

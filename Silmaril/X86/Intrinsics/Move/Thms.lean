module

public import Silmaril.X86.Intrinsics.Move.Defs
public import Silmaril.X86.Intrinsics.Permute.Thms

public section

namespace Silmaril.X86.Intrinsics.Move

open Datatype

variable {bits big small : Nat} {s : WordSize}

@[simp] theorem packed_all (p : Words bits s) (x old : BitVec bits) : packed p x old = x :=
  p.lanes.pack_get x

theorem get_insert (p : Words 128 s) (imm : BitVec 8) (x : BitVec 128) (y : BitVec s.bits)
    (i : p.Index) :
    p.lanes.get (insert p imm x y) i =
      if i.val = imm.toNat % (128 / s.bits) then y else p.lanes.get x i :=
  p.lanes.get_pack _ i

@[simp] theorem extract_insert (p : Words 128 s) (imm : BitVec 8) (x : BitVec 128)
    (y : BitVec s.bits) : extract p imm (insert p imm x y) = y := by
  have h : 0 < 128 / s.bits := by cases s <;> decide
  simp [extract, Words.pick, Nat.mod_lt _ h, get_insert]

theorem get_extractBlock (p : Words big s) (q : Words small s) (imm : BitVec 8)
    (x : BitVec big) (i : q.Index) :
    q.lanes.get (extractBlock p q imm x) i =
      p.pick x (imm.toNat % (big / small) * (small / s.bits) + i.val) :=
  q.lanes.get_pack _ i

end Silmaril.X86.Intrinsics.Move

namespace Silmaril.X86.Intrinsics.Words

open Datatype

variable {bits : Nat} {s : WordSize} (p : Words bits s) (x y : BitVec bits) (i : p.Index)

theorem conflict_bit (old : BitVec bits) (m : Mask) (h : m.active i.val = true)
    (j : Fin s.bits) :
    (p.lanes.get (p.conflict x old m) i).getLsbD j.val = true ↔
      j.val < i.val ∧ p.pick x j.val = p.lanes.get x i := by
  rw [conflict, get_write, ite_eq_left h, maskBits_get]
  simp

theorem matchesIn_bit :
    (p.matchesIn x y).getLsbD i.val = true ↔ ∃ j, p.lanes.get x i = p.lanes.get y j := by
  rw [matchesIn, maskBits_get]
  simp [List.any_eq_true]

end Silmaril.X86.Intrinsics.Words

module

public import Silmaril.X86.Registers.Write.Defs
import Silmaril.Proofs.X86.Registers.Write.Gpr

public section
namespace Silmaril.X86.Registers.GprView

variable (v : GprView) (s : State) (x : BitVec v.width)

@[simp] theorem read_write : v.read (v.write s x).read = x :=
  Silmaril.Proofs.X86.Registers.read_write v s x

theorem write_other (r : Reg) (h : r ≠ v.parent) : (v.write s x).read r = s.read r := by
  cases v <;> exact State.read_write_other _ _ _ _ h

theorem write_frame :
    (v.write s x).flags = s.flags ∧ (v.write s x).rip = s.rip ∧ (v.write s x).fsBase = s.fsBase := by
  cases v <;> exact ⟨rfl, rfl, rfl⟩

theorem write_d (r : Reg) (x : BitVec 32) :
    ((d r).write s x).read r = x.setWidth 64 := State.read_write_same _ _ _

theorem write_w (r : Reg) (x : BitVec 16) (m : Process.Memory) (next : Word) :
    Ext.writeNarrow .w (.reg r) x s m next = some ((w r).write s x, m) := rfl

theorem write_lo (r : Reg) (x : BitVec 8) :
    ((lo r).write s x).read r >>> 8 = s.read r >>> 8 :=
  Ext.writeByte_read_high s r x

theorem write_hi (i : Fin 4) (x : BitVec 8) :
    ((hi i).write s x).read (hi i).parent =
      ((s.read (hi i).parent).extractLsb' 16 48 ++ x) ++ (s.read (hi i).parent).extractLsb' 0 8 :=
  State.read_write_same _ _ _

end Silmaril.X86.Registers.GprView

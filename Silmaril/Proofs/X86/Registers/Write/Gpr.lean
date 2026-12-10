module

public import Silmaril.X86.Registers.Write.Defs

public section
namespace Silmaril.Proofs.X86.Registers
open Silmaril.X86 Silmaril.X86.Registers

private theorem middle (a : BitVec 48) (b d : BitVec 8) :
    ((a ++ b) ++ d).extractLsb' 8 8 = b := by
  ext i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append (x := a ++ b) (y := d),
    BitVec.getLsbD_append (x := a) (y := b)]
  simp [hi]

theorem read_write (v : GprView) (s : State) (x : BitVec v.width) :
    v.read (v.write s x).read = x := by
  cases v with
  | q r => exact State.read_write_same _ _ _
  | d r => exact Ext.Sz.read_write .d s r x
  | lo r => exact Ext.writeByte_read_low s r x
  | w r =>
    change BitVec 16 at x
    ext i hi
    simp [GprView.read, GprView.write, GprView.width, Ext.narrowMask]
    rfl
  | hi k =>
    change BitVec 8 at x
    let r := (GprView.hi k).parent
    let top := (s.read r).extractLsb' 16 48
    let bottom := (s.read r).extractLsb' 0 8
    change ((s.write r ((top ++ x) ++ bottom)).read r).extractLsb' 8 8 = x
    rw [State.read_write_same]
    exact middle top x bottom

end Silmaril.Proofs.X86.Registers

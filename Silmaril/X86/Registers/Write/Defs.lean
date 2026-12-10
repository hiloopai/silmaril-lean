module

public import Silmaril.X86.Registers.Defs
public import Silmaril.X86.Ext.Semantics

/-! Long-mode integer destination updates, after instruction decoding.
In particular, high-byte registers can only be addressed without REX. -/

@[expose] public section
namespace Silmaril.X86.Registers

def GprView.write (s : State) : (v : GprView) → BitVec v.width → State
  | .q r, x => s.write r x
  | .d r, x => Ext.Sz.d.write s r x
  | .w r, x => s.write r ((s.read r &&& ~~~(Ext.narrowMask .w)) ||| x.setWidth 64)
  | .lo r, x => Ext.writeByte s r x
  | .hi i, x =>
    let r := (GprView.hi i).parent
    let old := s.read r
    s.write r ((old.extractLsb' 16 48 ++ x) ++ old.extractLsb' 0 8)

end Silmaril.X86.Registers

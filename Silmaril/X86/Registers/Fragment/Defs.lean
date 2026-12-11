module

public import Silmaril.X86.Registers.Thms
public import Silmaril.Machine.ArchFragment.X86.Defs

/-! Observe the architecture fragment's real storage cells and their aliases. -/

@[expose] public section
namespace Silmaril.X86.Registers

open Machine.ArchFragment.X86 (fields schema)

instance : Machine.ArchFragment.CompleteFile Features.State schema.Key schema.Val :=
  ⟨fields.get⟩

instance : Implements Features.State RegisterSet.core :=
  Machine.ArchFragment.Implements.via Features.State.core

/-- MMX uses physical slots. ST uses the status word's rotating TOP. -/
def readExtended (s : Features.State) : (r : ExtendedReg) → BitVec r.width
  | .xmm i => s.xmm i
  | .ymm i => s.ymm i
  | .zmm i => s.zmm i
  | .k i => s.k i
  | .mm i => (s.x87.regs i).setWidth 64
  | .st i => s.x87.st i
  | .mxcsr => s.mxcsr.bits
  | .fpuControl => s.x87.control
  | .fpuStatus => s.x87.status
  | .fpuTag => s.x87.tag

def readFeatures (s : Features.State) : (r : Register) → RegisterSet.features r = true → r.Value
  | .extended v, _ => readExtended s v
  | .gpr v, h => readCore s.core (.gpr v) h
  | .rip, h => readCore s.core .rip h
  | .eip, h => readCore s.core .eip h
  | .ip, h => readCore s.core .ip h
  | .msr a, h => readCore s.core (.msr a) h
  | .system _, h => nomatch h

instance : Implements Features.State RegisterSet.features :=
  ⟨fun s r => readFeatures s r.val r.property⟩

end Silmaril.X86.Registers

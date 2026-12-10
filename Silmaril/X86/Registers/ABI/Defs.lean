module

public import Silmaril.X86.Registers.Defs
public import Silmaril.X86.CallingConvention

/-! Register sets obtained directly from integer calling conventions. -/

@[expose] public section
namespace Silmaril.X86.Registers

def RegisterSet.fullGprs (rs : List Reg) : RegisterSet
  | .gpr (.q r) => decide (r ∈ rs)
  | _ => false

def intArgs (cc : Machine.CallingConvention Reg) := RegisterSet.fullGprs cc.intArgRegs
def intReturns (cc : Machine.CallingConvention Reg) := RegisterSet.fullGprs cc.intRetRegs
def calleeSaved (cc : Machine.CallingConvention Reg) := RegisterSet.fullGprs cc.calleeSaved

theorem fullGprs_core (rs : List Reg) : (RegisterSet.fullGprs rs).subset RegisterSet.core := by
  intro r h
  cases r <;> simp_all [RegisterSet.core, RegisterSet.fullGprs]

def savedView (cc : Machine.CallingConvention Reg) (s : State) : Registers (calleeSaved cc) :=
  selected (fullGprs_core cc.calleeSaved) s

end Silmaril.X86.Registers

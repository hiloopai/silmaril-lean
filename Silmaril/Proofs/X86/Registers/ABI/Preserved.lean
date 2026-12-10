module

public import Silmaril.X86.Registers.ABI.Defs

public section
namespace Silmaril.Proofs.X86.Registers
open Silmaril.X86 Silmaril.X86.Registers

theorem preserved_iff (cc : Machine.CallingConvention Reg) (s t : State) :
    cc.Preserved s.read t.read ↔ savedView cc t = savedView cc s := by
  constructor
  · intro h
    funext ⟨r, hr⟩
    cases r <;> simp [calleeSaved, RegisterSet.fullGprs] at hr
    case gpr v =>
      cases v <;> simp at hr
      exact h _ hr
  · intro h r hr
    exact congrFun h ⟨.gpr (.q r), by simpa [calleeSaved, RegisterSet.fullGprs] using hr⟩

end Silmaril.Proofs.X86.Registers

module

public import Silmaril.X86.Registers.ABI.Defs
import Silmaril.Proofs.X86.Registers.ABI.Preserved

public section
namespace Silmaril.X86.Registers

theorem preserved_iff (cc : Machine.CallingConvention Reg) (s t : State) :
    cc.Preserved s.read t.read ↔ savedView cc t = savedView cc s :=
  Silmaril.Proofs.X86.Registers.preserved_iff cc s t

theorem sysv64_first_arg (s : State) :
    selected (fullGprs_core sysv64.intArgRegs) s ⟨.rdi, by decide⟩ = s.read .rdi := rfl

end Silmaril.X86.Registers

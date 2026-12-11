module

public import Silmaril.Machine.Ghidra.Varint.PCode

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends

open Varint

/-- Inputs representable by the full registers. Each flag holds an arbitrary
byte. EAX is a view of RAX and needs no separate bound. -/
def fits (r : Regs) : Prop :=
  r.rdi < modulus 8 ∧ r.rax < modulus 8 ∧ r.cf < modulus 1 ∧
    r.of_ < modulus 1 ∧ r.sf < modulus 1 ∧ r.pf < modulus 1 ∧ r.zf < modulus 1

end Silmaril.Machine.Ghidra.Backends

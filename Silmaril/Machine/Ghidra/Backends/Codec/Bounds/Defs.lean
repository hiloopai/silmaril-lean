module

public import Silmaril.Machine.Ghidra.Varint.Codec.Run

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends.Codec

open Varint.Codec

/-- Inputs representable by the full registers. Each flag holds an arbitrary
byte. The 8-bit and 32-bit aliases inherit their bounds on read. -/
def fits (r : Regs) : Prop :=
  r.rdi < modulus 8 ∧ r.rsi < modulus 8 ∧ r.rsp < modulus 8 ∧
    r.rax < modulus 8 ∧ r.rcx < modulus 8 ∧ r.rdx < modulus 8 ∧
    r.r8 < modulus 8 ∧ r.r9 < modulus 8 ∧
    r.cf < modulus 1 ∧ r.of_ < modulus 1 ∧ r.sf < modulus 1 ∧
    r.zf < modulus 1 ∧ r.pf < modulus 1

end Silmaril.Machine.Ghidra.Backends.Codec

module

public import Silmaril.Machine.Ghidra.Varint.Count
public import Silmaril.Machine.Ghidra.Varint.Fixture

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint

/-- The longest path uses four entry instructions, nine loop iterations
of three instructions each, and one return. -/
def budget : Nat := 32

/-- Observe EAX as an unsigned word. Caller state (including any data memory
and event prefix) is opaque to this register-only profile. -/
def runLength {σ : Type} (x : UInt64) (caller : σ) : Except Fault (UInt64 × σ) := do
  let r ← execute code budget 0 { rdi := x.toNat }
  return ((r.rax % modulus 4).toUInt64, caller)

end Silmaril.Machine.Ghidra.Varint

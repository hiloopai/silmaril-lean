module

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint

/-- Count the base-128 digits of `x`, up to `k` digits. Zero has one digit. -/
def groups : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if x < 128 then 1 else 1 + groups k (x / 128)

/-- Ten seven-bit groups suffice for every unsigned 64-bit input. -/
def measured (x : UInt64) : UInt64 :=
  (groups 10 x.toNat).toUInt64

end Silmaril.Machine.Ghidra.Varint

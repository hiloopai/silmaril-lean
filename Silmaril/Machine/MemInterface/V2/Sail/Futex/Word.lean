module

/-!
# Shared 32-bit futex words

The address is a byte offset in one shared 64-bit address space. A caller
chooses the shared snapshot. A hole in any of the four bytes gives no word.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex

/-- Aligned start of a four-byte span, including the last such span below 2^64. -/
structure Addr where
  val : Nat
  aligned : val % 4 = 0
  fits : val + 4 ≤ 2 ^ 64
  deriving DecidableEq, Repr

abbrev Word := BitVec 32

/-- Observe one little-endian word without changing memory or a thread's view. -/
def readWord (mem : Nat → Option (BitVec 8)) (a : Addr) : Option Word := do
  let b₀ ← mem a.val
  let b₁ ← mem (a.val + 1)
  let b₂ ← mem (a.val + 2)
  let b₃ ← mem (a.val + 3)
  return b₃ ++ b₂ ++ b₁ ++ b₀

end Silmaril.Machine.MemInterface.V2.Sail.Futex

module

@[expose] public section

namespace Silmaril.Machine.Ghidra.Oracle

/-- Project RIP, RSP, RDI, RAX and ZF. Words are unsigned numerals. -/
structure Registers where
  pc : Nat
  sp : Nat
  di : Nat
  ax : Nat
  zf : Bool
  deriving Repr, DecidableEq

/-- The return continuation consumes the little-endian value read at the
listed data addresses. All rows describe successfully completed steps. -/
inductive Effect where
  | next (after : Registers)
  | ret (addresses : List Nat) (finish : Nat → Registers)

/-- Fetches are consecutive from the incoming PC. Undefined flag reads
have no influence on the projection in this table. -/
structure Row where
  fetched : Nat
  choices : Nat
  effect : Effect

end Silmaril.Machine.Ghidra.Oracle

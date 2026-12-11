module

public import Silmaril.X86.Basic

/-! # Persistable integer state in long mode -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage
open Silmaril.X86 (Reg Word)

/-- Raw flags include bits outside the arithmetic flags. No privilege or address predicate. -/
structure Core where
  regs : RegisterFile Reg Word
  rip : Word
  rflags : Word
  cs : BitVec 16
  ss : BitVec 16

structure UserCore extends Core where
  fsBase : Word
  gsBase : Word
  ds : BitVec 16
  es : BitVec 16
  fs : BitVec 16
  gs : BitVec 16

end Silmaril.Machine.ArchFragment.X86.StateImage

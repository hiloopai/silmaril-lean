module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Defs
public import Silmaril.Process.Mt.X86.Defs

/-! # Thread cores after the two arena lock sites -/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock

open Silmaril.X86

/-- The core after a successful acquire: the flags of `cmp eax, [r12]` with both
dwords zero (so ZF is set and the following `jne` falls through), RIP past
the six bytes, every register unchanged. -/
def acquired (core : Silmaril.Process.Mt.X86.Core) : Silmaril.Process.Mt.X86.Core :=
  ⟨{ core.core with flags := Ext.subFlagsN (0#32) (0#32), rip := core.core.rip + 6 }, core.xmm⟩

/-- The core after the release exchange reads the lock word `w`: its value in
RDX (zero-extended from EDX), RIP past the four bytes. -/
def released (core : Silmaril.Process.Mt.X86.Core) (w : LockWord) : Silmaril.Process.Mt.X86.Core :=
  ⟨{ core.core.write .rdx (BitVec.ofNat 64 w.val) with rip := core.core.rip + 4 }, core.xmm⟩

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock

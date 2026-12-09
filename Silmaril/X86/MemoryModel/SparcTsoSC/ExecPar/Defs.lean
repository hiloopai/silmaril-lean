module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Exec.Defs

/-!
# Two-thread SC runs as footprint executions: definitions

`setTid t e` reassigns the SC event `e` to thread `t`. A two-thread SC run of
`c₁ ∥ c₂` is run on the FIFO machine with the left component's events on one thread
and the right component's on another.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

universe u v w

variable {Tid : Type v} {Tid' : Type w} {Addr Val : Type u}

/-- Reassign an SC event to thread `t`. -/
def setTid (t : Tid') : Silmaril.Memory.Event Tid Addr Val → Silmaril.Memory.Event Tid' Addr Val
  | .load _ x v => .load t x v
  | .store _ x v => .store t x v
  | .fence _ => .fence t

end Silmaril.X86.MemoryModel.SparcTsoSC

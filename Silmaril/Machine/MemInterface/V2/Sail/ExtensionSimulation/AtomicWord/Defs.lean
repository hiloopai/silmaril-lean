module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Defs

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation

open Silmaril.X86.MemoryModel.Tso

/-- No ordinary store may overlap a reserved word. Every atomic update
uses a reserved word. Ordinary reads are unrestricted. -/
def AtomicWord.Allowed {T : Type} (words : Sail.Futex.Addr → Prop) :
    XEvent T ⊕ Sail.AtomicWord.Event T → Prop :=
  Sum.elim (StoreSafe words) (fun e => words e.cmd.addr)

/-- Atomic operations and waits may use the very same words. -/
def WithFutex.Allowed {T : Type} (words : Sail.Futex.Addr → Prop) :
    XEvent T ⊕ Sail.AtomicWord.WithFutex.Extra T → Prop :=
  Sum.elim (StoreSafe words) (Sum.elim (fun e => words e.cmd.addr) (Futex.WaitSafe words))

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation

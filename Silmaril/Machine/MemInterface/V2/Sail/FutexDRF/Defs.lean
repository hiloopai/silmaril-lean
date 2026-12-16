module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

/-!
# Plain data protected by the three-state Sail futex lock

A local control check for the existing atomic-word and futex handlers.
New Silmaril work. See the guide for Neel Krishnaswami's SSA background.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF

open AtomicWord.WithFutex (PC Call Extra)
open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

/-- Check one thread's graph before interleaving. Silent computation can
restart the lock protocol but cannot change whether the thread owns the
lock. Every ordinary offer with a tentative observable reply stays inside
the critical section and touches no byte of the synchronization word. -/
structure Discipline (a : Futex.Addr) (pc : Q → PC) (P : Control.Program AtomicWord.WithFutex.interface T Q) : Prop where
  silent : ∀ {q t q'}, P.silent q t q' → (pc q' = .held ↔ pc q = .held)
  plain : ∀ {q t c r q' e}, P.issue q t (.inl c) r q' → Control.Observes t c r e →
    pc q = .held ∧ pc q' = .held ∧ ∀ x, RaceUB.Covers e x → ¬ RA.InSpan a.val 4 x
  extra : ∀ {q t c r q'}, P.issue q t (.inr c) r q' → Call a (pc q) (.inr c) r (pc q')

/-- No thread initially holds the lock. No initialization or mapping
hypothesis on memory is needed for safety. -/
def Unheld (pc : Q → PC) (q : T → Q) : Prop := ∀ t, pc (q t) ≠ .held

/-- For calls of the lock fragment, only taking zero or releasing
linearizes a mutex operation. A contending exchange reading nonzero
still has acquire semantics, even though it does not take ownership. -/
def linearize (c : AtomicWord.Cmd) (old : Futex.Word) : Option Mutex.Op :=
  if c.releases then some (.unlock c.addr.val)
  else if c.acquires old && old == 0 then some (.lock c.addr.val)
  else none

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF

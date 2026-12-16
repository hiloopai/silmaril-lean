module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Thms

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation

open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

/-- Only ordinary stores are restricted by the simulation. A race-freedom
discipline may also need to exclude ordinary loads of the reserved bytes. -/
def StoreSafe (words : Sail.Futex.Addr → Prop) : XEvent T → Prop
  | .store _ a bs => ∀ w, words w → ∀ x, RA.InSpan w.val 4 x → ¬ RA.InSpan a bs.length x
  | _ => True

namespace Futex

open Sail.Futex

def WaitSafe (words : Addr → Prop) : Event T → Prop
  | .wait _ a .. => words a
  | _ => True

def Allowed (words : Addr → Prop) : XEvent T ⊕ Event T → Prop :=
  Sum.elim (StoreSafe words) (WaitSafe words)

/-- Static sufficient condition on control offers. Wake and resume
do not read the word. Plain reads can still use its bytes. -/
structure Reserved (words : Addr → Prop)
    (P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q) : Prop where
  store : ∀ {q t c r q' e}, P.issue q t (.inl c) r q' → Control.Observes t c r e → StoreSafe words e
  wait : ∀ {q t a expected r q'}, P.issue q t (.inr (.wait a expected)) r q' → words a

/-- The dynamic condition concerns only the four bytes at a comparison. -/
def ClearWait (s : XState T) : Event T → Prop
  | .wait _ a .. => ∀ x, RA.InSpan a.val 4 x → RA.Simulation.Clear s x
  | _ => True

/-- Select actual TSO schedules that have no overlapping pending store
at any wait. No earlier or later write is restricted. -/
def clearRun [DecidableEq T]
    (P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q) :
    Cslib.LTS (Q × (XState T × Slots T)) (Control.Tick T (XEvent T ⊕ Event T)) where
  Tr x z y := (run (tsoModel T) XState.memory P).Tr x z y ∧
    match z with
    | .effect _ (.inr e) => ClearWait x.2.1 e
    | _ => True

end Futex
end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation

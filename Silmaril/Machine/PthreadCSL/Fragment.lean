module

public import Silmaril.Machine.PthreadCSL.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Thms

/-! # Observing ownership in the three-state Sail lock fragment -/

@[expose] public section

namespace Silmaril.Machine.PthreadCSL

open MemInterface.V2.Sail AtomicWord.WithFutex
open Silmaril.X86.MemoryModel.Tso

abbrev Tick (T : Type) := Control.Tick T (XEvent T ⊕ Extra T)

/-- Specific to the fragment. An acquire exchange reading a busy word
imports a view but cannot enter the critical section. -/
def emit {T : Type} : Tick T → List (Mutex.WordEvent T)
  | .effect t (.inr (.inl e)) =>
    if e.cmd.releases then [.inr (t, .unlock e.cmd.addr.val)]
    else if e.old = 0 then [.inr (t, .lock e.cmd.addr.val)]
    else []
  | _ => []

/-- Pointwise representation of the abstract owner by concrete control. -/
def Represents {T : Type} (a : Futex.Addr) (q : T → PC) (w : Mutex.Owners T) : Prop :=
  ∀ t, w a.val = some t ↔ q t = .held

/-- The entire successful ownership history, terminal control and byte frame.
This is a projection to the ownership protocol, not a simulation of RA views. -/
def Projects {T : Type} [DecidableEq T] (a : Futex.Addr) (m : Mem) (zs : List (Tick T))
    (q : T → PC) (n : Mem) : Prop :=
  (∃ w, Execution Mutex.OwnerStep (fun _ => none) (zs.flatMap emit) w ∧ Represents a q w) ∧
    ∀ x, x < a.val ∨ a.val + 4 ≤ x → n x = m x

abbrev Waiting (T : Type) := RA.State T × Futex.Slots T

/-- Only actual futex calls may occur between the two linearization points. -/
def parking {T : Type} [DecidableEq T] (s u : Waiting T) : Prop :=
  ∃ t c r e, Futex.handler RA.finalMem t c r e s u

end Silmaril.Machine.PthreadCSL

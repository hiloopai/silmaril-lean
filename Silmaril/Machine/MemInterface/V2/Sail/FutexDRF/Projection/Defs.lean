module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Defs

/-! # From concrete futex-lock observations to Sail's abstract mutex -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection

open AtomicWord.WithFutex (PC Extra)
open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

/-- Keep every plain event. Emit a mutex event only at a linearization
point of the lock fragment. -/
def emit : XEvent T ⊕ Extra T → Option (Mutex.WordEvent T)
  | .inl e => some (.inl e)
  | .inr (.inl e) => (linearize e.cmd e.old).map (fun op => .inr (e.thread, op))
  | .inr (.inr _) => none

/-- The concrete synchronization bytes have no abstract counterpart.
All other bytes, including holes, are compared exactly. -/
def payload (a : Futex.Addr) (m : Mem) : Mem :=
  fun x => if a.val ≤ x ∧ x < a.val + 4 then none else m x

/-- Keep the same local states and plain replies. Guess the replies
of internal operations of the implementation. Entering and leaving
the held phase must go through the abstract mutex handler. -/
def mutexClient (a : Futex.Addr) (pc : Q → PC) (P : Control.Program AtomicWord.WithFutex.interface T Q) :
    Control.Program Mutex.interface T Q where
  silent q t q' := P.silent q t q' ∨
    ((pc q' = .held ↔ pc q = .held) ∧ ∃ c r, P.issue q t (.inr c) r q')
  issue
    | q, t, .inl c, r, q' => P.issue q t (.inl c) r q'
    | q, t, .inr op, _, q' =>
      (match op with
       | .lock k => k = a.val ∧ pc q ≠ .held ∧ pc q' = .held
       | .unlock k => k = a.val ∧ pc q = .held ∧ pc q' ≠ .held) ∧
      ∃ c r, P.issue q t (.inr c) r q'

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Projection

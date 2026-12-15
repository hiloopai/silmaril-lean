module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Word
public import Silmaril.Machine.MemInterface.V2.Sail.Control.Defs
public import Mathlib.Data.Finset.Card

/-!
# Compare-and-block and bounded wake

A matching wait registers the caller in the same transition that checks
the word. Pending and resume are the two ends of one blocking call.
Only the scheduler sees why it resumed. There is no ownership token.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex

open Silmaril.X86.MemoryModel.Tso (Mem)

variable {T S : Type}

inductive Cmd where
  | wait (addr : Addr) (expected : Word)
  | wake (addr : Addr) (limit : Nat)
  | resume
  deriving DecidableEq, Repr

/-- Mismatch ends the call with an error. Pending is an internal control point. -/
inductive WaitResult where
  | mismatch
  | pending
  deriving DecidableEq, Repr

def Reply : Cmd → Type
  | .wait .. => WaitResult
  | .wake .. => Nat
  | .resume => Unit

def interface : Interface := ⟨Cmd, Reply⟩

inductive Cause where
  | woken
  | spurious
  deriving DecidableEq, Repr

inductive Event (T : Type) where
  | wait (thread : T) (addr : Addr) (expected : Word) (result : WaitResult)
  | wake (thread : T) (addr : Addr) (limit count : Nat)
  | resume (thread : T) (addr : Addr) (cause : Cause)
  deriving DecidableEq, Repr

/-- A retry receives no evidence of a word change, regardless of the cause. -/
inductive Observes (t : T) : (c : Cmd) → Reply c → Event T → Prop where
  | wait (a x r) : Observes t (.wait a x) r (.wait t a x r)
  | wake (a n k) : Observes t (.wake a n) k (.wake t a n k)
  | resume (a why) : Observes t .resume () (.resume t a why)

inductive Status where
  | idle
  | pending (addr : Addr)
  | selected (addr : Addr)
  deriving DecidableEq, Repr

abbrev Slots (T : Type) := T → Status

def empty : Slots T := fun _ => .idle

/-- Only pending waiters on this key count. A successful wake fills its
bound or exhausts those waiters. The choice is unordered. -/
structure Selection (w : Slots T) (a : Addr) (limit : Nat) (us : Finset T) : Prop where
  eligible : ∀ u ∈ us, w u = .pending a
  bound : us.card ≤ limit
  full : us.card = limit ∨ ∀ u, w u = .pending a → u ∈ us

variable [DecidableEq T]

def select (w : Slots T) (a : Addr) (us : Finset T) : Slots T :=
  fun u => if u ∈ us then .selected a else w u

/-- One serialization point. A memory hole disables comparison. Waking changes
only eligibility to return and stores no credit for later waits. -/
def Step (m : Mem) (w : Slots T) : Event T → Slots T → Prop
  | .wait t a x .mismatch, v =>
      w t = .idle ∧ (∃ y, readWord m a = some y ∧ y ≠ x) ∧ v = w
  | .wait t a x .pending, v =>
      w t = .idle ∧ readWord m a = some x ∧ v = Function.update w t (.pending a)
  | .wake t a n k, v =>
      w t = .idle ∧ ∃ us, Selection w a n us ∧ k = us.card ∧ v = select w a us
  | .resume t a .woken, v =>
      w t = .selected a ∧ v = Function.update w t .idle
  | .resume t a .spurious, v =>
      w t = .pending a ∧ v = Function.update w t .idle

/-- Take the snapshot inside the transition. All memory state, including
buffers, views and any race metadata, is unchanged. -/
def handler (shared : S → Mem) : Control.Handler interface T (Event T) (S × Slots T) :=
  fun t c r e s u => Observes t c r e ∧ Step (shared s.1) s.2 e u.2 ∧ u.1 = s.1

end Silmaril.Machine.MemInterface.V2.Sail.Futex

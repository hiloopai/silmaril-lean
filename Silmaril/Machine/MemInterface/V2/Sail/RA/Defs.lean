module

public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Thms

/-!
# Release/acquire on successful Sail memory requests

One release message per store, with a fresh modification timestamp shared
by its bytes. An acquire reads from already issued messages and imports
their release views. MFENCE exchanges views through one ordered fence view.

See [the contract](../RA.md) for the observation and synchronization rules.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

/-- A lower bound in modification order at each byte address. -/
abbrev View := Nat → Nat

def join (v w : View) : View := fun x => max (v x) (w x)

abbrev InSpan (a n x : Nat) : Prop := a ≤ x ∧ x < a + n

/-- Advance the bytes of one store. -/
def advance (v : View) (a : Nat) (bs : List Byte) (k : Nat) : View :=
  fun x => if InSpan a bs.length x then max (v x) k else v x

structure Message where
  data : Mem
  release : View

/-- The position in the trace identifies the instruction occurrence.
A store records its constant timestamp, a load its per-byte sources.
Only the values on the load's footprint are meaningful. -/
structure Record (T : Type) where
  event : XEvent T
  stamp : View

/-- Tags only store occurrences, including zero-width stores. -/
def Record.writeStamp (r : Record T) : Option Nat :=
  match r.event with
  | .store .. => some (r.stamp 0)
  | _ => none

structure State (T : Type) where
  history : Nat → Option Message
  latest : View
  view : T → View
  fenceView : View
  trace : List (Record T)

/-- Timestamp zero is reserved for the given partial initial memory. -/
def initial (m : Mem) : State T where
  history := fun k => if k = 0 then some ⟨m, fun _ => 0⟩ else none
  latest := fun _ => 0
  view := fun _ _ => 0
  fenceView := fun _ => 0
  trace := []

def atView (s : State T) (v : View) : Mem :=
  fun x => (s.history (v x)).bind fun msg => msg.data x

/-- The bytewise modification-order maximum, independent of issue order. -/
def finalMem (s : State T) : Mem := atView s s.latest

def released (s : State T) (k : Nat) : View :=
  match s.history k with
  | none => fun _ => 0
  | some msg => msg.release

/-- Import every source of a multi-byte read into the same view. -/
def acquire (s : State T) (src : View) (v : View) : Nat → Nat → View
  | _, 0 => v
  | a, n + 1 => join (released s (src a)) (acquire s src v (a + 1) n)

variable [DecidableEq T]

def store (s : State T) (t : T) (a : Nat) (bs : List Byte) (k : Nat) : State T :=
  let v := advance (s.view t) a bs k
  { s with
    history := Function.update s.history k (some ⟨entryByte a bs, v⟩)
    latest := advance s.latest a bs k
    view := Function.update s.view t v
    trace := s.trace ++ [⟨.store t a bs, fun _ => k⟩] }

def load (s : State T) (t : T) (a : Nat) (bs : List Byte) (src : View) : State T :=
  let v := acquire s src (s.view t) a bs.length
  { s with
    view := Function.update s.view t (fun x => if InSpan a bs.length x then src x else v x)
    trace := s.trace ++ [⟨.load t a bs, src⟩] }

def fence (s : State T) (t : T) : State T :=
  let v := join (s.view t) s.fenceView
  { s with
    view := Function.update s.view t v
    fenceView := v
    trace := s.trace ++ [⟨.fence t, fun _ => 0⟩] }

/-- All ordinary writes release and all ordinary reads acquire.
The bound *after* import excludes mutually inconsistent byte choices. -/
inductive Step : State T → XEvent T → State T → Prop
  | store (s : State T) (t : T) (a : Nat) (bs : List Byte) (k : Nat)
      (pos : 0 < k) (fresh : s.history k = none)
      (later : ∀ x, InSpan a bs.length x → s.view t x < k) :
      Step s (.store t a bs) (RA.store s t a bs k)
  | load (s : State T) (t : T) (a : Nat) (bs : List Byte) (src : View)
      (data : readMem (atView s src) a bs.length = some bs)
      (bounds : ∀ x, InSpan a bs.length x →
        acquire s src (s.view t) a bs.length x ≤ src x ∧ src x ≤ s.latest x) :
      Step s (.load t a bs) (RA.load s t a bs src)
  | fence (s : State T) (t : T) : Step s (.fence t) (RA.fence s t)

/-- Typed requests and actual successful replies, using the existing Sail adapter. -/
def handler : Control.Handler x86Interface T (XEvent T) (State T) :=
  fun t c r e s s' => Control.Observes t c r e ∧ Step s e s'

def noEnv (_ _ : State T) : Prop := False

/-- Finite visible word, control endpoints and final partial byte memory. -/
def Runs (P : Control.Program x86Interface T Q) (q q' : Q) (m : Mem)
    (es : List (XEvent T)) (u : Mem) : Prop :=
  ∃ s, Visible.Runs (P.run handler noEnv) (q, initial m) es (q', s) ∧ finalMem s = u

end Silmaril.Machine.MemInterface.V2.Sail.RA

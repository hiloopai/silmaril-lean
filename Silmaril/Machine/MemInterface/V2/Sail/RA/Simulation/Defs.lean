module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs

/-!
# Numbered FIFO simulation

A plan annotates every pending TSO store with its future modification
timestamp. The shared front describes flushed bytes. Each FIFO overlay
bounds the corresponding thread view. These relations let extensions
reason at synchronization points between ordinary requests.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation

open Silmaril.X86.MemoryModel.Tso

variable {T : Type}

structure Slot where
  time : Nat
  entry : Nat × List Byte

abbrev Buffers (T : Type) := T → List Slot

def erase (m : Mem) (b : Buffers T) : XState T :=
  ⟨m, fun t => (b t).map Slot.entry⟩

def Ordered (k : Nat) (ws : List Slot) : Prop :=
  (∀ w ∈ ws, k < w.time) ∧ ws.Pairwise (fun w v => w.time < v.time)

structure Valid (k : Nat) (b : Buffers T) : Prop where
  ordered : ∀ t, Ordered k (b t)
  apart : ∀ t u, t ≠ u → ∀ w ∈ b t, ∀ v ∈ b u, w.time ≠ v.time

def bump (v : View) (w : Slot) : View :=
  advance v w.entry.1 w.entry.2 w.time

def overlay (v : View) (ws : List Slot) : View := ws.foldl bump v

-- A front specifies both the data and an upper bound on everything
-- that could be imported by reading from that data.
structure Front (r : State T) (g : View) (m : Mem) : Prop where
  live : ∀ x, r.history (g x) ≠ none
  data : atView r g = m
  past : ∀ y, released r (g y) ≤ g
  bound : g ≤ r.latest

structure Issued (r : State T) (g : View) (w : Slot) : Prop where
  msg : r.history w.time = some ⟨entryByte w.entry.1 w.entry.2, released r w.time⟩
  past : released r w.time ≤ bump g w
  bound : ∀ x, InSpan w.entry.1 w.entry.2.length x → w.time ≤ r.latest x

def Queue (r : State T) (g : View) : List Slot → Prop
  | [] => True
  | w :: ws => Issued r g w ∧ Queue r (bump g w) ws

-- All future timestamps in the history belong to outstanding stores.
-- Every latest byte is bounded by a shared or local front. On drainage
-- the latter collapse to the shared front, giving exact endpoint data.
structure Match (k : Nat) (m : Mem) (b : Buffers T) (r : State T) (g : View) : Prop where
  shared : Front r g m
  clock : ∀ x, g x ≤ k
  queue : ∀ t, Queue r g (b t)
  thread : ∀ t, r.view t ≤ overlay g (b t)
  barrier : r.fenceView ≤ g
  future : ∀ n, r.history n ≠ none → k < n → ∃ t w, w ∈ b t ∧ w.time = n
  latest : ∀ x, r.latest x ≤ g x ∨ ∃ t, r.latest x ≤ overlay g (b t) x

/-- A numbering above the committed clock with exactly the given FIFOs. -/
structure Fits (k : Nat) (b : Buffers T) (s : XState T) : Prop where
  erased : erase s.memory b = s
  valid : Valid k b

/-- Only finitely many threads have outstanding stores. -/
def FiniteBuffers (s : XState T) : Prop :=
  ∃ ts : List T, ∀ t, t ∉ ts → s.buffer t = []

/-- No buffered store in any thread covers this byte. -/
def Clear (s : XState T) (x : Nat) : Prop :=
  ∀ t w, w ∈ s.buffer t → ¬ InSpan w.1 w.2.length x

/-- Choose the new clock first. Given any numbering at the later
endpoint, reconstruct a compatible numbering at the earlier endpoint. -/
def Back (s u : XState T) (p : Nat → Buffers T → Nat → Buffers T → Prop) : Prop :=
  ∀ k, ∃ l, ∀ c, Fits l c u → ∃ b, Fits k b s ∧ p k b l c

/-- Under that numbering, matched RA states advance forwards. -/
def Move (s u : XState T) (rel : State T → State T → Prop) : Prop :=
  Back s u fun k b l c => ∀ r g, Match k s.memory b r g →
    ∃ r' g', Match l u.memory c r' g' ∧ g ≤ g' ∧ rel r r'

end Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation

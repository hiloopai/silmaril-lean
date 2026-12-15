module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Inclusion
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Simulation

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation

open Silmaril.X86.MemoryModel.Tso

variable {T : Type} {k : Nat} {b : Buffers T} {m : Mem} {r r' : State T} {g : View}

theorem stutter {s : XState T} : Move s s Eq :=
  Proofs.stutter

theorem compose {s v u : XState T} {p q rel : State T → State T → Prop}
    (first : Move s v p) (next : Move v u q)
    (combine : ∀ x y z, p x y → q y z → rel x z) : Move s u rel :=
  Proofs.compose first next combine

theorem empty_fit {s : XState T} (empty : ∀ t, s.buffer t = []) (k : Nat) :
    Fits k (fun _ => []) s :=
  Proofs.empty_fit empty k

theorem initial_match (fit : Fits 0 b (xembed m)) :
    Match 0 m b (initial m) (fun _ => 0) :=
  Proofs.initial_match fit

theorem drained_match {s : XState T} (fit : Fits k b s)
    (h : Match k s.memory b r g) (empty : ∀ t, s.buffer t = []) : finalMem r = s.memory :=
  Proofs.drained_match fit h empty

theorem empty_thread {s : XState T} {t : T} (fit : Fits k b s)
    (h : Match k s.memory b r g) (empty : s.buffer t = []) : r.view t ≤ g :=
  Proofs.empty_thread fit h empty

/-- Any byte free of pending stores agrees with the shared heap. -/
theorem clear_byte {s : XState T} {x : Nat} (fit : Fits k b s)
    (h : Match k s.memory b r g) (clear : Clear s x) :
    r.latest x = g x ∧ finalMem r x = s.memory x :=
  Proofs.clear_byte fit h clear

theorem change_view (h : Match k m b r g) (hist : r'.history = r.history)
    (lt : r'.latest = r.latest) (barrier : r'.fenceView = r.fenceView)
    (bound : ∀ t, r'.view t ≤ join (r.view t) g) : Match k m b r' g :=
  Proofs.change_view h hist lt barrier bound

/-- Space for a locked update when later slots have been numbered above the new clock. -/
theorem next_free (h : Match k m b r g) (valid : Valid (k + 1) b) :
    r.history (k + 1) = none :=
  Proofs.next_free h valid

variable [DecidableEq T] {v : XState T}

theorem flush {s u : XState T} (h : XFlush s u) : Move s u Eq :=
  Proofs.flush h

theorem flushes {s u : XState T} (h : XFlushes s u) : Move s u Eq :=
  Proofs.flushes h

/-- The full weak step includes any independent propagation on either side. -/
theorem ordinary {s u : XState T} {e : XEvent T} (h : XWeakStep s e u)
    (ok : ∀ t a xs ys, e ≠ .rmw t a xs ys) : Move s u (fun r r' => Step r e r') :=
  Proofs.ordinary h ok

/-- Immediate shared update with potentially distinct publication and issuer views. -/
theorem install (h : Match k m b r g) (valid : Valid (k + 1) b)
    (t : T) (a : Nat) (bs : List Byte) (pub : View)
    (hist : r'.history = Function.update r.history (k + 1) (some ⟨entryByte a bs, pub⟩))
    (lt : r'.latest = advance r.latest a bs (k + 1)) (barrier : r'.fenceView = r.fenceView)
    (past : pub ≤ advance g a bs (k + 1)) (bound : r'.view t ≤ advance g a bs (k + 1))
    (frame : ∀ j, j ≠ t → r'.view j = r.view j) :
    Match (k + 1) (writeMem m a bs) b r' (advance g a bs (k + 1)) :=
  Proofs.install h valid t a bs pub hist lt barrier past bound frame

theorem finite_step {s : XState T} {e : XEvent T} (h : XWeakStep s e v)
    (hs : FiniteBuffers s) : FiniteBuffers v :=
  RA.Proofs.finite_step h hs

theorem finite_flush {s : XState T} (h : XFlush s v) (hs : FiniteBuffers s) : FiniteBuffers v :=
  RA.Proofs.finite_flush h hs

/-- Any finitely supported endpoint can seed a backwards simulation. -/
theorem fit_exists (h : FiniteBuffers v) (k : Nat) : ∃ b, Fits k b v :=
  RA.Proofs.fit_exists h k

end Silmaril.Machine.MemInterface.V2.Sail.RA.Simulation

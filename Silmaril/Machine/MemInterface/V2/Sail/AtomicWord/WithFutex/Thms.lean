module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Restriction
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Safety
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Schedule

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord empty)
open CategoryTheory
open V2.X86 (x86Interface)

variable {T Q : Type} [DecidableEq T] {a : Addr} {m m' : Mem} {old : Word}

section Restriction

variable (M : Model T) (shared : M.base.State → Mem)

/-- Forget both command families and drop the slots. -/
@[expose] def project : (forget T).obj (extend M shared) ⟶ M.base :=
  Futex.project M.base shared

/-- An empty waiter table permits every original memory step. -/
@[expose] def lift : M.base ⟶ (forget T).obj (extend M shared) :=
  Futex.embed M.base shared

theorem lift_project : lift M shared ≫ project M shared = 𝟙 M.base := rfl

theorem memory_visible (P : Control.Program x86Interface T Q)
    (x y : Q × M.base.State) (es : List (XEvent T)) :
    Visible.Runs (run M shared (P.map (Extension.inl x86Interface ops)))
      (x.1, x.2, empty) (es.map Sum.inl) (y.1, y.2, empty) ↔
      Visible.Runs (P.run M.base.handle M.base.env) x es y :=
  Proofs.memory_visible M shared P x y es

/-- Threads waiting to resume cannot issue even an atomic operation. -/
theorem atomic_gate {t : T} {c : Cmd} {e : Event T} {s u : M.base.State × Futex.Slots T}
    (h : (extend M shared).handle t (.inr (.inl c)) old (.inr (.inl e)) s u) :
    s.2 t = .idle ∧ M.extra t c old e s.1 u.1 ∧ s.2 = u.2 := h

end Restriction

theorem extra_to_tso {t : T} {c : ops.Cmd} {r : ops.Reply c} {e : Extra T}
    {s u : Mem × Futex.Slots T} (h : (scModel T).extra t c r e s u) :
    (tsoModel T).extra t c r e (xembed s.1, s.2) (xembed u.1, u.2) :=
  Proofs.extra_to_tso h

/-- Empty buffers and unchanged wait slots realize both APIs on TSO. -/
@[expose] def scToTso : scModel T ⟶ tsoModel T where
  base := (Futex.scToTso T).base
  extra := fun h => extra_to_tso h

/-- A matching wait sees the value installed at the preceding linearization
point, including a writeback on CAS mismatch. -/
theorem pending_after {c : Cmd} {want : Word} {t : T} {w v : Futex.Slots T}
    (h : Update m c old m') (wait : Futex.Step m' w (.wait t c.addr want .pending) v) :
    want = c.next old :=
  Option.some.inj (wait.2.1.symm.trans h.after)

/-- Release before registration with no intervening word change. -/
theorem unlock_before_wait {t : T} {w : Futex.Slots T} (idle : w t = .idle)
    (h : Update m (unlock a) old m') :
    Futex.Step m' w (.wait t a 2 .mismatch) w ∧
      ∀ v, ¬ Futex.Step m' w (.wait t a 2 .pending) v :=
  ⟨⟨idle, ⟨0, h.after, by decide⟩, rfl⟩, fun _ g => (by decide : (2 : Word) ≠ 0) (pending_after h g)⟩

/-! ## Mutual exclusion for the fragment

Every thread runs `fragment` on the same word. There are no payload
operations or external writers. TSO starts with empty buffers.
-/

theorem sc_exclusive {q : T → PC} (h : Reaches (AtomicWord.scModel T) id a m q) : Exclusive q :=
  Proofs.sc_exclusive h

theorem tso_exclusive {q : T → PC} (h : Reaches (AtomicWord.tsoModel T) XState.memory a (xembed m) q) :
    Exclusive q :=
  Proofs.tso_exclusive h

theorem ra_exclusive {q : T → PC} (h : Reaches (AtomicWord.raModel T) RA.finalMem a (RA.initial m) q) :
    Exclusive q :=
  Proofs.ra_exclusive h

/-! ## Two-thread witnesses -/

theorem sc_handoff (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.scModel Bool) id a m u ∧ readWord u a = some 2 :=
  Proofs.sc_handoff free

theorem tso_handoff (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.tsoModel Bool) XState.memory a (xembed m) u ∧
      (∀ t, u.buffer t = []) ∧ readWord u.memory a = some 2 :=
  Proofs.tso_handoff free

theorem ra_handoff (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.raModel Bool) RA.finalMem a (RA.initial m) u ∧
      Ready a u ∧ readWord (RA.finalMem u) a = some 2 :=
  Proofs.ra_handoff free

/-- No memory-only SC control can reproduce this final heap with all extra
events dropped, even if allowed arbitrary private computation. -/
theorem sc_cannot_erase (free : readWord m a = some 0) :
    ∃ u, Handoff (AtomicWord.scModel Bool) id a m u ∧
      ∀ {Q : Type} (P : Control.Program x86Interface Bool Q) (q q' : Q),
        ¬ Visible.Runs (P.run Control.sc Control.noEnv) (q, m)
          (Extension.expand (fun _ => []) (Visible.events (schedule a))) (q', u) :=
  Proofs.sc_cannot_erase free

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex

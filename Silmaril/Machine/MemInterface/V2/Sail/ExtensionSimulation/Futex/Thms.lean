module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex

open Silmaril.X86.MemoryModel.Tso Sail.Futex

variable {T Q : Type} [DecidableEq T]
    {P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q}
    {q q' : Q} {m : Mem} {es : List (XEvent T ⊕ Event T)}

theorem sc_tso_clear {v : Mem × Slots T}
    (h : Visible.Runs (run (scModel T) id P) (q, scInitial m) es (q', v)) :
    Visible.Runs (clearRun P) (q, tsoInitial m) es (q', xembed v.1, v.2) :=
  Proofs.sc_tso_clear h

theorem clearRun_sub {v : XState T × Slots T}
    (h : Visible.Runs (clearRun P) (q, tsoInitial m) es (q', v)) :
    Visible.Runs (run (tsoModel T) XState.memory P) (q, tsoInitial m) es (q', v) :=
  Proofs.clearRun_sub h

theorem sc_tso {v : Mem × Slots T}
    (h : Visible.Runs (run (scModel T) id P) (q, scInitial m) es (q', v)) :
    Visible.Runs (run (tsoModel T) XState.memory P) (q, tsoInitial m) es (q', xembed v.1, v.2) :=
  clearRun_sub (sc_tso_clear h)

variable {words : Addr → Prop} {v : XState T × Slots T}

/-- The static rule may be checked on just the visible prefix. -/
theorem tso_ra (h : Visible.Runs (run (tsoModel T) XState.memory P)
    (q, tsoInitial m) es (q', v)) (ok : ∀ e ∈ es, Allowed words e) :
    ∃ w, Visible.Runs (run (raModel T) RA.finalMem P) (q, raInitial m) es (q', w) ∧
      v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) :=
  Proofs.tso_ra h ok

/-- No static reservation needed if the compared bytes are clear at each wait. -/
theorem tso_ra_clear (h : Visible.Runs (clearRun P) (q, tsoInitial m) es (q', v)) :
    ∃ w, Visible.Runs (run (raModel T) RA.finalMem P) (q, raInitial m) es (q', w) ∧
      v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) :=
  Proofs.tso_ra_clear h

theorem reserved_events (sep : Reserved words P)
    (h : Visible.Runs (run (tsoModel T) XState.memory P) (q, tsoInitial m) es (q', v)) :
    ∀ e ∈ es, Allowed words e :=
  Proofs.reserved_events sep h

/-- SC embeds in RA even with ordinary stores to the wait word. -/
theorem sc_ra {s : Mem × Slots T}
    (h : Visible.Runs (run (scModel T) id P) (q, scInitial m) es (q', s)) :
    ∃ w, Visible.Runs (run (raModel T) RA.finalMem P) (q, raInitial m) es (q', w) ∧
      s.2 = w.2 ∧ raFinal w s.1 := by
  obtain ⟨w, run, slots, finish⟩ := tso_ra_clear (sc_tso_clear h)
  exact ⟨w, run, slots, finish _ rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex

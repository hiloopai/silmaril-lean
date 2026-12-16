module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex

open Silmaril.X86.MemoryModel.Tso
open Sail.AtomicWord.WithFutex
open Sail.Futex (Slots scInitial tsoInitial raInitial tsoFinal raFinal)

variable {T Q : Type} [DecidableEq T] {words : Sail.Futex.Addr → Prop}
    {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    {q q' : Q} {m : Mem} {es : List (XEvent T ⊕ Extra T)}

theorem sc_tso {v : Mem × Slots T}
    (h : Visible.Runs (run (Sail.AtomicWord.scModel T) id P) (q, scInitial m) es (q', v)) :
    Visible.Runs (run (Sail.AtomicWord.tsoModel T) XState.memory P)
      (q, tsoInitial m) es (q', xembed v.1, v.2) :=
  Proofs.sc_tso h

theorem tso_ra {v : XState T × Slots T}
    (h : Visible.Runs (run (Sail.AtomicWord.tsoModel T) XState.memory P)
      (q, tsoInitial m) es (q', v)) (ok : ∀ e ∈ es, Allowed words e) :
    ∃ w, Visible.Runs (run (Sail.AtomicWord.raModel T) RA.finalMem P)
      (q, raInitial m) es (q', w) ∧ v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) :=
  Proofs.tso_ra h ok

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex

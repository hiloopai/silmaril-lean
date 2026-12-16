module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Updates

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord

open Silmaril.X86.MemoryModel.Tso
open Sail.AtomicWord

variable {T Q : Type} {words : Sail.Futex.Addr → Prop}
variable [DecidableEq T] {P : Control.Program iface T Q} {q q' : Q} {m : Mem}
    {es : List (XEvent T ⊕ Sail.AtomicWord.Event T)}

theorem sc_tso {v : Mem}
    (h : Visible.Runs (P.run (scModel T).handle Control.noEnv) (q, m) es (q', v)) :
    Visible.Runs (P.run (tsoModel T).handle XFlush) (q, xembed m) es (q', xembed v) :=
  Proofs.sc_tso h

theorem tso_ra {v : XState T}
    (h : Visible.Runs (P.run (tsoModel T).handle XFlush) (q, xembed m) es (q', v))
    (ok : ∀ e ∈ es, Allowed words e) :
    ∃ w, Visible.Runs (P.run (raModel T).handle RA.noEnv) (q, RA.initial m) es (q', w) ∧
      ((∀ t, v.buffer t = []) → RA.finalMem w = v.memory) :=
  Proofs.tso_ra h ok

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord

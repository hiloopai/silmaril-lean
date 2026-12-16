module

public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex

open Silmaril.X86.MemoryModel.Tso Sail.Mutex

variable {T Q : Type} [DecidableEq T] {P : Control.Program Sail.Mutex.interface T Q}
    {q q' : Q} {m : Mem} {es : List (WordEvent T)}

/-- The existing mutex morphism embeds both kinds of request at once. -/
theorem sc_tso {v : Mem × Locks T Unit}
    (h : Visible.Runs (P.run sc.handle sc.base.env) (q, scInitial m) es (q', v)) :
    Visible.Runs (P.run tso.handle tso.base.env) (q, tsoInitial m) es (q', xembed v.1, v.2) :=
  Sail.Mutex.of_sc h

/-- Match any successful prefix, including its residual control and ownership
table. If the source FIFOs have drained, the same witness matches the heap. -/
theorem tso_ra {v : XState T × Locks T Unit}
    (h : Visible.Runs (P.run tso.handle tso.base.env) (q, tsoInitial m) es (q', v)) :
    ∃ w, Visible.Runs (P.run ra.handle ra.base.env) (q, raInitial m) es (q', w) ∧
      v.2.owner = w.2.owner ∧ (∀ u, tsoFinal v u → raFinal w u) :=
  Proofs.tso_ra h

theorem sc_ra {v : Mem × Locks T Unit}
    (h : Visible.Runs (P.run sc.handle sc.base.env) (q, scInitial m) es (q', v)) :
    ∃ w, Visible.Runs (P.run ra.handle ra.base.env) (q, raInitial m) es (q', w) ∧
      v.2.owner = w.2.owner ∧ raFinal w v.1 := by
  obtain ⟨w, run, owner, finish⟩ := tso_ra (sc_tso h)
  exact ⟨w, run, owner, finish _ rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex

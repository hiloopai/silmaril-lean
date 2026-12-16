module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Atomic

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Proofs

open Silmaril.X86.MemoryModel.Tso
open Sail.AtomicWord ExtensionSimulation.Proofs
open ExtensionSimulation.Proofs (bytes)

variable {T Q : Type} {words : Sail.Futex.Addr → Prop}

private theorem lift {s v : XState T} {p rel : RA.State T → RA.State T → Prop}
    (h : (bytes words).Transfer s v p) (f : ∀ r u, p r u → rel r u) :
    (bytes words).Transfer s v rel := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨l, hl⟩ := h.2 k
  refine ⟨l, fun c hc => ?_⟩
  obtain ⟨b, hb, start⟩ := hl c hc
  refine ⟨b, hb, fun u g hm ha => ?_⟩
  obtain ⟨w, f', next, aux, step⟩ := start u g hm ha
  exact ⟨w, f', next, aux, f u w step⟩

variable [DecidableEq T] {P : Control.Program iface T Q} {q q' : Q} {m : Mem}
    {es : List (XEvent T ⊕ Sail.AtomicWord.Event T)}

private theorem steps (P : Control.Program iface T Q) :
    (bytes words).Steps (P.run (tsoModel T).handle XFlush) (P.run (raModel T).handle RA.noEnv)
      (Allowed words) := by
  intro q q' z s v tick ok
  cases z with
  | silent =>
    obtain ⟨ctrl, eq⟩ := tick
    change s = v at eq
    subst v
    exact (bytes words).keep (fun _ _ _ => ⟨ctrl, rfl⟩)
  | env => exact lift (propagate tick.2) (fun _ _ eq => ⟨tick.1, eq⟩)
  | effect t e =>
    obtain ⟨c, r, ctrl, call⟩ := tick
    have valid := ok e (List.mem_cons_self ..)
    rcases c with c | c <;> rcases e with e | e
    · exact lift (access call valid) (fun _ _ st => ⟨.inl c, r, ctrl, st⟩)
    · exact call.elim
    · exact call.elim
    · exact lift (atomic call valid) (fun _ _ st => ⟨.inr c, r, ctrl, st⟩)

public theorem sc_tso {v : Mem}
    (h : Visible.Runs (P.run (scModel T).handle Control.noEnv) (q, m) es (q', v)) :
    Visible.Runs (P.run (tsoModel T).handle XFlush) (q, xembed m) es (q', xembed v) :=
  Extension.Model.Hom.visible (M := ⟨_, (scModel T).handle, Control.noEnv⟩)
    (N := ⟨_, (tsoModel T).handle, XFlush⟩)
    ⟨scToTso.base.fn, Extension.Extended.Hom.handles scToTso, scToTso.base.steps⟩ P h

public theorem tso_ra {v : XState T}
    (h : Visible.Runs (P.run (tsoModel T).handle XFlush) (q, xembed m) es (q', v))
    (ok : ∀ e ∈ es, Allowed words e) :
    ∃ w, Visible.Runs (P.run (raModel T).handle RA.noEnv) (q, RA.initial m) es (q', w) ∧
      ((∀ t, v.buffer t = []) → RA.finalMem w = v.memory) := by
  obtain ⟨w, _, run, _, finish⟩ := (bytes words).replay (steps P) (u := RA.initial m)
    rfl rfl (initial_side words m) h ok
  exact ⟨w, run, finish⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Proofs

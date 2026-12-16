module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Atomic

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open Sail.AtomicWord.WithFutex ExtensionSimulation.Proofs
open Sail.Futex (Slots scInitial tsoInitial raInitial tsoFinal raFinal)

variable {T Q : Type} [DecidableEq T] {words : Sail.Futex.Addr → Prop}
    {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    {q q' : Q} {m : Mem} {es : List (XEvent T ⊕ Extra T)}

private theorem steps (P : Control.Program Sail.AtomicWord.WithFutex.interface T Q) :
    (parked words).Steps (run (Sail.AtomicWord.tsoModel T) XState.memory P)
      (run (Sail.AtomicWord.raModel T) RA.finalMem P) (Allowed words) := by
  rintro q q' z ⟨s, a⟩ ⟨v, d⟩ ⟨tick, gate⟩ ok
  cases z with
  | silent t =>
    obtain ⟨ctrl, eq⟩ := tick
    cases eq
    apply (parked words).keep
    intro u _ side
    exact ⟨⟨ctrl, rfl⟩, (congrFun side.2 t).symm.trans gate⟩
  | env =>
    obtain ⟨ctrl, prop, eq⟩ := tick
    change a = d at eq
    subst d
    exact lift_parked a (propagate prop) (fun _ _ eq => ⟨ctrl, by rw [eq]⟩)
  | effect t e =>
    obtain ⟨c, r, ctrl, h⟩ := tick
    have valid := ok e (List.mem_cons_self ..)
    rcases c with c | c <;> rcases e with e | e
    · obtain ⟨idle, plain, eq⟩ := h
      change a = d at eq
      subst d
      exact lift_parked a (access plain valid) (fun _ _ st => ⟨⟨.inl c, r, ctrl, idle, st, rfl⟩, trivial⟩)
    · exact h.elim
    · exact h.elim
    · rcases c with c | c <;> rcases e with e | e
      · obtain ⟨idle, atom, eq⟩ := h
        change a = d at eq
        subst d
        exact lift_parked a (atomic atom valid)
          (fun _ _ st => ⟨⟨.inr (.inl c), r, ctrl, idle, st, rfl⟩, trivial⟩)
      · exact h.elim
      · exact h.elim
      · exact futex h (.inl valid) (fun _ st => ⟨⟨.inr (.inr c), r, ctrl, st⟩, trivial⟩)

public theorem sc_tso {v : Mem × Slots T}
    (h : Visible.Runs (run (Sail.AtomicWord.scModel T) id P) (q, scInitial m) es (q', v)) :
    Visible.Runs (run (Sail.AtomicWord.tsoModel T) XState.memory P)
      (q, tsoInitial m) es (q', xembed v.1, v.2) := by
  refine map_visible (N := run (Sail.AtomicWord.tsoModel T) XState.memory P)
    (fun x => (x.1, scToTso.base.fn x.2)) ?_ h
  rintro x z y ⟨step, gate⟩
  cases z with
  | silent => exact ⟨⟨step.1, congrArg scToTso.base.fn step.2⟩, gate⟩
  | env => exact step.2.1.elim
  | effect =>
    obtain ⟨c, r, issue, call⟩ := step
    exact ⟨⟨c, r, issue, Extension.Extended.Hom.handles scToTso call⟩, trivial⟩

public theorem tso_ra {v : XState T × Slots T}
    (h : Visible.Runs (run (Sail.AtomicWord.tsoModel T) XState.memory P)
      (q, tsoInitial m) es (q', v)) (ok : ∀ e ∈ es, Allowed words e) :
    ∃ w, Visible.Runs (run (Sail.AtomicWord.raModel T) RA.finalMem P)
      (q, raInitial m) es (q', w) ∧ v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) := by
  obtain ⟨w, _, run, side, endpt⟩ := (parked words).replay (steps P) (u := raInitial m)
    rfl rfl ⟨initial_side words m, rfl⟩ h ok
  refine ⟨w, run, side.2, fun u final => ?_⟩
  change v.1 = xembed u at final
  change (∀ t, v.1.buffer t = []) → RA.finalMem w.1 = v.1.memory at endpt
  rw [final] at endpt
  exact endpt (fun _ => rfl)

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex.Proofs

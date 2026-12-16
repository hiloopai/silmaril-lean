module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Words

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Proofs

open Silmaril.X86.MemoryModel.Tso
open Sail.Futex ExtensionSimulation.Proofs

variable {T Q : Type} [DecidableEq T]
    {P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q}
    {q q' : Q} {m : Mem} {es : List (XEvent T ⊕ Event T)}

public theorem sc_tso_clear {v : Mem × Slots T}
    (h : Visible.Runs (run (scModel T) id P) (q, scInitial m) es (q', v)) :
    Visible.Runs (clearRun P) (q, tsoInitial m) es (q', xembed v.1, v.2) := by
  refine map_visible (N := clearRun P)
    (fun x => (x.1, (scToTso T).base.fn x.2)) ?_ h
  rintro x z y ⟨step, gate⟩
  cases z with
  | silent => exact ⟨⟨⟨step.1, congrArg (scToTso T).base.fn step.2⟩, gate⟩, trivial⟩
  | env => exact step.2.1.elim
  | effect t e =>
    obtain ⟨c, r, issue, call⟩ := step
    refine ⟨⟨⟨c, r, issue, Extension.Extended.Hom.handles (scToTso T) call⟩, trivial⟩, ?_⟩
    cases e with
    | inl => trivial
    | inr f =>
      cases f with
      | wait => exact fun _ _ _ _ h => by cases h
      | wake | resume => trivial

public theorem clearRun_sub {v : XState T × Slots T}
    (h : Visible.Runs (clearRun P) (q, tsoInitial m) es (q', v)) :
    Visible.Runs (run (tsoModel T) XState.memory P) (q, tsoInitial m) es (q', v) :=
  map_visible (L := clearRun P) (N := run (tsoModel T) XState.memory P) id (fun _ _ _ tick => tick.1) h

variable {words : Addr → Prop} {v : XState T × Slots T}

-- Only waits need a snapshot. Either the reservation invariant or a
-- dynamic absence of overlapping buffered writes suffices.
private theorem step {z : Control.Tick T (XEvent T ⊕ Event T)} {s : XState T × Slots T}
    (tick : (run (tsoModel T) XState.memory P).Tr (q, s) z (q', v))
    (ok : ∀ e ∈ Visible.events [z],
      Sum.elim (StoreSafe words) (fun f => WaitSafe words f ∨ ClearWait s.1 f) e) :
    (parked words).Transfer s v (After (run (raModel T) RA.finalMem P) q q' z) := by
  obtain ⟨s, a⟩ := s
  obtain ⟨v, d⟩ := v
  obtain ⟨tick, gate⟩ := tick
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
    · exact futex h valid (fun _ st => ⟨⟨.inr c, r, ctrl, st⟩, trivial⟩)

private theorem matched {L : Cslib.LTS (Q × (XState T × Slots T)) (Control.Tick T (XEvent T ⊕ Event T))}
    {allowed : XEvent T ⊕ Event T → Prop}
    (steps : (parked words).Steps L (run (raModel T) RA.finalMem P) allowed)
    (h : Visible.Runs L (q, tsoInitial m) es (q', v)) (ok : ∀ e ∈ es, allowed e) :
    ∃ w, Visible.Runs (run (raModel T) RA.finalMem P) (q, raInitial m) es (q', w) ∧
      v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) := by
  obtain ⟨w, _, run, side, endpt⟩ := (parked words).replay steps (u := raInitial m)
    rfl rfl ⟨initial_side words m, rfl⟩ h ok
  refine ⟨w, run, side.2, fun u final => ?_⟩
  change v.1 = xembed u at final
  change (∀ t, v.1.buffer t = []) → RA.finalMem w.1 = v.1.memory at endpt
  rw [final] at endpt
  exact endpt (fun _ => rfl)

public theorem tso_ra (h : Visible.Runs (run (tsoModel T) XState.memory P)
    (q, tsoInitial m) es (q', v)) (ok : ∀ e ∈ es, Allowed words e) :
    ∃ w, Visible.Runs (run (raModel T) RA.finalMem P) (q, raInitial m) es (q', w) ∧
      v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) := by
  refine matched (words := words) ?_ h ok
  intro a b z s v tick ok
  refine step tick (fun e mem => ?_)
  cases e with
  | inl => exact ok _ mem
  | inr => exact .inl (ok _ mem)

public theorem tso_ra_clear (h : Visible.Runs (clearRun P) (q, tsoInitial m) es (q', v)) :
    ∃ w, Visible.Runs (run (raModel T) RA.finalMem P) (q, raInitial m) es (q', w) ∧
      v.2 = w.2 ∧ (∀ u, tsoFinal v u → raFinal w u) := by
  refine matched (words := fun _ => False) (allowed := fun _ => True) ?_ h (fun _ _ => trivial)
  intro a b z s v tick _
  apply step tick.1
  intro e mem
  cases z with
  | silent | env => cases mem
  | effect t f =>
    have eq : e = f := List.mem_singleton.mp mem
    subst e
    cases f with
    | inl plain => cases plain <;> simp [StoreSafe]
    | inr f => exact .inr tick.2

public theorem reserved_events (sep : Reserved words P)
    (h : Visible.Runs (run (tsoModel T) XState.memory P) (q, tsoInitial m) es (q', v)) :
    ∀ e ∈ es, Allowed words e := by
  obtain ⟨zs, path, rfl⟩ := h
  generalize (q, tsoInitial m) = x at path
  generalize (q', v) = y at path
  induction path with
  | refl => simp [Visible.events]
  | @stepL x z a _ _ hz _ ih =>
    cases z with
    | silent | env => exact ih
    | effect t e =>
      rw [Visible.events, List.forall_mem_cons]
      refine ⟨?_, ih⟩
      obtain ⟨c, r, issue, call⟩ := hz.1
      rcases c with c | c <;> rcases e with e | e
      · exact sep.store issue call.2.1.1
      · exact call.elim
      · exact call.elim
      · cases call.1 with
        | wait => exact sep.wait issue
        | wake | resume => trivial

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Proofs

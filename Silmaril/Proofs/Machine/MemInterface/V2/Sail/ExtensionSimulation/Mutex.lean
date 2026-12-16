module

public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Schedule

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open Sail.Mutex RA.Simulation ExtensionSimulation.Proofs

variable {T Q : Type}

private def pairing : Pairing T (XState T × Locks T Unit) (RA.State T × Locks T Views) :=
  ⟨Prod.fst, Prod.fst, fun s u g => s.2.owner = u.2.owner ∧ ∀ j, u.2.published j ≤ g⟩

variable [DecidableEq T]

-- Each successful unlock publishes only flushed information. Acquiring
-- that view therefore preserves the bound by the issuer's FIFO overlay.
private theorem sync_match {k : Nat} {s : XState T} {b : Buffers T} {r : RA.State T} {g : RA.View}
    (fit : Fits k b s) (hm : Match k s.memory b r g) (t : T) (op : Op) (v : Views)
    (empty : s.buffer t = []) (past : ∀ j, v j ≤ g) :
    ∃ r' v', raSync t op r v r' v' ∧ Match k s.memory b r' g ∧ ∀ j, v' j ≤ g := by
  cases op with
  | lock i =>
    let r' := { r with view := Function.update r.view t (RA.join (r.view t) (v i)) }
    refine ⟨r', v, ⟨rfl, rfl⟩, change_view hm rfl rfl rfl ?_, past⟩
    intro j x
    by_cases eq : j = t
    · simpa [r', eq, RA.join] using max_le_max (le_refl (r.view t x)) (past i x)
    · simp [r', eq, RA.join]
  | unlock i =>
    let v' := Function.update v i (RA.join (v i) (r.view t))
    refine ⟨r, v', ⟨rfl, rfl⟩, hm, fun j x => ?_⟩
    by_cases eq : j = i
    · simpa [v', eq, RA.join] using max_le (past i x) (empty_thread fit hm empty x)
    · simpa [v', eq] using past j x

private theorem steps (P : Control.Program Sail.Mutex.interface T Q) :
    pairing.Steps (P.run tso.handle tso.base.env) (P.run ra.handle ra.base.env) (fun _ => True) := by
  rintro q q' z ⟨s, a⟩ ⟨v, d⟩ tick ok
  clear ok
  cases z with
  | silent t =>
    obtain ⟨ctrl, eq⟩ := tick
    cases eq
    exact pairing.keep (fun _ _ _ => ⟨ctrl, rfl⟩)
  | env =>
    obtain ⟨ctrl, prop, eq⟩ := tick
    change a = d at eq
    subst d
    apply pairing.lift (s := (s, a)) (v := (v, a)) (finite_flush prop) (flush prop)
    intro u _ _ _ side eq up
    exact ⟨u, eq, ⟨side.1, fun i => (side.2 i).trans up⟩, ctrl, rfl⟩
  | effect t event =>
    obtain ⟨cmd, reply, ctrl, h⟩ := tick
    cases cmd <;> cases event
    case inl.inr | inr.inl => exact h.elim
    case inl.inl c e =>
      obtain ⟨plain, eq⟩ := h
      change a = d at eq
      subst d
      apply pairing.lift (s := (s, a)) (v := (v, a)) (finite_step (weak plain)) (ordinaryMove plain)
      intro u _ r _ side step up
      exact ⟨(r, u.2), rfl, ⟨side.1, fun i => (side.2 i).trans up⟩,
        .inl c, reply, ctrl, ⟨plain.1, step⟩, rfl⟩
    case inr.inr op e =>
      obtain ⟨label, owner, empty, eq⟩ := h
      change v = s at eq
      subst v
      refine ⟨id, fun k => ⟨k, fun b fit => ⟨b, fit, fun u g hm side => ?_⟩⟩⟩
      obtain ⟨r, vs, vis, hm', past⟩ := sync_match fit hm t op u.2.published empty side.2
      have take : Transfer u.2.owner e d.owner := side.1 ▸ owner
      exact ⟨(r, ⟨d.owner, vs⟩), g, hm', ⟨rfl, past⟩, .inr op, reply, ctrl, label, take, vis⟩

public theorem tso_ra {P : Control.Program Sail.Mutex.interface T Q} {q q' : Q} {m : Mem}
    {es : List (WordEvent T)} {v : XState T × Locks T Unit}
    (h : Visible.Runs (P.run tso.handle tso.base.env) (q, tsoInitial m) es (q', v)) :
    ∃ w, Visible.Runs (P.run ra.handle ra.base.env) (q, raInitial m) es (q', w) ∧
      v.2.owner = w.2.owner ∧ (∀ u, tsoFinal v u → raFinal w u) := by
  obtain ⟨w, _, run, side, endpt⟩ := pairing.replay (steps P) (u := raInitial m)
    rfl rfl ⟨rfl, fun _ => le_rfl⟩ h (fun _ _ => trivial)
  refine ⟨w, run, side.1, fun u final => ?_⟩
  change v.1 = xembed u at final
  change (∀ t, v.1.buffer t = []) → RA.finalMem w.1 = v.1.memory at endpt
  rw [final] at endpt
  exact endpt (fun _ => rfl)

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex.Proofs

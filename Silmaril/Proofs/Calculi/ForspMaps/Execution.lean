module

public import Silmaril.Proofs.Calculi.ForspMaps.Machine
import Silmaril.Calculi.Forsp.Thms

public section
namespace Silmaril.Calculi.Forsp.Map.Proofs

variable {S D P W S' D' P' W' : Type} [DecidableEq S] [DecidableEq S']
variable {r : Rules S W} {t : Rules S' W'} {a : PrimSpec S D P W} {b : PrimSpec S' D' P' W'}
variable {f : Map S D P W S' D' P' W'}
variable {c : ListConfig S D P W} {u : ListResult S D P W} {v : ListResult S' D' P' W'}

theorem stepMap (hr : f.Respects r t) (hp : f.Preserves a b) (hu : Step r a c u) :
    Step t b (f.config c) (f.result u) := by
  have d' := dispatchMap hr c
  cases d : dispatch r c with
  | transition z =>
    rw [d, Dispatch.map_transition] at d'
    exact (step_transition_iff d').mpr (congrArg f.result ((step_transition_iff d).mp hu))
  | request p rest =>
    rw [d, Dispatch.map_request] at d'
    obtain ⟨z, hz, rfl⟩ := (step_request_iff d).mp hu
    exact (step_request_iff d').mpr ⟨_, hp _ _ _ hz, resumeMap f rest c.kont z⟩

theorem stepLift (hr : f.Respects r t) (hl : f.Lifts a b) (hv : Step t b (f.config c) v) :
    ∃ u, Step r a c u ∧ f.result u = v := by
  have d' := dispatchMap hr c
  cases d : dispatch r c with
  | transition z =>
    rw [d, Dispatch.map_transition] at d'
    exact ⟨z, (step_transition_iff d).mpr rfl, (step_transition_iff d').mp hv⟩
  | request p rest =>
    rw [d, Dispatch.map_request] at d'
    obtain ⟨y, hy, rfl⟩ := (step_request_iff d').mp hv
    obtain ⟨x, hx, rfl⟩ := hl _ _ _ hy
    exact ⟨_, (step_request_iff d).mpr ⟨x, hx, rfl⟩, (resumeMap f rest c.kont x).symm⟩

variable {n : Nat}

theorem runsMap (hr : f.Respects r t) (hp : f.Preserves a b) (hu : Runs r a n c u) :
    Runs t b n (f.config c) (f.result u) := by
  induction hu with
  | zero => exact .zero
  | done h => exact .done (stepMap hr hp h)
  | error h => exact .error (stepMap hr hp h)
  | step h _ ih => exact .step (stepMap hr hp h) ih

private theorem moreLift (hr : f.Respects r t) (hl : f.Lifts a b) {d : ListConfig S' D' P' W'}
    (hv : Step t b (f.config c) (.more d)) : ∃ x, Step r a c (.more x) ∧ f.config x = d := by
  obtain ⟨u, hu, he⟩ := stepLift hr hl hv
  cases u with
  | more x => exact ⟨x, hu, Result.more.inj he⟩
  | done | error => contradiction

theorem runsLift (hr : f.Respects r t) (hl : f.Lifts a b) (hv : Runs t b n (f.config c) v) :
    ∃ u, Runs r a n c u ∧ f.result u = v := by
  generalize he : f.config c = d at hv
  induction hv generalizing c with
  | zero => exact ⟨_, .zero, congrArg Result.more he⟩
  | done h | error h =>
    obtain ⟨u, hu, he'⟩ := stepLift hr hl (he ▸ h)
    exact ⟨u, hu.single, he'⟩
  | step h _ ih =>
    obtain ⟨x, hx, he'⟩ := moreLift hr hl (he ▸ h)
    obtain ⟨u, hu, he''⟩ := ih he'
    exact ⟨u, .step hx hu, he''⟩

/-- Follow a particular infinite target execution. At each index the
source configuration carries the equality needed to lift the next step. -/
theorem divergesLift (hr : f.Respects r t) (hl : f.Lifts a b)
    (hv : Diverges t b (f.config c)) : Diverges r a c := by
  obtain ⟨path, h₀, hs⟩ := hv
  let Fiber (i : Nat) := {x : ListConfig S D P W // f.config x = path i}
  have next (i : Nat) (x : Fiber i) : ∃ y : Fiber (i + 1), Step r a x.val (.more y.val) := by
    obtain ⟨y, hy, he⟩ := moreLift hr hl (x.property ▸ hs i)
    exact ⟨⟨y, he⟩, hy⟩
  let lift : (i : Nat) → Fiber i :=
    Nat.rec ⟨c, h₀.symm⟩ (fun i x => (next i x).choose)
  exact ⟨fun i => (lift i).val, rfl, fun i => (next i (lift i)).choose_spec⟩

end Silmaril.Calculi.Forsp.Map.Proofs

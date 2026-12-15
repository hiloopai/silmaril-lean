module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs
import Silmaril.Wasm.Execution.Core.Entry.Thms
import Silmaril.Wasm.Execution.Core.SpecProfile
import Silmaril.Wasm.Execution.Core.InstantiationMono
import Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det
variable {H Q A : Type} {P : Profile} {host : HostSemantics H} {mi : ModuleInst}
  {s t u : Store H} {q : Request} {a : Nat} {o : GrowOracle} {r r' : Reply}

theorem admitted_iff (ok : Admitted mi s q a) :
    Call P host mi s q t r ↔ ∃ final res,
      Entry.Finishes P host (Core.invoke s a q.args) final res ∧ t = final.store ∧ r = .done res := by
  constructor
  · intro h
    cases h with
    | reject bad => exact (bad ⟨a, ok⟩).elim
    | invoke ha run =>
      cases Option.some.inj (ok.1.symm.trans ha.1)
      exact ⟨_, _, run, rfl, rfl⟩
  · rintro ⟨_, _, run, rfl, rfl⟩
    exact .invoke ok run

theorem unique (h : Call (profile o) noHost mi s q t r)
    (h' : Call (profile o) noHost mi s q u r') : t = u ∧ r = r' := by
  cases h with
  | reject bad =>
    cases h' with
    | reject _ => exact ⟨rfl, rfl⟩
    | invoke ha _ => exact (bad ⟨_, ha⟩).elim
  | invoke ha run =>
    obtain ⟨_, _, run', rfl, rfl⟩ := (admitted_iff ha).mp h'
    obtain ⟨rfl, rfl⟩ := Entry.finishes_unique run run'
    exact ⟨rfl, rfl⟩

theorem view_unique {encode : Q → Request} {observe : Q → Store H → Reply → A}
    {x : Q} {b c : A} (h : view (Call (profile o) noHost mi) encode observe s x t b)
    (h' : view (Call (profile o) noHost mi) encode observe s x u c) : t = u ∧ b = c := by
  obtain ⟨_, call, rfl⟩ := h
  obtain ⟨_, call', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := unique call call'
  exact ⟨rfl, rfl⟩

theorem not_diverges (ok : Admitted mi s q a) (h : Call (profile o) noHost mi s q t r) :
    ¬ Diverges (profile o) noHost (Core.invoke s a q.args) := by
  obtain ⟨_, res, run, _⟩ := (admitted_iff ok).mp h
  exact Intrinsic.noHost_not_diverges_of_normal_form run.1
    (fun _ => Exec.BehaviourRefinement.not_step_of_terminal ⟨res, run.2⟩)

theorem permitted (nd : Bool) (h : Call (profile o) host mi s q t r) :
    Call (Profile.spec nd {}) host mi s q t r := by
  cases h with
  | reject bad => exact .reject bad
  | invoke ha run => exact .invoke ha ⟨run.1.deterministic_refines_spec nd, run.2⟩

theorem loaded_permitted {input : Entry.ModuleInput H} {ready : Entry.Ready H}
    (nd : Bool) (h : Loaded (profile o) host input ready) :
    Loaded (Profile.spec nd {}) host input ready := by
  obtain ⟨source, final, inst, run, eq⟩ := h.initialized
  exact ⟨h.before, h.valid,
    ⟨source, final, Instantiate.mono (fun steps => steps.deterministic_refines_spec nd) inst,
      ⟨run.1.deterministic_refines_spec nd, run.2⟩, eq⟩, h.after⟩

theorem of_runs_or_diverges {S : Type} {f : Transition S Q A} {R : S → Store H → Prop}
    {encode : Q → Request} {observe : Q → Store H → Reply → A}
    (complete : ∀ {x s}, R x s → ∀ q, (∃ y b, f x q y b) ∨
      ∃ a, Admitted mi s (encode q) a ∧ Diverges (profile o) noHost (Core.invoke s a (encode q).args))
    (forth : ∀ {x s q y b}, R x s → f x q y b →
      ∃ t, view (Call (profile o) noHost mi) encode observe s q t b ∧ R y t) :
    Exact f (view (Call (profile o) noHost mi) encode observe) R := by
  refine ⟨forth, ?_⟩
  intro x s q t b hr step
  rcases complete hr q with ⟨y, c, h⟩ | ⟨_, ok, loop⟩
  · obtain ⟨_, call, post⟩ := forth hr h
    obtain ⟨rfl, rfl⟩ := view_unique call step
    exact ⟨y, h, post⟩
  · obtain ⟨_, call, _⟩ := step
    exact (not_diverges ok call loop).elim

end Silmaril.Wasm.Execution.ForthEngine.Session.Proofs

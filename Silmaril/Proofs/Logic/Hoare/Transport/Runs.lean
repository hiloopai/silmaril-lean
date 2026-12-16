module

public import Silmaril.Logic.Hoare.Transport.Observations

public section

namespace Silmaril.Logic.Hoare.Transport.Proofs

open Typed Silmaril.Semantics.Operational

variable {C D A B S T E F X Y : Type*}
  {M : HasRuns (C × A) S E X} {N : HasRuns (D × B) T F Y}
  {c : C} {d : D} {a : A} {b : B} {ret : Y → X} {q : Set X}

private theorem accepts {obs : RunObservation F Y} :
    Runs.returns (ret ⁻¹' q) obs ↔ ∃ x ∈ q, terminalView ret obs = some (.returned x) := by
  rcases obs with ⟨trace, (⟨(y | _)⟩ | _ | _)⟩ | _
  all_goals simp [Runs.returns, terminalView, Outcome.map]

theorem liberal
    (entry : (∃ s, M.initial (c, a) s) → ∃ t, N.initial (d, b) t)
    (ub : N.toHasOpSem.UBReachable (d, b) → M.toHasOpSem.UBReachable (c, a))
    (cover : N.raw (terminalView ret) (d, b) ⊆ M.completed (terminalView id) (c, a))
    (h : Runs.liberal M c q a) : Runs.liberal N d (ret ⁻¹' q) b := by
  refine ⟨entry h.1, fun e => h.2.1 (ub e), ?_⟩
  intro log out ho
  obtain e | ⟨obs, hm, hv⟩ := cover ⟨_, ho, rfl⟩
  · exact (h.2.1 e).elim
  rcases obs with ⟨trace, (⟨o⟩ | _ | _)⟩ | _
  · obtain ⟨x, hx, eq⟩ := (accepts (ret := id)).mp (h.2.2 trace o hm)
    exact accepts.mpr ⟨x, hx, hv.symm.trans eq⟩
  all_goals cases hv

theorem total
    (entry : (∃ s, M.initial (c, a) s) → ∃ t, N.initial (d, b) t)
    (ub : N.toHasOpSem.UBReachable (d, b) → M.toHasOpSem.UBReachable (c, a))
    (cover : N.raw (terminalView ret) (d, b) ⊆ M.completed (terminalView id) (c, a))
    (h : a ∈ (show Set A from Plain.wp (Runs.logic M) c q)) :
    b ∈ (show Set B from Plain.wp (Runs.logic N) d (ret ⁻¹' q)) := by
  obtain ⟨he, hu, hall⟩ := (Runs.mem_wp M).mp h
  refine (Runs.mem_wp N).mpr ⟨entry he, fun e => hu (ub e), ?_⟩
  intro obs ho
  obtain e | ⟨other, hm, hv⟩ := cover ⟨_, ho, rfl⟩
  · exact (hu e).elim
  obtain ⟨x, hx, eq⟩ := (accepts (ret := id)).mp (hall other hm)
  exact accepts.mpr ⟨x, hx, hv.symm.trans eq⟩

end Silmaril.Logic.Hoare.Transport.Proofs

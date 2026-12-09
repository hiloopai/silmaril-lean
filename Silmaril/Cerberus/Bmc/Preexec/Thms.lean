module

public import Silmaril.Cerberus.Bmc.Preexec.Defs

/-! # Guarded pre-execution extraction theorems -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Preexec

variable {σ : Type}

/-- Guarding preserves an action's symbolic ID and polarity. -/
theorem guardAction_id (g : Guard σ) (a : Action σ) :
    (guardAction g a).id = a.id := rfl

theorem guardAction_polarity (g : Guard σ) (a : Action σ) :
    (guardAction g a).polarity = a.polarity := rfl

/-- The upstream guard operation conjoins the new guard on the left. -/
theorem guardAction_guard (g : Guard σ) (a : Action σ) (v : σ) :
    (guardAction g a).guard v = (g v && a.guard v) := rfl

/-- Nested branch guards evaluate as conjunctions. -/
theorem guardAction_nested (g h : Guard σ) (a : Action σ) (v : σ) :
    (guardAction h (guardAction g a)).guard v = (h v && g v && a.guard v) := by
  simp [guardAction, Bool.and_assoc]

/-- `guard_preexec` leaves initial actions in the retained initial partition. -/
theorem guardPreexec_initial (g : Guard σ) (p : Preexecution σ) :
    (guardPreexec g p).initialActions = p.initialActions := rfl

/-- `guard_preexec` only maps ordinary actions, as in the upstream helper. -/
theorem guardPreexec_actions (g : Guard σ) (p : Preexecution σ) :
    (guardPreexec g p).actions = p.actions.map (guardAction g) := rfl

/-- Stable IDs survive guard conjoining. -/
theorem guardPreexec_ids (g : Guard σ) (p : Preexecution σ) :
    ids (guardPreexec g p) = ids p := by
  simp [ids, allActions, guardPreexec, guardAction]

/-- Guarding does not change any stored primitive relation. -/
theorem guardPreexec_rawEdges (g : Guard σ) (p : Preexecution σ) (r : RawPrimitive) :
    (guardPreexec g p).rawEdges r = p.rawEdges r := by
  cases r <;> rfl

theorem activeB_iff (p : Preexecution σ) (v : σ) (id : ActionId) :
    activeB p v id = true ↔ Active p v id := by
  simp [activeB, Active]

/-- Characterize activity directly from the original partitions and guards. -/
theorem guardPreexec_active_iff (g : Guard σ) (p : Preexecution σ) (v : σ) (id : ActionId) :
    Active (guardPreexec g p) v id ↔
      (∃ a ∈ p.initialActions, a.id = id ∧ a.guard v = true) ∨
      (g v = true ∧ ∃ a ∈ p.actions, a.id = id ∧ a.guard v = true) := by
  simp only [← activeB_iff, activeB, allActions, guardPreexec, List.any_append, List.any_map]
  by_cases h : g v = true <;> simp [guardAction, h]

/-- The executable endpoint-filtered relation is equivalent to the independently stated
pointwise relation, under a supplied valuation. -/
theorem guardedB_iff (p : Preexecution σ) (es : Edges) (v : σ)
    (a b : ActionId) :
    guardedB p es v a b = true ↔ Guarded p es v a b := by
  simp [guardedB, Guarded, activeB_iff, rawB, Raw, and_assoc]

/-- Membership in the intermediate diagnostic view is exactly pointwise visibility. -/
theorem mem_diagnosticB_iff (p : Preexecution σ) (es : Edges) (v : σ)
    (visible : ActionId → Bool) (a b : ActionId) :
    (a, b) ∈ diagnosticB p es v visible ↔ Visible p es v (fun id => visible id = true) a b := by
  simp [diagnosticB, Visible, Guarded, Raw, activeB_iff, and_assoc, and_left_comm, and_comm]

end Silmaril.Cerberus.Bmc.Preexec

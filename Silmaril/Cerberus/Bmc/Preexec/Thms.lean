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
theorem guardPreexec_initial (g : Guard σ) (p : PreexecDoc σ) :
    (guardPreexec g p).initialActions = p.initialActions := rfl

/-- `guard_preexec` only maps ordinary actions, as in the upstream helper. -/
theorem guardPreexec_actions (g : Guard σ) (p : PreexecDoc σ) :
    (guardPreexec g p).actions = p.actions.map (guardAction g) := rfl

/-- Stable IDs and raw edges survive guard conjoining. -/
theorem guardPreexec_ids (g : Guard σ) (p : PreexecDoc σ) :
    ids (guardPreexec g p) = ids p := by
  simp [ids, allActions, guardPreexec, guardAction]

/-- The executable endpoint-filtered relation is equivalent to the independently stated
pointwise relation, under a supplied valuation. -/
theorem guardedB_iff (p : PreexecDoc σ) (es : Edges) (v : σ)
    (a b : ActionId) :
    guardedB p es v a b = true ↔ Guarded p es v a b := by
  simp [guardedB, Guarded, activeB, Active, rawB, Raw, List.any_eq_true,
    Bool.and_eq_true, and_left_comm, and_comm]


end Silmaril.Cerberus.Bmc.Preexec

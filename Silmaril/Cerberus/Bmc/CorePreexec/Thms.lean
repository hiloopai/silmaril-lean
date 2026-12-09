module

public import Silmaril.Cerberus.Bmc.CorePreexec.Defs
import Silmaril.Proofs.Cerberus.Bmc.CorePreexec.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CorePreexec

open Preexec

variable {σ : Type}

theorem mem_ids (e : Body σ) (i : ActionId) : i ∈ e.orderPlan.ids ↔ e.Present i :=
  Proofs.Cerberus.Bmc.CorePreexec.mem_ids e i

theorem mem_positive (e : Body σ) (i : ActionId) : i ∈ e.orderPlan.positive ↔ e.Positive i :=
  Proofs.Cerberus.Bmc.CorePreexec.mem_positive e i

theorem mem_order (e : Body σ) (i j : ActionId) : (i, j) ∈ e.orderPlan.order ↔ e.Before i j :=
  Proofs.Cerberus.Bmc.CorePreexec.mem_order e i j

/-- Every emitted action has a thread tag, in the same order as the emitted actions. -/
theorem layout_ids (e : Body σ) (tid next : ThreadId) :
    (e.layout tid next).tags.map Prod.fst = e.lowerActions.map Action.id :=
  Proofs.Cerberus.Bmc.CorePreexec.layout_ids e tid next

theorem layout_next (e : Body σ) (tid next : ThreadId) :
    (e.layout tid next).next = next + e.freshCount :=
  Proofs.Cerberus.Bmc.CorePreexec.layout_next e tid next

/-- Child keys are exactly the fresh interval, so no parent entry is overwritten. -/
theorem layout_parent_keys (e : Body σ) (tid next : ThreadId) :
    (e.layout tid next).parents.map Prod.fst = List.range' next e.freshCount :=
  Proofs.Cerberus.Bmc.CorePreexec.layout_parent_keys e tid next

theorem layout_parent_keys_unique (e : Body σ) (tid next : ThreadId) :
    ((e.layout tid next).parents.map Prod.fst).Nodup := by
  rw [layout_parent_keys]; exact List.nodup_range'

/-- This fragment emits only procedure-body actions, not global initializers. -/
theorem initial_empty (e : Body σ) (deps : DependencyCandidates) :
    (e.sourceInput deps).build.initialActions = [] :=
  Proofs.Cerberus.Bmc.CorePreexec.initial_empty e deps

theorem active_build (e : Body σ) (deps : DependencyCandidates) (v : σ) (i : ActionId) :
    Active (e.sourceInput deps).build v i ↔ e.ActiveAt v i :=
  Proofs.Cerberus.Bmc.CorePreexec.active_build e deps v i

theorem po_build (e : Body σ) (deps : DependencyCandidates) (i j : ActionId) :
    (i, j) ∈ (e.sourceInput deps).build.po ↔
      e.Before i j ∧ (e.sourceInput deps).threadOf i = (e.sourceInput deps).threadOf j :=
  Proofs.Cerberus.Bmc.CorePreexec.po_build e deps i j

theorem asw_build (e : Body σ) (deps : DependencyCandidates) (i j : ActionId) :
    let s := e.sourceInput deps
    (i, j) ∈ s.build.asw ↔ e.Before i j ∧
      (s.parent (s.threadOf i) = some (s.threadOf j) ∨ s.parent (s.threadOf j) = some (s.threadOf i)) :=
  Proofs.Cerberus.Bmc.CorePreexec.asw_build e deps i j

/-- Success checks uniqueness and returns exactly the partitioned source-shaped input. -/
theorem generate_eq_some (e : Body σ) (deps : DependencyCandidates) (p : Preexecution σ) :
    generate e deps = some p ↔ p = (e.sourceInput deps).build ∧ idsUnique p :=
  Proofs.Cerberus.Bmc.CorePreexec.generate_eq_some e deps p

end Silmaril.Cerberus.Bmc.CorePreexec

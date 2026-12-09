module

public import Silmaril.Cerberus.Bmc.CorePreexec.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CorePreexec

open Silmaril.Cerberus.Bmc.Preexec
open Silmaril.Cerberus.Bmc.CorePreexec

variable {σ : Type}

private theorem mem_cross (xs ys : List ActionId) (i j : ActionId) :
    (i, j) ∈ cross xs ys ↔ i ∈ xs ∧ j ∈ ys := by
  simp [cross, List.mem_flatMap, List.mem_map]

theorem mem_ids (e : Body σ) (i : ActionId) : i ∈ e.orderPlan.ids ↔ e.Present i := by
  induction e <;> simp_all [Body.orderPlan, Body.Present, OrderPlan.join]

theorem mem_positive (e : Body σ) (i : ActionId) :
    i ∈ e.orderPlan.positive ↔ e.Positive i := by
  induction e with
  | pure => simp [Body.orderPlan, Body.Positive]
  | action a => simp [Body.orderPlan, Body.Positive]
  | branch _ _ _ _ hl hr | par _ _ hl hr => simp [Body.orderPlan, Body.Positive, OrderPlan.join, hl, hr]
  | seq m _ l r hl hr => cases m <;> simp [Body.orderPlan, Body.Positive, mem_ids, hl, hr]

theorem mem_order (e : Body σ) (i j : ActionId) : (i, j) ∈ e.orderPlan.order ↔ e.Before i j := by
  induction e with
  | pure | action => simp [Body.orderPlan, Body.Before]
  | branch _ _ _ _ hl hr | par _ _ hl hr => simp [Body.orderPlan, Body.Before, OrderPlan.join, hl, hr]
  | seq m _ _ _ hl hr => cases m <;>
      simp [Body.orderPlan, Body.Before, mem_cross, mem_ids, mem_positive, hl, hr]

private def activeIn (as : List (Action σ)) (v : σ) (i : ActionId) : Prop :=
  ∃ a ∈ as, a.id = i ∧ a.guard v = true

private theorem activeIn_append (xs ys : List (Action σ)) (v : σ) (i : ActionId) :
    activeIn (xs ++ ys) v i ↔ activeIn xs v i ∨ activeIn ys v i := by
  simp [activeIn, or_and_right, exists_or]

private theorem activeIn_guard (xs : List (Action σ)) (g : Guard σ) (v : σ) (i : ActionId) :
    activeIn (xs.map (guardAction g)) v i ↔ g v = true ∧ activeIn xs v i := by
  have check (ls : List (Action σ)) :
      activeIn ls v i ↔ (ls.any fun a => a.id == i && a.guard v) = true := by simp [activeIn]
  simp only [check, List.any_map]
  by_cases h : g v = true <;> simp [guardAction, h]

private theorem activeIn_lowerActions (e : Body σ) (v : σ) (i : ActionId) :
    activeIn e.lowerActions v i ↔ e.ActiveAt v i := by
  induction e with
  | pure | action => simp [activeIn, Body.lowerActions, Body.ActiveAt]
  | branch _ _ _ _ hl hr | seq _ _ _ _ hl hr | par _ _ hl hr =>
      simp [Body.lowerActions, Body.ActiveAt, activeIn_append, activeIn_guard, hl, hr]

theorem layout_ids (e : Body σ) (tid next : ThreadId) :
    (e.layout tid next).tags.map Prod.fst = e.lowerActions.map Action.id := by
  induction e generalizing tid next <;>
    simp_all [Body.layout, Body.lowerActions, Layout.join, List.map_map, Function.comp_def, guardAction]

theorem layout_next (e : Body σ) (tid next : ThreadId) :
    (e.layout tid next).next = next + e.freshCount := by
  induction e generalizing tid next <;>
    simp_all [Body.layout, Body.freshCount, Layout.join, Nat.add_assoc]

private theorem range_cons (start count : Nat) :
    start :: List.range' (start + 1) count = List.range' start (1 + count) := by
  rw [Nat.add_comm 1 count]; rfl

theorem layout_parent_keys (e : Body σ) (tid next : ThreadId) :
    (e.layout tid next).parents.map Prod.fst = List.range' next e.freshCount := by
  induction e generalizing tid next with
  | pure | action => rfl
  | branch _ _ _ _ hl hr | seq _ _ _ _ hl hr =>
      simp [Body.layout, Body.freshCount, Layout.join, hl, hr, layout_next]
  | par l r hl hr =>
      simp only [Body.layout, Body.freshCount, List.map_append, List.map_cons, hl, hr, layout_next]
      rw [range_cons, range_cons]
      simp [Nat.add_assoc]

theorem initial_empty (e : Body σ) (deps : DependencyCandidates) :
    (e.sourceInput deps).build.initialActions = [] := by
  simp [Body.sourceInput, SourceInput.build]

theorem active_build (e : Body σ) (deps : DependencyCandidates) (v : σ) (i : ActionId) :
    Active (e.sourceInput deps).build v i ↔ e.ActiveAt v i := by
  rw [← activeIn_lowerActions]
  simp [Active, allActions, SourceInput.build, Body.sourceInput, activeIn]

theorem po_build (e : Body σ) (deps : DependencyCandidates) (i j : ActionId) :
    (i, j) ∈ (e.sourceInput deps).build.po ↔
      e.Before i j ∧ (e.sourceInput deps).threadOf i = (e.sourceInput deps).threadOf j := by
  let s := e.sourceInput deps
  change (i, j) ∈ e.orderPlan.order.filter (fun (a, b) => s.threadOf a == s.threadOf b) ↔ _
  simp [mem_order, s]

theorem asw_build (e : Body σ) (deps : DependencyCandidates) (i j : ActionId) :
    let s := e.sourceInput deps
    (i, j) ∈ s.build.asw ↔ e.Before i j ∧
      (s.parent (s.threadOf i) = some (s.threadOf j) ∨ s.parent (s.threadOf j) = some (s.threadOf i)) := by
  let s := e.sourceInput deps
  change (i, j) ∈ e.orderPlan.order.filter (fun (a, b) =>
    s.parent (s.threadOf a) == some (s.threadOf b) || s.parent (s.threadOf b) == some (s.threadOf a)) ↔ _
  simp [mem_order, s]

theorem generate_eq_some (e : Body σ) (deps : DependencyCandidates) (p : Preexecution σ) :
    generate e deps = some p ↔ p = (e.sourceInput deps).build ∧ idsUnique p := by
  by_cases h : (ids (e.sourceInput deps).build).Nodup
  · simp [generate, h, idsUnique, eq_comm]; rintro rfl; exact h
  · simp [generate, h, idsUnique]; rintro rfl; exact h

end Silmaril.Proofs.Cerberus.Bmc.CorePreexec

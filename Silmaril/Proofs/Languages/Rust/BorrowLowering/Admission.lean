module

public import Silmaril.Languages.Rust.BorrowLowering.Defs
import all Silmaril.Languages.Rust.BorrowLowering.Defs
-- Unfold only the public root and admission definitions of the pinned model.
import all Silmaril.Semantics.Rust.TreeBorrows.Defs

public section

namespace Silmaril.Proofs.Languages.Rust.BorrowLowering

open Silmaril.Languages.Rust Silmaril.Languages.Rust.BorrowLowering
open Silmaril.Semantics.Rust

private def Scoped (ctx : Context) : Prop :=
  0 < ctx.nextTag ∧
    ∀ name tag, ctx.lookup name = some (.reference tag) → tag.getLastD 0 < ctx.nextTag

private theorem initial_scoped (binder : Binder) : Scoped (Context.initial binder) := by
  refine ⟨Nat.zero_lt_succ 0, ?_⟩
  intro name tag h
  simp only [Context.lookup, Context.initial, List.find?_cons, List.find?_nil] at h
  split at h <;> cases h

private theorem bind_scoped {ctx : Context} (h : Scoped ctx) (binder : Binder)
    (parent : TreeBorrows.Tag) : Scoped (ctx.bindReference binder parent) := by
  refine ⟨Nat.zero_lt_succ _, ?_⟩
  intro name tag found
  simp only [Context.lookup, Context.bindReference, List.find?_cons] at found
  split at found
  · simp only [Option.map_some, Option.some.injEq, Local.reference.injEq] at found
    subst tag
    exact List.getLastD_concat ▸ Nat.lt_succ_self _
  · exact Nat.lt_trans (h.2 name tag found) (Nat.lt_succ_self _)

private theorem reference_scoped {ctx : Context} (h : Scoped ctx) {expr : Expr}
    {tag : TreeBorrows.Tag} (resolved : resolveReference ctx expr = .ok tag) :
    tag.getLastD 0 < ctx.nextTag := by
  unfold resolveReference at resolved
  split at resolved
  · split at resolved
    next _ _ found =>
      cases resolved
      exact h.2 _ tag found
    all_goals contradiction
  · contradiction

private theorem place_scoped {ctx : Context} (h : Scoped ctx) {expr : Expr}
    {tag : TreeBorrows.Tag} (resolved : resolvePlace ctx expr = .ok tag) :
    tag.getLastD 0 < ctx.nextTag := by
  unfold resolvePlace at resolved
  split at resolved
  · split at resolved
    · cases resolved
      simpa [TreeBorrows.Tag.root] using h.1
    all_goals contradiction
  · exact reference_scoped h resolved
  · contradiction

private theorem mapM_projectStacked_cons {entry : LocatedAction} {rest : List LocatedAction}
    {action : StackedBorrows.Action} {stacked : List StackedBorrows.Action}
    (head : entry.projectStacked = .ok action)
    (projected : (entry :: rest).mapM LocatedAction.projectStacked = .ok stacked) :
    ∃ tail, rest.mapM LocatedAction.projectStacked = .ok tail ∧ stacked = action :: tail := by
  simp only [List.mapM_cons, head, Bind.bind, Pure.pure, Except.bind, Except.pure] at projected
  split at projected
  · cases projected
  next tail equation =>
    cases projected
    exact ⟨tail, equation, rfl⟩

private theorem body_project_scoped {items : List FnItem} {ctx : Context}
    {stmts : List Stmt} {tail : Option Expr} {actions : List LocatedAction}
    (body : Body items ctx stmts tail actions) (scope : Scoped ctx)
    {stacked : List StackedBorrows.Action}
    (projected : actions.mapM LocatedAction.projectStacked = .ok stacked) :
    StackedBorrows.admittedFrom ctx.nextTag stacked = true := by
  induction body generalizing stacked with
  | tail last =>
    cases last with
    | absent | unit =>
      cases projected
      rfl
    | read =>
      simp only [List.mapM_cons, LocatedAction.projectStacked] at projected
      cases projected
  | cons first _ ih =>
    cases first with
    | borrow _ resolved =>
      rcases mapM_projectStacked_cons rfl projected with ⟨_, equation, rfl⟩
      simp only [StackedBorrows.admittedFrom, StackedBorrows.Action.admitted,
        StackedBorrows.Action.tag, Bool.and_eq_true]
      exact ⟨decide_eq_true (place_scoped scope resolved), ih (bind_scoped scope _ _) equation⟩
    | write _ resolved =>
      rcases mapM_projectStacked_cons rfl projected with ⟨_, equation, rfl⟩
      simp only [StackedBorrows.admittedFrom, StackedBorrows.Action.admitted,
        StackedBorrows.Action.tag, Bool.and_eq_true]
      exact ⟨decide_eq_true (place_scoped scope resolved), ih scope equation⟩
    | read =>
      simp only [Option.toList_some, List.singleton_append, List.mapM_cons,
        LocatedAction.projectStacked] at projected
      cases projected
    | unit | empty => exact ih scope projected

/-- Every successful Stacked projection of a source derivation is in scope. -/
theorem stacked_project_admitted {items : List FnItem} {block : Block} {plan : Plan}
    (lowered : Lowers items block plan) {actions : List StackedBorrows.Action}
    (projected : plan.projectStacked = .ok actions) : StackedBorrows.AdmittedTrace actions := by
  cases lowered with
  | cell _ _ body =>
    exact body_project_scoped body (initial_scoped _) projected

theorem tree_admitted_iff (plan : Plan) :
    TreeBorrows.AdmittedTrace plan.treeInitial plan.treeActions ↔
      ∃ replay, plan.replayTree = .ok replay := by
  unfold TreeBorrows.AdmittedTrace Plan.replayTree
  exact ⟨fun ⟨final, observations, h⟩ => ⟨(final, observations), h⟩,
    fun ⟨(final, observations), h⟩ => ⟨final, observations, h⟩⟩

end Silmaril.Proofs.Languages.Rust.BorrowLowering

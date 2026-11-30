module

public import Silmaril.Compiler.C.Compact.Scalar.Defs
import Silmaril.Compiler.C.Flow.Thms
import Silmaril.Proofs.Compiler.C.CompactScalar.Integer

public section
namespace Silmaril.Proofs.Compiler.C.CompactScalar

open Silmaril.Compiler.C
open Silmaril.Compiler.C.Compact.Scalar

theorem eval_result {expr : ErasedExpr} {entry updated : State} {value : Value}
    (evaluated : semantics.eval expr entry = .ok (value, updated)) :
    expr.eval entry.read = .ok value.integer ∧ value.type = expr.type ∧ updated = entry := by
  cases admitted : expr.checkScope entry.scope with
  | error failure => simp [semantics, admitted, bind, Except.bind] at evaluated
  | ok result =>
    cases executed : expr.eval entry.read with
    | error failure => simp [semantics, admitted, executed, bind, Except.bind] at evaluated
    | ok number =>
      simp [semantics, admitted, executed, bind, Except.bind, pure, Except.pure] at evaluated
      obtain ⟨rfl, rfl⟩ := evaluated
      exact ⟨rfl, rfl, rfl⟩

private theorem eval_cast_self (expr : ErasedExpr) (read : Nat → Option Int) :
    (ErasedExpr.cast expr.type expr).eval read = expr.eval read := by
  cases evaluated : expr.eval read with
  | error failure => simp [ErasedExpr.eval, evaluated, bind, Except.bind]
  | ok value =>
    have inRange := eval_inRange read expr evaluated
    simp [ErasedExpr.eval, evaluated, bind, Except.bind, cast_inRange inRange]

private theorem flow_cast_self (expr : ErasedExpr) (room : expr.depth < expressionLimit) :
    semantics.eval (.cast expr.type expr) = semantics.eval expr := by
  funext state
  have parentBound : expr.depth + 1 ≤ expressionLimit := room
  have childBound : expr.depth ≤ expressionLimit := Nat.le_of_lt room
  simp only [semantics, eval_cast_self]
  simp [ErasedExpr.checkScope, ErasedExpr.scoped, ErasedExpr.type, ErasedExpr.depth, parentBound, childBound]
  rfl

private theorem step_eq {Result : Type} {left right : Flow.Step State Stop Result}
    (same : left = right) : Flow.Step.Agrees Eq Eq Eq left right := by
  subst right
  intro src dst entries
  subst dst
  cases left src with
  | error failure => rfl
  | ok result =>
    obtain ⟨value, updated⟩ := result
    exact ⟨rfl, rfl⟩

theorem semantics_agrees : Flow.Semantics.Agrees semantics semantics Eq ErasedExpr.Rel Eq Eq Eq where
  eval := by
    intro lhs rhs related
    cases related with
    | same => exact step_eq rfl
    | castSelf room => exact step_eq (flow_cast_self _ room)
  initLocal := by
    intro lhs rhs decl value value' values
    subst rhs
    subst value'
    exact step_eq rfl
  truth := by
    intro lhs rhs values
    subst rhs
    exact step_eq rfl

end Silmaril.Proofs.Compiler.C.CompactScalar

module

public import Silmaril.Compiler.C.Compact.Scalar.Defs

public section
namespace Silmaril.Proofs.Compiler.C.CompactScalar

open Silmaril.Compiler.C.Compact.Scalar

theorem erase_type {scope : List IntType} {ty : IntType} (expr : Expr scope ty) :
    expr.erase.type = ty := by cases expr <;> rfl

theorem erase_scoped {scope : List IntType} {ty : IntType} (expr : Expr scope ty) :
    expr.erase.scoped scope = true := by
  induction expr with
  | literal ty value fits => exact fits
  | slot index => simp [Expr.erase, ErasedExpr.scoped, index.property]
  | cast destination operand ih => exact ih

theorem eval_erase {scope : List IntType} {ty : IntType} (expr : Expr scope ty)
    (read : Nat → Option Int) :
    expr.erase.eval read = expr.eval (Env.ofRead read) := by
  induction expr with
  | literal ty value fits => simp [Expr.erase, ErasedExpr.eval, Expr.eval, fits]
  | slot index => rfl
  | cast destination operand ih => simp only [Expr.erase, ErasedExpr.eval, Expr.eval, ih]

theorem eval_rename {source target : List IntType} {ty : IntType}
    (rename : Renaming source target) (env : Env target) (expr : Expr source ty) :
    (expr.rename rename).eval env = expr.eval (Env.project rename env) := by
  induction expr with
  | literal ty value fits => rfl
  | slot index => rfl
  | cast destination operand ih => simp only [Expr.rename, Expr.eval, ih]

theorem eval_flow (entry : State) {ty : IntType} (expr : Expr entry.scope ty)
    (slots : entry.scope.length ≤ slotLimit) (depth : expr.erase.depth ≤ expressionLimit) :
    semantics.eval expr.erase entry =
      (expr.eval entry.env).map (fun value => (⟨ty, value⟩, entry)) := by
  have checked : expr.erase.checkScope entry.scope = .ok () := by
    simp [ErasedExpr.checkScope, slots, depth, erase_scoped expr]
  simp only [semantics, checked, erase_type, eval_erase, State.env, bind, Except.bind]
  cases expr.eval entry.env <;> rfl

theorem admit_sound {scope : List IntType} {expected : IntType} {expr : ErasedExpr}
    {typed : Expr scope expected} (admitted : expr.admit scope expected = .ok typed) :
    typed.erase = expr ∧ expr.scoped scope = true := by
  unfold ErasedExpr.admit at admitted
  split at admitted
  · cases reified : expr.reify scope with
    | error failure => simp [reified, bind, Except.bind] at admitted
    | ok checked =>
      simp only [reified, bind, Except.bind] at admitted
      split at admitted
      · rename_i same
        subst expected
        change Except.ok checked.val = Except.ok typed at admitted
        cases admitted
        exact ⟨checked.property, checked.property ▸ erase_scoped checked.val⟩
      · contradiction
  · contradiction

end Silmaril.Proofs.Compiler.C.CompactScalar

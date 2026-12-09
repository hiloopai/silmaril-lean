module

public import Silmaril.Languages.Starlark.Functions.Denotation.Defs
public import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark
open Functions Functions.Lowering
open Lists (Outcome)

open Silmaril.Languages.Starlark.Frontend Silmaril.Languages.Starlark.Frontend.Module in
theorem normalizesBranch_iff (span : Span) (test : CallOperand) (yes no : List (LocatedStmt FunctionStmt))
    (out : Except Diagnostic LoweredBody) :
    NormalizesBranch test yes no out ↔ lowerBodyStmt span (.branch test yes no) = out := by
  rw [lowerBodyStmt_branch_eq]
  constructor
  · intro h
    cases h with
    | testError test | trueError test left | falseError test left right | emit test left right =>
      simp [*, bind, Except.bind, pure, Except.pure]
  · rintro rfl
    cases header : lowerPlacement test with
    | error error => simpa [header, bind, Except.bind] using
        (NormalizesBranch.testError (yes := yes) (no := no) header)
    | ok placed =>
      obtain ⟨operand, calls⟩ := placed
      cases left : yes.mapM (fun stmt => lowerBodyStmt stmt.span stmt.stmt) with
      | error error => simpa [header, left, bind, Except.bind] using
          (NormalizesBranch.trueError (no := no) header left)
      | ok trueSuite =>
        cases right : no.mapM (fun stmt => lowerBodyStmt stmt.span stmt.stmt) with
        | error error => simpa [header, left, right, bind, Except.bind] using
            (NormalizesBranch.falseError header left right)
        | ok falseSuite => simpa [header, left, right, bind, Except.bind, pure, Except.pure] using
            (NormalizesBranch.emit header left right)

theorem denoteBranchExpr_order (program : Program) (available : List DeclarationId)
    (test : Expr) (yes no : Body) (state : Lists.State) :
    denoteBody program available (.branchExpr test yes no) state =
      match denoteExprWith program available
          (fun plan next => denoteBody program (withoutDeclaration available plan.id) plan.body next)
          test state with
      | .ok value next =>
        match Lists.Iteration.truth value next with
        | .ok flag after => denoteBody program available (if flag then yes else no) after
        | .error error after => .error error after
      | .error error next => .error error next := by
  rw [denoteBody.eq_def program available (.branchExpr test yes no)]
  change Outcome.resume (Outcome.resume (denoteExprWith program available
      (fun plan next => denoteBody program (withoutDeclaration available plan.id) plan.body next)
      test state) Lists.Iteration.truth) (fun flag next =>
        if flag then denoteBody program available yes next else denoteBody program available no next) = _
  cases denoteExprWith program available
      (fun plan next => denoteBody program (withoutDeclaration available plan.id) plan.body next)
      test state with
  | error _ _ => rfl
  | ok value next =>
    dsimp only [Outcome.resume]
    cases Lists.Iteration.truth value next with
    | error _ _ => rfl
    | ok flag _ => cases flag <;> rfl

end Silmaril.Proofs.Languages.Starlark.Frontend.Module

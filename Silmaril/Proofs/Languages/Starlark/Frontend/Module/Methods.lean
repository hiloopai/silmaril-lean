module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Languages.Starlark.Lists.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.Module
open Functions.Lowering

theorem attributeSelection_agrees (span : Span) (selector : Lists.Attribute) (receiver : CallOperand) (target : LoweredOperand)
    (lowered : lowerOperand receiver = .ok target)
    (context : Resolve.Context) (code : Functions.Lowering.Expr) (before after : List Binding)
    (resolved : Resolve.resolveExpr context target.expression before = .ok (code, after))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let op : Lists.ScalarOp := .select selector
    let source := Resolve.SourceExpr.scalarOp op [target.expression]
    lowerOperand (.scalarOp span op [receiver]) = .ok ⟨source, target.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (.scalarOp op [code], after) ∧
      (Functions.ExecExpr program available state (.scalarOp op [code]) out ↔
        op.Runs ([code].mapM (denoteExpr program available) state) out) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lowerOperand_scalarOp, List.mapM_cons, List.mapM_nil, lowered, bind, Except.bind, pure, Except.pure]
  · simp [Resolve.resolveExpr_scalarOp, List.mapM_cons, List.mapM_nil, resolved, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure]
  · rw [Lists.ScalarOp.runs_iff_apply]
    exact execExpr_scalarOp_iff_denoteExpr _ _ _ _ _ _

end Silmaril.Proofs.Languages.Starlark.Frontend.Module

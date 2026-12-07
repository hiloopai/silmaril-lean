module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.BareTupleValues

open Silmaril.Languages.Starlark.Functions Silmaril.Languages.Starlark.Functions.Lowering
open Silmaril.Languages.Starlark.Lists (State Outcome allocateTuple)

theorem ordered (program : Program) (available : List DeclarationId) (items : List Expr)
    (state : State) (out : Outcome Silmaril.Languages.Starlark.Lists.Value) :
    ExecExpr program available state (.tuple items) out ↔
      Outcome.resume ((items.mapM (denoteExpr program available)) state) allocateTuple = out := by
  rw [execExpr_iff_denoteExpr]
  change denoteExpr program available (.tuple items) state = out ↔ _
  simp only [denoteExpr, denoteExprWith]
  rw [List.mapM_subtype (g := denoteExpr program available) (fun _ _ => rfl), List.unattach_attach]

end Silmaril.Proofs.Languages.Starlark.Frontend.BareTupleValues

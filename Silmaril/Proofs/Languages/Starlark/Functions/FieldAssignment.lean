module

public import Silmaril.Languages.Starlark.Functions.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.FieldAssignment

open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Modules.Resolve (FieldAssignmentSite)

private theorem projectedScope (caller : State) (out : Outcome Iteration.Flow) :
    let after := Iteration.finishState (completeCall caller none out)
    after.slots = caller.slots ∧ after.bindings = caller.bindings ∧
    after.heap = (Iteration.finishState out).heap ∧
    after.iterators = (Iteration.finishState out).iterators ∧
    after.reports = (Iteration.finishState out).reports ∧
    after.printTrace = (Iteration.finishState out).printTrace := by
  cases out <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stagedScope (program : Program) (available : List DeclarationId) (site : FieldAssignmentSite)
    (receiver rhs : Comprehensions.Expression) (stages : Comprehensions.ExpressionStages) (caller : State) :
    let code := Comprehensions.setFieldCode site receiver rhs stages
    let after := Iteration.finishState (denoteBody program available code caller)
    after.slots = caller.slots ∧ after.bindings = caller.bindings := by
  dsimp only [Comprehensions.setFieldCode]
  rw [denoteBody.eq_def]
  exact ⟨(projectedScope caller _).1, (projectedScope caller _).2.1⟩

end Silmaril.Proofs.Languages.Starlark.Functions.FieldAssignment

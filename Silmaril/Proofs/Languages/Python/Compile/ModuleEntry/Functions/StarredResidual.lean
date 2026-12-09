module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual.Defs

@[expose] public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

theorem partition (plan : Plan) : plan.first ++ plan.residual ++ plan.last = plan.values := by
  unfold Plan.first Plan.residual Plan.last
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem size (plan : Plan) : plan.first.length = plan.names.before.length ∧
    plan.residual.length = plan.restCount ∧ plan.last.length = plan.names.after.length := by
  have fits := plan.fits
  simp [Plan.first, Plan.residual, Plan.last, Plan.restCount]
  omega

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

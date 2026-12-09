module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

/-- The three target segments consume the tuple exactly once, in its order. -/
theorem Plan.partition (plan : Plan) : plan.first ++ plan.residual ++ plan.last = plan.values :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual.partition plan

/-- Neither fixed-name zip truncates, even with an empty middle segment. -/
theorem Plan.size (plan : Plan) : plan.first.length = plan.names.before.length ∧
    plan.residual.length = plan.restCount ∧ plan.last.length = plan.names.after.length :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual.size plan

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual

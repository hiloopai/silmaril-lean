module

public import Silmaril.Languages.Starlark.Functions.Closure.Defs
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Defs
public import Silmaril.Languages.Starlark.Functions.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Closure

public section

namespace Silmaril.Languages.Starlark.Functions

open Lists Iteration Comprehensions

/-- The allocation judgment accounts for the complete creation result. -/
theorem createsClosure_iff (program : Program) (id : DeclarationId) (defaults : List Lists.Value)
    (state : State) (out : Outcome Lists.Value) :
    CreatesClosure program id defaults state out ↔ createClosure program id defaults state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.createsClosure_iff program id defaults state out

/-- The expression evaluates defaults in the defining frame, then creates and
returns the closure. Failure retains the reached heap without a destination
write, and the internal result binding is restored on either exit. -/
theorem closureExpression_iff (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (state : State) (out : Outcome Flow) :
    denoteBody program available ((.closure id : Expression).body target) state = out ↔
      ∃ defaults, ExecExprs program available state (defaultOperands program id) defaults ∧
        out = completeCall state (some target) (Outcome.resume defaults fun values reached =>
          Outcome.resume (createClosure program id values reached) fun value next =>
            denoteBody program available (returnSaved expressionSlot) (next.write expressionSlot value)) :=
  Silmaril.Proofs.Languages.Starlark.Functions.closureExpression_iff program available target id state out

/-- No allocation or destination store is reached after a failed default. -/
theorem closureExpression_defaultError (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (state reached : State) (error : Lists.Error)
    (failed : ExecExprs program available state (defaultOperands program id) (.error error reached)) :
    denoteBody program available ((.closure id : Expression).body target) state =
      .error error (restoreCaller state reached) :=
  (closureExpression_iff program available target id state _).mpr ⟨_, failed, rfl⟩

end Silmaril.Languages.Starlark.Functions

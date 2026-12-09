module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Frontend.Module.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import Silmaril.Proofs.Languages.Starlark.Frontend.ListDefaults

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

/-- Admission adds no default-specific expression node. Elements that lower
ordinarily become the existing list expression, in order, with application spans. -/
theorem listDefault_parameter {parameter : LocatedParameter} {span : Span} {elements : List CallOperand}
    {lowered : List LoweredOperand} (present : parameter.defaultValue = some (.list span elements))
    (ran : elements.mapM lowerOperand = .ok lowered) :
    lowerParameter parameter = .ok (⟨parameter.name, some (.plain (.list (lowered.map LoweredOperand.expression)))⟩,
      lowered.flatMap LoweredOperand.applications) :=
  Proofs.Languages.Starlark.Frontend.ListDefaults.parameter_exact present ran

open Functions Lists Iteration in
/-- For a single direct list default, finish the ordered element evaluation
before allocating the list once and installing the closure with that value.
`Outcome.resume` propagates an element fault without allocating the display
or installing the closure. -/
theorem exec_listDefault_iff (program : Program) (available : List DeclarationId) (target : Binding)
    (id : DeclarationId) (state : State) (out : Outcome Flow) (elements : List Lowering.Expr)
    (defaults : defaultOperands program id = [.list elements]) :
    Exec program available state (.define target id) out ↔
      Outcome.resume ((elements.mapM (Lowering.denoteExpr program available)) state)
        (fun values reached => Outcome.resume (Lists.allocate values reached)
          (fun value => define program target id [value])) = out :=
  Proofs.Languages.Starlark.Frontend.ListDefaults.exec_exact program available target id state out elements defaults

open Functions Lists Iteration Comprehensions in
/-- Defaults that require staging (for example, a display with a comprehension
as an element) retain the same outcome and state under scratch lowering. -/
theorem exec_stagedListDefault_iff (program : Program) (available : List DeclarationId)
    (target parameter : Binding) (id : DeclarationId) (elements : List Expression)
    (rest : List (Binding × Expression)) (state : State) (out : Outcome Flow)
    (admitted : ∀ item ∈ (parameter, .listDisplay elements) :: rest, item.2.Admitted)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state
      (definitionWithDefaults directStages target id ((parameter, .listDisplay elements) :: rest)) out ↔
    denoteBody program available
      (definitionWithDefaults (loweredStages start) target id ((parameter, .listDisplay elements) :: rest)) state = out :=
  definition_exec_iff_lowered program available target id _ admitted state out free start

end Silmaril.Languages.Starlark.Frontend.Module

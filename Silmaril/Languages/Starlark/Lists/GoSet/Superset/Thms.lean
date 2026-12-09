module

public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Superset

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem testsInclusion_iff (lhs rhs : List ScalarKey) (flag : Bool) :
    TestsInclusion lhs rhs flag ↔ codesSuperset lhs rhs = flag := Proofs.testsInclusion_iff lhs rhs flag

theorem codesSuperset_true_iff (lhs rhs : List ScalarKey) :
    codesSuperset lhs rhs = true ↔ ∀ code ∈ rhs, code ∈ lhs := Proofs.codesSuperset_true_iff lhs rhs

theorem plansSuperset_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error Bool) :
    PlansSuperset heap receiver operand out ↔ planSuperset heap receiver operand = out :=
  Proofs.plansSuperset_iff heap receiver operand out

theorem supersetRuns_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    SupersetRuns state receiver operand out ↔ supersetAt receiver operand state = out :=
  Proofs.supersetRuns_iff state receiver operand out

theorem supersetAt_preserves (state : State) (receiver : Address) (operand : Value) :
    (match supersetAt receiver operand state with | .ok _ reached | .error _ reached => reached) = state := by
  cases h : planSuperset state.heap receiver operand <;> simp [supersetAt, h]

end Silmaril.Languages.Starlark.Lists.GoSet

module

public import Silmaril.Languages.Starlark.Lists.GoSet.Subset.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Subset

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem plansSubset_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error Bool) :
    PlansSubset heap receiver operand out ↔ planSubset heap receiver operand = out :=
  Proofs.plansSubset_iff heap receiver operand out

theorem subsetRuns_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    SubsetRuns state receiver operand out ↔ subsetAt receiver operand state = out :=
  Proofs.subsetRuns_iff state receiver operand out

theorem subsetAt_preserves (state : State) (receiver : Address) (operand : Value) :
    (match subsetAt receiver operand state with | .ok _ reached | .error _ reached => reached) = state := by
  cases h : planSubset state.heap receiver operand <;> simp [subsetAt, h]

end Silmaril.Languages.Starlark.Lists.GoSet

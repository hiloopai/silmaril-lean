module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Sequential.Bounded

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

theorem boundedPrefix_iff (fuel : Nat) (cursor : SequentialCursor) (values : List Value) (tail : SequentialCursor) :
    BoundedPrefix fuel cursor values tail ↔ cursor.boundedPrefix fuel = (values, tail) :=
  Proofs.Languages.Starlark.Lists.Iteration.boundedPrefix_iff fuel cursor values tail

/-- The bounded traversal is an exact prefix of the full specification.
The executable need not compute the untouched tail on either exit. -/
theorem boundedPrefix_collect {fuel cursor values tail} (ran : BoundedPrefix fuel cursor values tail) :
    cursor.collect = values ++ tail.collect :=
  Proofs.Languages.Starlark.Lists.Iteration.boundedPrefix_collect ran

/-- A nonexhausted frontier consumed exactly the budget, regardless of how
many bytes were needed for those visits. -/
theorem boundedPrefix_length {fuel cursor values tail} (ran : BoundedPrefix fuel cursor values tail) :
    values.length ≤ fuel ∧ (¬ SequentialSteps tail none → values.length = fuel) :=
  Proofs.Languages.Starlark.Lists.Iteration.boundedPrefix_length ran

end Silmaril.Languages.Starlark.Lists.Iteration

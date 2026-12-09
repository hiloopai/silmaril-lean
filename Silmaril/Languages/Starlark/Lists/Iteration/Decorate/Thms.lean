module

public import Silmaril.Languages.Starlark.Lists.Iteration.Decorate.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Decorate

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

variable {calls : Value → State → Outcome Value → Prop} {callback : Value → Meaning Value}

theorem decorates_iff (agree : ∀ v s o, calls v s o ↔ callback v s = o)
    (items : List Value) (s : State) (out : Outcome (List (Value × Value))) :
    Decorates calls items s out ↔ decorate callback items s = out :=
  Proofs.Languages.Starlark.Lists.Iteration.decorates_iff agree items s out

theorem decorates_items {items : List Value} {s reached : State} {pairs : List (Value × Value)}
    (ran : Decorates calls items s (.ok pairs reached)) : pairs.map Prod.fst = items :=
  Proofs.Languages.Starlark.Lists.Iteration.decorates_items ran

/-- A failure consists of precisely the successful prefix and the next
failing invocation. The suffix is not reached. -/
theorem decorates_failure_prefix {items : List Value} {s reached : State} {error : Error}
    (ran : Decorates calls items s (.error error reached)) :
    ∃ prefixItems item suffix pairs before, items = prefixItems ++ item :: suffix ∧
      Decorates calls prefixItems s (.ok pairs before) ∧ calls item before (.error error reached) :=
  Proofs.Languages.Starlark.Lists.Iteration.decorates_failure_prefix ran

theorem withCollected_iff {α : Type} {uses : List Value → State → Outcome α → Prop}
    {use : List Value → Meaning α} (agree : ∀ v s o, uses v s o ↔ use v s = o)
    (limit : Nat) (cutoff : Nat → Error) (source : Value) (s : State) (out : Outcome α) :
    WithCollected limit cutoff source uses s out ↔ withCollected limit cutoff source use s = out :=
  Proofs.Languages.Starlark.Lists.Iteration.withCollected_iff agree limit cutoff source s out

end Silmaril.Languages.Starlark.Lists.Iteration

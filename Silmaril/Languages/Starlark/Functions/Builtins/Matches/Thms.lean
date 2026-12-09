module

public import Silmaril.Languages.Starlark.Functions.Builtins.Matches.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Matches

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Matches

open Lists

theorem call_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    Calls actual state out ↔ call actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Matches.call_iff actual state out

/-- No change to any component of the reached state, even on rejection. -/
theorem call_state (actual : Actual) (state : State) :
    (match call actual state with | .ok _ reached | .error _ reached => reached) = state := by
  unfold call
  cases result actual <;> rfl

end Silmaril.Languages.Starlark.Functions.Builtins.Matches

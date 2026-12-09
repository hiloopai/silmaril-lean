module

public import Silmaril.Languages.Starlark.Functions.Builtins.IntConversion.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IntConversion

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (finishState)

theorem convertsInt_iff (value : Lists.Value) (base : Option Lists.Value) (out : Except Error Int) :
    ConvertsInt value base out ↔ convertInt value base = out :=
  Proofs.Languages.Starlark.Functions.Builtins.convertsInt_iff value base out

theorem intCalls_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    IntCalls actual state out ↔ intCall actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.intCalls_iff actual state out

/-- Conversion preserves the entire state reached by operand evaluation, on either exit. -/
theorem intCall_state (actual : Actual) (state : State) : finishState (intCall actual state) = state :=
  Proofs.Languages.Starlark.Functions.Builtins.intCall_state actual state

end Silmaril.Languages.Starlark.Functions.Builtins

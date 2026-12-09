module

public import Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.FloatConversion

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Functions
open Lists.Iteration (finishState)

theorem roundsFloat_iff (token : FloatText.Token) (out : Except Error UInt64) :
    RoundsFloat token out ↔ floatToken token = out := Proofs.Languages.Starlark.Functions.Builtins.roundsFloat_iff token out

theorem convertsFloat_iff (carrier : FloatCarrier) (out : Except Error UInt64) :
    ConvertsFloat carrier out ↔ convertFloat carrier = out := Proofs.Languages.Starlark.Functions.Builtins.convertsFloat_iff carrier out

theorem floatCalls_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    FloatCalls actual state out ↔ floatCall actual state = out := Proofs.Languages.Starlark.Functions.Builtins.floatCalls_iff actual state out

theorem floatCall_state (actual : Actual) (state : State) : finishState (floatCall actual state) = state :=
  Proofs.Languages.Starlark.Functions.Builtins.floatCall_state actual state

end Silmaril.Languages.Starlark.Functions.Builtins

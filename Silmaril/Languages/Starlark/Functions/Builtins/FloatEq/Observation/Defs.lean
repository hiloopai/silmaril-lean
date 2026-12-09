module

public import Silmaril.Languages.Starlark.Functions.Builtins.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.FloatEq

open Lists

/-- Observe a reached host argument error using the pinned host's text. This
is not a traceback and observes no earlier call/spread errors. -/
def errorText? : Lists.Error → Option String
  | .builtinKeyword (.host .floatEq) _ => some "floateq: unexpected keyword arguments"
  | .builtinArity (.host .floatEq) 2 2 supplied => some s!"floateq: got {supplied} arguments, want 2"
  | .floatEqArgument position value => some s!"floateq: for parameter {position}: got {typeName value}, want float"
  | _ => none

end Silmaril.Languages.Starlark.Functions.Builtins.FloatEq

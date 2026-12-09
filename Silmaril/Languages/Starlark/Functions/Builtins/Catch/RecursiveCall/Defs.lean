module

public import Silmaril.Languages.Starlark.Functions.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Observation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists

def recursiveCallMessage (name : String) : Array UInt8 :=
  ("function " ++ name ++ " called recursively").toUTF8.data

/-- Preserve the declaration ID on every uncaught path. Only the host catch
observer uses the corresponding name from the same linked program. The
callback's operand spelling, aliases and heap are not consulted. -/
def linkedErrorBytes? (program : Program) (state : State) : Error → Option (Array UInt8)
  | .recursiveCall id => do
    if !state.recursiveCallDiagnostic then none else
      let declaration ← program[id]?
      let name ← declaration.callableSourceName
      if name.utf8ByteSize ≤ 128 && (declaration.lambdaSource || Frontend.isAsciiIdentifierWith .pinnedGo name) then
        some (recursiveCallMessage name)
      else none
  | other => errorBytes? other

end Silmaril.Languages.Starlark.Functions.Builtins.Catch

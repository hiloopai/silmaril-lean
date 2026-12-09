module

public import Silmaril.Languages.Starlark.Modules.Defs
public import Silmaril.Languages.Starlark.Functions.Continuation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Modules.Continuation

open Functions Functions.Continuation

def runCommands (program : Program) : List Command → Lists.State → Progress (Result Unit)
  | [], state => .done (.ok () state)
  | .load .. :: _, state => .unsupported state
  | .exec code :: more, state =>
    match runBody program code.body state with
    | .done (.ok _ reached) => runCommands program more reached
    | .done (.error fault reached) => .done (.error (.runtime fault) reached)
    | .unsupported reached => .unsupported reached
    | .entryFault fault reached => .entryFault fault reached

/-- The ordinary validator and publication path. Aborts restore the module
caller at the exact reached heap and never publish. -/
def initializeModule (program : Program) (source : Source) (caller : Lists.State) : Progress (Result Published) :=
  match validateSource program source with
  | .error fault => .done (.error fault caller)
  | .ok () =>
    match runCommands program source.commands (enter source caller) with
    | .done reached => .done (finish source caller reached)
    | .unsupported reached => .unsupported (restoreThread caller reached)
    | .entryFault fault reached => .entryFault fault (restoreThread caller reached)

end Silmaril.Languages.Starlark.Modules.Continuation

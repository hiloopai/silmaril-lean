module

public import Silmaril.Languages.Starlark.Modules.Defs
public import Silmaril.Languages.Starlark.Functions.Continuation.Nested.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Modules.Continuation.Nested

open Functions
open Functions.Continuation.Nested (Stop)

abbrev Step := Functions.Continuation.Nested.Result

def runCommands (program : Program) (budget : Nat) : List Command → Lists.State → Step (Result Unit)
  | [], state => .done (.ok () state)
  | .load .. :: _, state => .stopped .unsupported state
  | .exec code :: more, state =>
    match Functions.Continuation.Nested.runBody program budget code.body state with
    | .done (.ok _ reached) => runCommands program budget more reached
    | .done (.error fault reached) => .done (.error (.runtime fault) reached)
    | .stopped reason reached => .stopped reason reached

/-- Each root command receives its own request budget. The ordinary validator,
abort restoration and publication path still apply. -/
def initializeModule (program : Program) (budget : Nat) (source : Source) (caller : Lists.State) :
    Step (Result Published) :=
  match validateSource program source with
  | .error fault => .done (.error fault caller)
  | .ok () =>
    match runCommands program budget source.commands (enter source caller) with
    | .done reached => .done (finish source caller reached)
    | .stopped reason reached => .stopped reason (restoreThread caller reached)

end Silmaril.Languages.Starlark.Modules.Continuation.Nested

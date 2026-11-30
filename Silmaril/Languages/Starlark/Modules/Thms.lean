module

public import Silmaril.Languages.Starlark.Modules.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Modules.Init

public section

namespace Silmaril.Languages.Starlark.Modules

open Functions (Program)
open Lists (State)

/-- Exact agreement on a reached command in the current module frame. -/
theorem executes_iff_runCommand (program : Program) (host : Catalog) (command : Command)
    (state : State) (out : Result Unit) :
    Executes program host state command out ↔ runCommand program host command state = out :=
  ⟨Proofs.Languages.Starlark.Modules.eq_command_of_exec,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.command_run program host command state⟩

/-- Exact agreement on command execution before publication or caller restoration. -/
theorem runs_iff_runCommands (program : Program) (host : Catalog) (commands : List Command)
    (state : State) (out : Result Unit) :
    Runs program host state commands out ↔ runCommands program host commands state = out :=
  ⟨Proofs.Languages.Starlark.Modules.eq_commands_of_run,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.commands_run program host commands state⟩

/-- Exact adequacy of validation, initialization, imports and publication. -/
theorem initializes_iff_initialize (program : Program) (host : Catalog) (source : Source)
    (caller : State) (out : Result Published) :
    Initializes program host source caller out ↔ initializeModule program host source caller = out :=
  ⟨Proofs.Languages.Starlark.Modules.eq_initialize_of_initializes,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.initializes_initialize program host source caller⟩

end Silmaril.Languages.Starlark.Modules

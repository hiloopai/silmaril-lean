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

/-- Module completion preserves reached reports on either outcome, even
while restoring the caller's direct bindings (including scratch), slots and guards. -/
theorem finish_report_scope (source : Source) (caller : State) (out : Result Unit) :
    let reached := match out with | .ok _ state | .error _ state => state
    let final := match finish source caller out with | .ok _ state | .error _ state => state
    final.reports = reached.reports ∧ final.bindings = caller.bindings ∧
      final.slots = caller.slots ∧ final.iterators = caller.iterators := by
  cases out <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Print events belong to the reached thread, not the restored module frame. -/
theorem finish_printTrace (source : Source) (caller : State) (out : Result Unit) :
    let reached := match out with | .ok _ state | .error _ state => state
    let final := match finish source caller out with | .ok _ state | .error _ state => state
    final.printTrace = reached.printTrace := by
  cases out <;> rfl

end Silmaril.Languages.Starlark.Modules

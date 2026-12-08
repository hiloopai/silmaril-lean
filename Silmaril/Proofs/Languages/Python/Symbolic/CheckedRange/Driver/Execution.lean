module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Defs

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Proofs
open Compile.ModuleEntry.Functions Core.Closure.Executor

theorem execute_prefix (stop : Nat) (scope : Source.Scope) (table : CodeTable) :
    Run.Seeded.runInstructions stockSpace
      ([.publishGenerator "gen" (expected stop), .call (.bindGlobal "it") "gen" []] :
        List (Run.Instruction scope)) table = created stop := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem execute_one (scope : Source.Scope) (table : CodeTable) :
    Run.Seeded.runInstructions stockSpace
      ([.publishGenerator "gen" (expected 1), .call (.bindGlobal "it") "gen" [],
        .call (.bindGlobal "x") "next" [.readGlobal "it"]] : List (Run.Instruction scope)) table = yielded := by
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem execute_empty (scope : Source.Scope) (table : CodeTable) :
    Run.Seeded.runInstructions stockSpace
      ([.publishGenerator "gen" (expected 0), .call (.bindGlobal "it") "gen" [],
        .call (.bindGlobal "x") "next" [.readGlobal "it"]] : List (Run.Instruction scope)) table = exhausted := by
  rfl

end Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Proofs

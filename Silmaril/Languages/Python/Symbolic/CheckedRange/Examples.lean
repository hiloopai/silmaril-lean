module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Thms

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Examples
open Core.Closure Core.Closure.Executor

/-- Compile acceptance is proved, not an assumed precondition of execution. -/
theorem one_compiles :
    ∃ compiled, Compile.ModuleEntry.Functions.Run.compile (source 1) = .ok compiled ∧
      compiled.instructions = [.publishGenerator "gen" (expected 1)] := compiled_exists 1

theorem empty_compiles :
    ∃ compiled, Compile.ModuleEntry.Functions.Run.compile (source 0) = .ok compiled ∧
      compiled.instructions = [.publishGenerator "gen" (expected 0)] := compiled_exists 0

#print axioms Source.analyze_rangeYield
#print axioms checked_exists
#print axioms compiled_exists
#print axioms entry_publishes
#print axioms invoke_entry
#print axioms initialization_derives
#print axioms first_pull
#print axioms first_exhaustion
#print axioms first_yield
#print axioms second_exhaustion
#print axioms empty_exhaustion
end Silmaril.Languages.Python.Symbolic.CheckedRange.Examples

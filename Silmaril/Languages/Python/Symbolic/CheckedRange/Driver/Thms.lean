module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Driver.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.CheckedRange.Driver

public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Driver
open Compile.ModuleEntry.Functions

/-- All natural stops compile, including the actual source call/next statements. -/
theorem compiled_exists (stop : Nat) :
    ∃ compiled, Run.compile (source stop) = .ok compiled ∧
      compiled.instructions = [.publishGenerator "gen" (expected stop),
        .call (.bindGlobal "it") "gen" [], .call (.bindGlobal "x") "next" [.readGlobal "it"]] :=
  Proofs.compiled_exists stop

/-- Actual source prefix reaches the checked frame in the allocated handle. -/
theorem source_prefix_creates (stop : Nat) :
    ∃ compiled, Run.compile (source stop) = .ok compiled ∧
      Run.Seeded.runInstructions stockSpace (compiled.instructions.take 2) compiled.table = created stop :=
  Proofs.source_prefix_creates stop

theorem source_yields :
    ∃ compiled, Run.compile (source 1) = .ok compiled ∧
      Run.Seeded.run stockSpace compiled = yielded := Proofs.source_yields

theorem source_exhausts :
    ∃ compiled, Run.compile (source 0) = .ok compiled ∧
      Run.Seeded.run stockSpace compiled = exhausted := Proofs.source_exhausts

theorem observe_one : observe 1 = some yielded := Proofs.observe_one

theorem observe_empty : observe 0 = some exhausted := Proofs.observe_empty

/-- The saved checked frame at the actual source-prefix boundary enters the
existing guarded range-initialization SOS, not an assumed frame. -/
theorem reached_initialization (stop : Nat) (table : Core.Closure.Executor.CodeTable) :
    Semantics.SOS.Derives (RangeInit.rules (reachedGlobals stop table))
      (.step ⟨(created stop).heap, initial stop⟩ (.cursor 2) ⟨rangeHeap stop, waiting stop⟩) :=
  (RangeInit.step_iff_derivation ..).mp (.acquire rfl rfl rfl rfl rfl)

end Silmaril.Languages.Python.Symbolic.CheckedRange.Driver

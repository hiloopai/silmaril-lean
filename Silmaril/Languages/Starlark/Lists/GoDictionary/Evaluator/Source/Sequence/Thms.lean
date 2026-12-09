module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.Refinement

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence

/-- Every projected command agrees with the canonical result and full reached state. -/
theorem runCommand_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (command : Modules.Command) (state : State) (out : Modules.Result Unit)
    (observed : (runCommand program host seed command state).toCanonical = some out) :
    Modules.runCommand program host command state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.runCommand_refines
    program host seed command state out observed

/-- Projection of an entire run preserves successes and the first runtime failure. -/
theorem runCommands_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (commands : List Modules.Command) (state : State) (out : Modules.Result Unit)
    (observed : (runCommands program host seed commands state).toCanonical = some out) :
    Modules.runCommands program host commands state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.runCommands_refines
    program host seed commands state out observed

/-- A failed prefix leaves the suffix unreached, including on profile rejection. -/
theorem runCommands_append (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (earlier later : List Modules.Command) (state : State) :
    runCommands program host seed (earlier ++ later) state =
      match runCommands program host seed earlier state with
      | .ok () reached => runCommands program host seed later reached
      | .error error reached => .error error reached :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.runCommands_append
    program host seed earlier later state

/-- Each first failure has a successful canonical prefix at the same store.
This also applies when the failing command is outside the physical profile. -/
theorem first_failure (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (commands : List Modules.Command) (state : State) (failure : Sum Modules.Error Rejection) (reached : State)
    (failed : runCommands program host seed commands state = .error failure reached) :
    ∃ (earlier : List Modules.Command) (command : Modules.Command) (later : List Modules.Command) (before : State),
      commands = earlier ++ command :: later ∧
      runCommands program host seed earlier state = .ok () before ∧
      Modules.runCommands program host earlier state = .ok () before ∧
      runCommand program host seed command before = .error failure reached :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.first_failure
    program host seed commands state failure reached failed

/-- An excluded command stops publication and restores the caller's frame. -/
theorem initialize_rejected (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (source : Modules.Source) (caller reached : State) (reason : Rejection)
    (checked : Modules.validateSource program source = .ok ())
    (failed : runCommands program host seed source.commands (Modules.enter source caller) = .error (.inr reason) reached) :
    initializeModule program host seed source caller = .error (.inr reason) (Modules.restoreThread caller reached) := by
  simp only [initializeModule, checked, failed, Source.finish]

/-- Publication, runtime failure and caller restoration compose with the command refinement. -/
theorem initialize_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (source : Modules.Source) (caller : State) (out : Modules.Result Modules.Published)
    (observed : (initializeModule program host seed source caller).toCanonical = some out) :
    Modules.initializeModule program host source caller = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.initialize_refines
    program host seed source caller out observed

/-- Parsing and validation fail identically before either evaluator runs a command. -/
theorem intake_error_iff (seed : TextHash.Seed) (source : ByteArray) (error : Frontend.Module.IntakeError) :
    runUtf8 seed source = .error error ↔ Frontend.Module.runUtf8 source = .error error :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.intake_error_iff seed source error

/-- Checked UTF-8 execution agrees on every projected module outcome. -/
theorem runUtf8_refines (seed : TextHash.Seed) (source : ByteArray) (out : Modules.Result Modules.Published)
    (observed : (runUtf8 seed source).map Source.Result.toCanonical = .ok (some out)) :
    Frontend.Module.runUtf8 source = .ok out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.runUtf8_refines seed source out observed

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence

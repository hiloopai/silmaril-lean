module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Defs

/-! # Feed the reached continuation into module completion and handlers

The module machine shares the terminal projection below. This adapter
also permits testing the handler transition from a reached observation;
it does not authorize a call or resume a still-running invocation. -/

@[expose] public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport

open Core.Module.Functions (Session)

abbrev project := SelectedTupleEquality.projectCompletion

/-- Deliver a terminal observation at the end of the protected body to the
existing handler/cleanup state machine. A live cutoff does not select an arm
or execute cleanup. The projected reached session is still available. -/
def finishTry? {scope : Source.Scope} (session : Session) (observed : Observation) (phase : TryPhase scope) :
    Option (TryState scope) :=
  let (reached, completion) := project session observed
  completion.map fun pending => finishTrySuite reached pending phase

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport

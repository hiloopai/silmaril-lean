module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

open Lists

/-- Separate the checked preparation problem from a disabled or full sink. -/
inductive Fault where
  | preparation (error : Print.Fault)
  | sinkMissing
  | traceLimit
  deriving Repr

/-- Maximum number of events in an explicitly enabled print trace. -/
def eventLimit : Nat := 1024

abbrev Result := EStateM.Result Fault State Lists.Value

/-- Deliver one prepared call at the reached state. Preparation takes priority
over delivery checks. Successful delivery is one append and returns `None`;
a refusal does not roll back prior effects. No I/O or ambient sink is used. -/
def deliver (actual : Actual) (state : State) : Result :=
  match prepare state.heap actual with
  | .error error => .error (.preparation error) state
  | .ok bytes =>
    match state.printTrace with
    | none => .error .sinkMissing state
    | some trace =>
      if trace.size < eventLimit then
        .ok (.scalar .none) { state with printTrace := some (trace.push bytes) }
      else .error .traceLimit state

end Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

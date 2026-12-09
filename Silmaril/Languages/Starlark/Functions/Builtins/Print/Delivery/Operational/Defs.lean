module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Frame.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

open Lists

/-- The output step cannot run until the entire payload has been prepared. -/
inductive Delivers (actual : Actual) (state : State) : Result → Prop where
  | preparation {error} : Prepares state.heap actual (.error error) →
      Delivers actual state (.error (.preparation error) state)
  | missing {bytes} : Prepares state.heap actual (.ok bytes) → state.printTrace = none →
      Delivers actual state (.error .sinkMissing state)
  | full {bytes trace} : Prepares state.heap actual (.ok bytes) → state.printTrace = some trace →
      eventLimit ≤ trace.size → Delivers actual state (.error .traceLimit state)
  | append {bytes trace} : Prepares state.heap actual (.ok bytes) → state.printTrace = some trace →
      trace.size < eventLimit →
      Delivers actual state (.ok (.scalar .none) { state with printTrace := some (trace.push bytes) })

/-- Use the same scratch projection as the evaluator. Event bytes and
faults, unlike scratch bindings, must be exactly the same. -/
inductive Related (start : Nat) : Result → Result → Prop where
  | ok {value source staged} : Lowering.StateMatch start source staged → Related start (.ok value source) (.ok value staged)
  | error {fault source staged} : Lowering.StateMatch start source staged →
      Related start (.error fault source) (.error fault staged)

end Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

module

public import Silmaril.Languages.Starlark.Functions.Builtins.Report.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Report

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Report

open Lists

theorem call_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    Calls actual state out ↔ call actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.Report.call_iff actual state out

theorem call_wrote {actual : Actual} {state : State} {value : Lists.Value}
    {bytes : Array UInt8} {trace : Array (Array UInt8)}
    (args : actual.positional = [value]) (rendered : payload state.heap value = .ok bytes)
    (sink : state.reports = some trace) (bound : trace.size < limit) :
    call actual state = .ok (.scalar .none) { state with reports := some (trace.push bytes) } :=
  (call_iff ..).mp (.wrote args rendered sink bound)

/-- Continuation execution starts with the appended event, even when the
continuation faults. It has no rollback step at this boundary. -/
theorem call_then {α : Type} {actual : Actual} {state : State} {value : Lists.Value}
    {bytes : Array UInt8} {trace : Array (Array UInt8)}
    (args : actual.positional = [value]) (rendered : payload state.heap value = .ok bytes)
    (sink : state.reports = some trace) (bound : trace.size < limit) (next : Lists.Value → Meaning α) :
    Outcome.resume (call actual state) next =
      next (.scalar .none) { state with reports := some (trace.push bytes) } := by
  rw [call_wrote args rendered sink bound]
  rfl

end Silmaril.Languages.Starlark.Functions.Builtins.Report

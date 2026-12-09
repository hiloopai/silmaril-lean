module

public import Silmaril.Languages.Starlark.Functions.Builtins.Report.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Report

open Lists

/-- A reached report validates positional arity, renders, then appends once or
fails without changing the trace. Keywords are not consulted at this stage. -/
inductive Calls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | arity : actual.positional.length ≠ 1 →
      Calls actual state (.error (.builtinArity (.host .report) 1 1 actual.positional.length) state)
  | renderFault {value : Lists.Value} {error : Error} : actual.positional = [value] →
      payload state.heap value = .error error → Calls actual state (.error error state)
  | missing {value : Lists.Value} {bytes : Array UInt8} : actual.positional = [value] →
      payload state.heap value = .ok bytes → state.reports = none →
      Calls actual state (.error .reportSinkMissing state)
  | full {value : Lists.Value} {bytes : Array UInt8} {trace : Array (Array UInt8)} :
      actual.positional = [value] → payload state.heap value = .ok bytes →
      state.reports = some trace → limit ≤ trace.size → Calls actual state (.error (.reportLimit limit) state)
  | wrote {value : Lists.Value} {bytes : Array UInt8} {trace : Array (Array UInt8)} :
      actual.positional = [value] → payload state.heap value = .ok bytes →
      state.reports = some trace → trace.size < limit →
      Calls actual state (.ok (.scalar .none) { state with reports := some (trace.push bytes) })

end Silmaril.Languages.Starlark.Functions.Builtins.Report

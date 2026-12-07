module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print.Native

open Lists

/-- Retain typed preparation and sink failures in the evaluator; this is
not a Go message projection. The checked renderer's existing faults pass through. -/
def error : Delivery.Fault → Error
  | .preparation (.unexpectedKeyword name) => .printUnexpectedKeyword name
  | .preparation .duplicateSeparator => .printDuplicateSeparator
  | .preparation (.separatorType value) => .printSeparatorType value
  | .preparation (.argumentLimit supplied) => .printArgumentLimit supplied
  | .preparation (.rendering fault) => fault
  | .sinkMissing => .printSinkMissing
  | .traceLimit => .printTraceLimit

def asOutcome : Delivery.Result → Outcome Lists.Value
  | .ok value state => .ok value state
  | .error fault state => .error (error fault) state

/-- Native dispatch after operand evaluation and call expansion. Both
configuring the sink and reading events are explicit state operations. -/
def call (actual : Actual) : Meaning Lists.Value := fun state =>
  asOutcome (Delivery.deliver actual state)

end Silmaril.Languages.Starlark.Functions.Builtins.Print.Native

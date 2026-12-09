module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs
public import Silmaril.Languages.Starlark.Functions.Arguments.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Report

open Lists

/-- A finite host policy, independent of the source resolver's opt-in. -/
def limit : Nat := 1024

/-- The body of a report, excluding both the Go traceback and `Error: ` prefix.
Raw ordinary text is copied verbatim. Nontext uses the checked repr fragment,
not the stock `str` conversion (in particular, bytes are not decoded). -/
def payload (heap : Heap) (value : Lists.Value) : Except Error (Array UInt8) := do
  let bytes ← match value.stringBytes? with
    | some bytes => pure bytes
    | none => do
      let rendered ← stringRenderIn heap .repr value
      match rendered.stringBytes? with
      | some bytes => pure bytes
      | none => throw (.builtinType (.host .report) value)
  checkSequenceSize bytes.size
  return bytes

/-- Commit exactly one report only after successful rendering. Go's absent
reporter panic is represented by a checked fault, never a successful no-op. -/
def emit (bytes : Array UInt8) : Meaning Lists.Value := fun state =>
  match state.reports with
  | none => .error .reportSinkMissing state
  | some trace =>
    if trace.size < limit then
      .ok (.scalar .none) { state with reports := some (trace.push bytes) }
    else .error (.reportLimit limit) state

/-- The pinned builtin counts positional arguments only. Expanded keywords
have already been evaluated and checked by the ordinary call machinery. -/
def call (actual : Actual) : Meaning Lists.Value := fun state =>
  match actual.positional with
  | [value] =>
    match payload state.heap value with
    | .ok bytes => emit bytes state
    | .error error => .error error state
  | values => .error (.builtinArity (.host .report) 1 1 values.length) state

end Silmaril.Languages.Starlark.Functions.Builtins.Report

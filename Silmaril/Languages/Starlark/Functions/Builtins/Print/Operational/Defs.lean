module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print

open Lists

/-- Each reached keyword is classified before considering its suffix. -/
inductive Binds : Option (Array UInt8) → List (String × Lists.Value) → Except Fault (Array UInt8) → Prop where
  | done {seen} : Binds seen [] (.ok (seen.getD #[32]))
  | unknown {seen name value rest} : name ≠ "sep" →
      Binds seen ((name, value) :: rest) (.error (.unexpectedKeyword name))
  | duplicate {prior value rest} :
      Binds (some prior) (("sep", value) :: rest) (.error .duplicateSeparator)
  | type {value rest} : value.stringBytes? = none →
      Binds none (("sep", value) :: rest) (.error (.separatorType value))
  | found {value bytes rest out} : value.stringBytes? = some bytes → Binds (some bytes) rest out →
      Binds none (("sep", value) :: rest) out

/-- Preparation only: every rule is read-only, whether it refuses or produces
one potential callback payload. Rendering inherits the checked traversal. -/
inductive Prepares (heap : Heap) (actual : Actual) : Except Fault (Array UInt8) → Prop where
  | bindError {error} : Binds none actual.keywords (.error error) → Prepares heap actual (.error error)
  | tooMany {sep} : Binds none actual.keywords (.ok sep) → argumentLimit < actual.positional.length →
      Prepares heap actual (.error (.argumentLimit actual.positional.length))
  | renderError {sep error} : Binds none actual.keywords (.ok sep) → actual.positional.length ≤ argumentLimit →
      AggregateRuns heap .repr aggregateRenderWork (schedule sep actual.positional) [] (.error error) →
      Prepares heap actual (.error (.rendering error))
  | render {sep pieces} : Binds none actual.keywords (.ok sep) → actual.positional.length ≤ argumentLimit →
      AggregateRuns heap .repr aggregateRenderWork (schedule sep actual.positional) [] (.ok pieces) →
      Prepares heap actual (pack pieces)

end Silmaril.Languages.Starlark.Functions.Builtins.Print

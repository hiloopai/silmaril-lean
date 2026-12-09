module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists

/-- Check the `Callable` interface without entering a closure or inspecting its signature. -/
def callable (keyword : Bool) (value : Lists.Value) : Except Error Lists.Value :=
  match value with
  | .builtin _ | .function _ => .ok value
  | _ => .error (.catchType keyword value)

/-- Inspect expanded keyword entries in their existing order. -/
def keyword : Option Lists.Value → List (String × Lists.Value) → Except Error Lists.Value
  | some value, [] => .ok value
  | none, [] => .error .catchMissing
  | bound, (name, value) :: rest =>
    if name != "fn" then .error (.catchKeyword name) else
    match bound with
    | some _ => .error .catchDuplicate
    | none => do
      let fn ← callable true value
      keyword (some fn) rest

/-- `catch(fn)` accepts one required positional-or-keyword callable. Excess
positionals and positional type errors precede keyword inspection. -/
def unpack (actual : Actual) : Except Error Lists.Value :=
  match actual.positional with
  | [] => keyword none actual.keywords
  | [value] => (callable false value).bind fun fn => keyword (some fn) actual.keywords
  | values => .error (.builtinArity (.host .catchError) 1 1 values.length)

/-- The primitive-only entry validates normally but has no checked closure
entry. The full dispatcher handles invocation; it never delegates a valid
`catch(fn)` here. A nested direct zero-argument builtin call still validates. -/
def withoutDispatch (actual : Actual) : Meaning Lists.Value :=
  fromExcept ((unpack actual).bind fun _ => .error .catchNeedsDispatch)

end Silmaril.Languages.Starlark.Functions.Builtins.Catch

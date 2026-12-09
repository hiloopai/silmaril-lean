module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The only keyword is optional `sep`. A raw ordinary string is a string;
`None` is not omission. A repeated name faults before checking its value. -/
def failSeparator (seen : Option (Array UInt8)) :
    List (String × Lists.Value) → Except Error (Array UInt8)
  | [] => .ok (seen.getD #[32])
  | (name, value) :: rest =>
    if name != "sep" then .error (.builtinKeyword .fail name)
    else if seen.isSome then .error (.multipleArgumentValues "sep")
    else match value.stringBytes? with
    | some bytes => failSeparator (some bytes) rest
    | none => .error (.failSeparatorType value)

/-- Top-level ordinary strings are unquoted; nested fields use the stock
aggregate renderer. Rendering reads the heap reached after call delivery. -/
def failPiece (heap : Heap) (value : Lists.Value) : Except Error (Array UInt8) := do
  let rendered ← stringRenderIn heap .str value
  match rendered.stringBytes? with
  | some bytes => return bytes
  | none => .error (.builtinType .fail value)

/-- Check the complete message size at each reached argument, including the
prefix and the separator actually inserted. Never publish a partial message. -/
def failWrite (heap : Heap) (sep : Array UInt8) :
    Array UInt8 → Bool → List Lists.Value → Except Error (Array UInt8)
  | written, _, [] => .ok written
  | written, first, value :: rest => do
    let piece ← failPiece heap value
    let glue := if first then #[] else sep
    checkSequenceSize (written.size + (glue.size + piece.size))
    failWrite heap sep (written ++ (glue ++ piece)) false rest

def failPrefix : Array UInt8 := "fail: ".toUTF8.data

/-- Never succeeds. This builtin owns no heap cells, frames, or iterators;
validation and rendering faults preserve the same reached caller state. -/
def failCall (actual : Actual) : Meaning Lists.Value := fun state =>
  let message := do
    let sep ← failSeparator none actual.keywords
    failWrite state.heap sep failPrefix true actual.positional
  match message with
  | .ok bytes => .error (.explicitFail bytes) state
  | .error error => .error error state

end Silmaril.Languages.Starlark.Functions.Builtins

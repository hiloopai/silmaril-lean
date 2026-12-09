module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs

/-! # The explicit named module object

The host returns a fresh immutable field object, not a dict or a loader
entry. Values are stored by reference, without freezing, copying or binding
members. Loader publication and explicit freeze use its heap edges normally.
-/

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject

open Lists

/-- Limit admitted expanded keyword entries before sorting (including a
repeat that would subsequently be replaced). -/
def memberLimit : Nat := 128

def put (fields : List (String × Lists.Value)) (field : String × Lists.Value) :
    List (String × Lists.Value) :=
  field :: fields.filter (fun old => old.1 != field.1)

/-- Go map insertion is last-wins; public field names are byte-lexicographic.
The checked argument carrier admits UTF-8 keyword names. -/
def members (actual : Actual) : List (String × Lists.Value) :=
  (actual.keywords.foldl put []).mergeSort (fun a b => decide (a.1 ≤ b.1))

/-- The constructor requires one positional ordinary string. Keyword `name`
is just a member, not a way to pass the positional parameter. -/
def unpack (actual : Actual) : Except Error (Array UInt8 × List (String × Lists.Value)) := do
  let [value] := actual.positional |
    throw (.builtinArity (.host .makeModule) 1 1 actual.positional.length)
  let some name := value.stringBytes? | throw (.builtinType (.host .makeModule) value)
  if actual.keywords.length > memberLimit then throw (.moduleMemberLimit actual.keywords.length)
  return (name, members actual)

def allocate (name : Array UInt8) (fields : List (String × Lists.Value)) : Meaning Lists.Value := fun state =>
  .ok (.moduleObj state.heap.size) { state with heap := state.heap.push ⟨.moduleObj name fields, false⟩ }

def call (actual : Actual) : Meaning Lists.Value := fun state =>
  match unpack actual with
  | .error err => .error err state
  | .ok (name, fields) => allocate name fields state

end Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject

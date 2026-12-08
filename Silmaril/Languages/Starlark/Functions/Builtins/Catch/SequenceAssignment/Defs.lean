module

public import Silmaril.Languages.Starlark.Functions.Builtins.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch.SequenceAssignment

open Lists

/-- A failed counted unpack has the requested and actual lengths already.
The equal case is not a reachable arity fault. -/
def arityBytes? (want got : Nat) : Option (Array UInt8) :=
  if got < want then some s!"too few values to unpack (got {got}, want {want})".toUTF8.data
  else if want < got then some s!"too many values to unpack (got {got}, want {want})".toUTF8.data
  else none

/-- Project only immediate values known to be non-iterable in the pinned
interpreter. An unsupported iterator or heap reference is not evidence of
Go non-iterability (`set` and rune views, for example). -/
def targetBytes? (value : Lists.Value) : Option (Array UInt8) :=
  match value with
  | .scalar _ | .string _ | .rawString _ | .bytes _ =>
    some s!"got {typeName value} in sequence assignment".toUTF8.data
  | _ => none

end Silmaril.Languages.Starlark.Functions.Builtins.Catch.SequenceAssignment

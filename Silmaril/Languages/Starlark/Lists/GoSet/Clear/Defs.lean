module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Validate a nonempty receiver's scalar snapshot before replacing it.
The replacement retains no members or bucket history. -/
def planClear (members : List Value) : Except Error (Option (List Value)) :=
  (Snapshot.memberCodes Runtime.inputLimit members).map fun _ => some []

/-- Like the pinned bound method, a typed empty set skips all mutation guards.
A nonempty set uses the same guarded, in-place edit path as the other methods. -/
def clearAt (address : Address) : Meaning Value := fun state =>
  match Runtime.readCell state.heap address with
  | .error error => .error error state
  | .ok ([], _) => .ok (.scalar .none) state
  | .ok (_ :: _, _) => Runtime.editMembers address planClear state

end Silmaril.Languages.Starlark.Lists.GoSet

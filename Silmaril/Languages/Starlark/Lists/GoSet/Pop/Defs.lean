module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Validate the whole reached snapshot before removing its first member.
The caller has already selected the original head and ruled out emptiness. -/
def planPop (members : List Value) : Except Error (Option (List Value)) :=
  (Snapshot.memberCodes Runtime.inputLimit members).map fun _ => some members.tail

/-- The pinned bound method observes the first representative before attempting
a guarded deletion. An empty set faults even if frozen or actively iterated. -/
def popAt (address : Address) : Meaning Value := fun state =>
  match Runtime.readCell state.heap address with
  | .error error => .error error state
  | .ok ([], _) => .error .setPopEmpty state
  | .ok (first :: _, _) => (Runtime.editMembers address planPop >>= fun _ => pure first) state

end Silmaril.Languages.Starlark.Lists.GoSet

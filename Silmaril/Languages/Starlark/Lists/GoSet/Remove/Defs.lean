module

public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- A validated miss is `remove: missing key` in the pinned implementation.
Keep every earlier fault and the exact ordered successor on a hit. -/
def planRemove (members : List Value) (key : Value) : Except Error (Option (List Value)) :=
  match planDiscard members key with
  | .ok none => .error .setRemoveMissing
  | result => result

def removeAt (address : Address) (key : Value) : Meaning Value :=
  Runtime.editMembers address (fun members => planRemove members key)

end Silmaril.Languages.Starlark.Lists.GoSet

module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Delete at the first equal code from an aligned, validated snapshot.
`none` means no edit; the value at the matching position is not reconstructed. -/
def eraseFirst (query : ScalarKey) : List Value → List ScalarKey → Option (List Value)
  | member :: rest, code :: codes =>
    if query = code then some rest else (eraseFirst query rest codes).map (member :: ·)
  | _, _ => none

/-- Validate the query and the entire snapshot before attempting removal. -/
def planDiscard (members : List Value) (key : Value) : Except Error (Option (List Value)) := do
  let query ← Runtime.keyCode key
  let codes ← Snapshot.memberCodes Runtime.inputLimit members
  .ok (eraseFirst query members codes)

def discardAt (address : Address) (key : Value) : Meaning Value :=
  Runtime.editMembers address (fun members => planDiscard members key)

end Silmaril.Languages.Starlark.Lists.GoSet

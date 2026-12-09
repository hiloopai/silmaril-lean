module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Plan an insertion into an ordered scalar snapshot. Check the entire reached
snapshot before accepting a duplicate; at capacity only a duplicate succeeds. -/
def planAdd (members : List Value) (key : Value) : Except Error (Option (List Value)) := do
  let code ← Runtime.keyCode key
  let codes ← Snapshot.memberCodes Runtime.inputLimit members
  if code ∈ codes then .ok none
  else if members.length < Runtime.inputLimit then .ok (some (members ++ [key]))
  else .error .setWorkLimit

/-- Insert without allocating a new cell. Faults and duplicates do not write. -/
def addAt (address : Address) (key : Value) : Meaning Value :=
  Runtime.editMembers address (fun members => planAdd members key)

end Silmaril.Languages.Starlark.Lists.GoSet

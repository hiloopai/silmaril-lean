module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Read a typed ordered snapshot, then scan at most `inputLimit` members
into detached storage. Neither operand is acquired as a language iterator. -/
def collectSnapshot (heap : Heap) (address : Address) (storage : Storage) : Except Error Storage := do
  let (members, _) ← Runtime.readCell heap address
  Runtime.collect heap Runtime.inputLimit members storage

def extendUnion (heap : Heap) (operand : Option Value) (storage : Storage) : Except Error Storage :=
  match operand with
  | none => .ok storage
  | some (.set address) => collectSnapshot heap address storage
  | some value => .error (.setUnionOperand value)

/-- Scan the receiver before the optional right snapshot. Work is bounded per
snapshot, and the number of distinct published members has its own cap. -/
def planUnion (heap : Heap) (receiver : Address) (operand : Option Value) : Except Error (List Value) := do
  let left ← collectSnapshot heap receiver empty
  let merged ← extendUnion heap operand left
  let members := merged.elements
  if members.length ≤ Runtime.inputLimit then .ok members else .error .setWorkLimit

/-- Allocate only after a successful plan. Even self-union and a zero-operand
copy create a fresh unfrozen cell and leave both input cells untouched. -/
def unionAt (receiver : Address) (operand : Option Value) : Meaning Value := fun state =>
  match planUnion state.heap receiver operand with
  | .error error => .error error state
  | .ok members => .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ }

end Silmaril.Languages.Starlark.Lists.GoSet

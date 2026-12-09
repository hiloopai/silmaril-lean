module

public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- A bounded replacement is needed only for a nonempty suffix. -/
def finishUpdate (members suffix : List Value) : Except Error (Option (List Value)) :=
  if suffix.isEmpty then .ok none
  else if members.length + suffix.length ≤ Runtime.inputLimit then .ok (some (members ++ suffix))
  else .error .setWorkLimit

/-- Validate both reached snapshots, then collect only the original operand
values missing from the receiver. Preserve the receiver prefix verbatim. -/
def planUpdate (heap : Heap) (operand members : List Value) : Except Error (Option (List Value)) := do
  let stored ← Snapshot.memberCodes Runtime.inputLimit members
  let incoming ← Snapshot.memberCodes Runtime.inputLimit operand
  let appended ← Runtime.collect heap Runtime.inputLimit (keepAbsent stored incoming operand) empty
  finishUpdate members appended.elements

/-- With no first insertion there is no mutation guard. A nonempty alias
would guard its own receiver through Go's temporary operand iterator; check
that case directly without changing the caller's iterator stack. -/
def updateAt (receiver : Address) (operand : Option Value) : Meaning Value := fun state =>
  match operand with
  | none => .ok (.scalar .none) state
  | some (.set right) =>
    match Runtime.readCell state.heap right with
    | .error error => .error error state
    | .ok ([], _) => .ok (.scalar .none) state
    | .ok (first :: rest, frozen) =>
      if right = receiver then .error (if frozen then .frozen receiver else .activeIteration receiver) state
      else Runtime.editMembers receiver (planUpdate state.heap (first :: rest)) state
  | some value => .error (.setUpdateOperand value) state

end Silmaril.Languages.Starlark.Lists.GoSet

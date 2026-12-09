module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- The codes come from the same receiver snapshot as the values. Match with
codes but keep the original receiver values, in their original order. -/
def keepAbsent (excluded codes : List ScalarKey) (members : List Value) : List Value :=
  (members.zip codes).filterMap fun (value, code) => if code ∈ excluded then none else some value

/-- The operand's typed read precedes the receiver's. Validate the receiver
first (the clone in Go), then the operand, even when no value can survive. -/
def differenceCandidates (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) := do
  let .set right := operand | .error (.setDifferenceOperand operand)
  let (excluded, _) ← Runtime.readCell heap right
  let (members, _) ← Runtime.readCell heap receiver
  let codes ← Snapshot.memberCodes Runtime.inputLimit members
  let denied ← Snapshot.memberCodes Runtime.inputLimit excluded
  return keepAbsent denied codes members

def planDifference (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) := do
  let survivors ← differenceCandidates heap receiver operand
  (Runtime.collect heap Runtime.inputLimit survivors empty).map Storage.elements

/-- No receiver or operand is mutated or acquired as a language iterator.
Only a complete plan can publish a fresh mutable result. -/
def differenceAt (receiver : Address) (operand : Value) : Meaning Value := fun state =>
  match planDifference state.heap receiver operand with
  | .error error => .error error state
  | .ok members => .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ }

end Silmaril.Languages.Starlark.Lists.GoSet

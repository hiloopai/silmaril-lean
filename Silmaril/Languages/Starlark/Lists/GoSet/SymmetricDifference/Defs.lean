module

public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- For exact set operands each right-hand key is visited once: exclude both
sides' common keys, keeping the original values of the receiver's survivors
before the operand's new values. The operand's typed read comes first. -/
def symmetricDifferenceCandidates (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) := do
  let .set right := operand | .error (.setSymmetricDifferenceOperand operand)
  let (rhs, _) ← Runtime.readCell heap right
  let (lhs, _) ← Runtime.readCell heap receiver
  let leftCodes ← Snapshot.memberCodes Runtime.inputLimit lhs
  let rightCodes ← Snapshot.memberCodes Runtime.inputLimit rhs
  return keepAbsent rightCodes leftCodes lhs ++ keepAbsent leftCodes rightCodes rhs

/-- Each input is bounded separately. Cap the distinct final result, not an
intermediate toggle count or the sum of both input lengths. -/
def planSymmetricDifference (heap : Heap) (receiver : Address) (operand : Value) : Except Error (List Value) := do
  let selected ← symmetricDifferenceCandidates heap receiver operand
  let members ← (Runtime.collect heap (2 * Runtime.inputLimit) selected empty).map Storage.elements
  if members.length ≤ Runtime.inputLimit then .ok members else .error .setWorkLimit

/-- The only heap write is the fresh mutable cell on success. -/
def symmetricDifferenceAt (receiver : Address) (operand : Value) : Meaning Value := fun state =>
  match planSymmetricDifference state.heap receiver operand with
  | .error error => .error error state
  | .ok members => .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ }

end Silmaril.Languages.Starlark.Lists.GoSet

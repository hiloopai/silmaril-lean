module

public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Admit the exact reached set profile only. The typed operand is read before
the receiver; then validate all receiver codes before all operand codes. -/
def planSubset (heap : Heap) (receiver : Address) (operand : Value) : Except Error Bool := do
  let .set right := operand | .error (.setSubsetOperand operand)
  let (rhs, _) ← Runtime.readCell heap right
  let (lhs, _) ← Runtime.readCell heap receiver
  let receiverCodes ← Snapshot.memberCodes Runtime.inputLimit lhs
  let operandCodes ← Snapshot.memberCodes Runtime.inputLimit rhs
  -- Reuse only the Boolean inclusion test, not the call or validation order.
  return codesSuperset operandCodes receiverCodes

/-- Neither input nor any other part of the reached state is changed on
success or failure; there is no allocation or language iterator acquisition. -/
def subsetAt (receiver : Address) (operand : Value) : Meaning Value := fun state =>
  match planSubset state.heap receiver operand with
  | .error error => .error error state
  | .ok flag => .ok (.scalar (.bool flag)) state

end Silmaril.Languages.Starlark.Lists.GoSet

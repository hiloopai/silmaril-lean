module

public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Check right-hand inclusion. This Boolean scan may stop at the first miss,
but its caller already validated both snapshots in full. -/
def codesSuperset (receiver operand : List ScalarKey) : Bool :=
  operand.all fun code => decide (code ∈ receiver)

/-- Admit the exact reached set profile only. The typed operand is read before
the receiver; then validate all receiver codes before all operand codes. -/
def planSuperset (heap : Heap) (receiver : Address) (operand : Value) : Except Error Bool := do
  let .set right := operand | .error (.setSupersetOperand operand)
  let (rhs, _) ← Runtime.readCell heap right
  let (lhs, _) ← Runtime.readCell heap receiver
  let receiverCodes ← Snapshot.memberCodes Runtime.inputLimit lhs
  let operandCodes ← Snapshot.memberCodes Runtime.inputLimit rhs
  return codesSuperset receiverCodes operandCodes

/-- Neither input nor any other part of the reached state is changed on
success or failure; there is no allocation or language iterator acquisition. -/
def supersetAt (receiver : Address) (operand : Value) : Meaning Value := fun state =>
  match planSuperset state.heap receiver operand with
  | .error error => .error error state
  | .ok flag => .ok (.scalar (.bool flag)) state

end Silmaril.Languages.Starlark.Lists.GoSet

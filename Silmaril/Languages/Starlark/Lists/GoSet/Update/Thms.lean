module

public import Silmaril.Languages.Starlark.Lists.GoSet.Update.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Update

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem finishesUpdate_iff (members suffix : List Value) (out : Except Error (Option (List Value))) :
    FinishesUpdate members suffix out ↔ finishUpdate members suffix = out := Proofs.finishesUpdate_iff members suffix out

theorem plansUpdate_iff (heap : Heap) (operand members : List Value) (out : Except Error (Option (List Value))) :
    PlansUpdate operand members out ↔ planUpdate heap operand members = out := Proofs.plansUpdate_iff heap operand members out

theorem updates_iff (state : State) (receiver : Address) (operand : Option Value) (out : Outcome Value) :
    Updates state receiver operand out ↔ updateAt receiver operand state = out := Proofs.updates_iff state receiver operand out

theorem updateAt_error_preserves {state final : State} {receiver : Address} {operand : Option Value} {error : Error}
    (ran : updateAt receiver operand state = .error error final) : final = state := Proofs.updateAt_error_preserves ran

/-- Success does not allocate. A nonempty suffix is published only at the
bound receiver address, retaining all old members and the non-heap frame. -/
theorem updateAt_frame {state final : State} {receiver : Address} {operand : Option Value} {value : Value}
    (ran : updateAt receiver operand state = .ok value final) : value = .scalar .none ∧
      (final = state ∨ ∃ members suffix, suffix ≠ [] ∧ (members ++ suffix).length ≤ Runtime.inputLimit ∧
        state.heap[receiver]? = some ⟨.set members, false⟩ ∧
        final.heap[receiver]? = some ⟨.set (members ++ suffix), false⟩ ∧
        (∀ other, other ≠ receiver → final.heap[other]? = state.heap[other]?) ∧
        final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
        final.slots = state.slots ∧ final.iterators = state.iterators) := Proofs.updateAt_frame ran

end Silmaril.Languages.Starlark.Lists.GoSet

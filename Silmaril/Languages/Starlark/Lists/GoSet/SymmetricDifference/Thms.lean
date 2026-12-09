module

public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.SymmetricDifference

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

/-- Both input snapshots are bounded independently before ordered collection. -/
theorem selectsSymmetricDifference_bound {heap : Heap} {receiver : Address} {operand : Value} {members : List Value}
    (ran : SelectsSymmetricDifference heap receiver operand (.ok members)) : members.length ≤ 2 * Runtime.inputLimit :=
  Proofs.Languages.Starlark.Lists.GoSet.selectsSymmetricDifference_bound ran

/-- The bounded snapshot and ordered collection rules describe the exact
result, including which operand supplied each stored value and its order. -/
theorem plansSymmetricDifference_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error (List Value)) :
    PlansSymmetricDifference heap receiver operand out ↔ planSymmetricDifference heap receiver operand = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansSymmetricDifference_iff heap receiver operand out

theorem symmetricDifferences_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    SymmetricDifferences state receiver operand out ↔ symmetricDifferenceAt receiver operand state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.symmetricDifferences_iff state receiver operand out

theorem symmetricDifferenceAt_error_preserves {state final : State} {receiver : Address} {operand : Value} {error : Error}
    (ran : symmetricDifferenceAt receiver operand state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.symmetricDifferenceAt_error_preserves ran

/-- Exactly one bounded, mutable set cell is appended even when the original
sets are frozen, actively iterated or aliases of one another. -/
theorem symmetricDifferenceAt_fresh_frame {state final : State} {receiver : Address} {operand value : Value}
    (ran : symmetricDifferenceAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.symmetricDifferenceAt_fresh_frame ran

end Silmaril.Languages.Starlark.Lists.GoSet

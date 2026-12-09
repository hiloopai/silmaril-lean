module

public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Difference

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem keepsAbsent_iff (excluded : List ScalarKey) {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (checked : Snapshot.CodesMembers fuel members (.ok codes)) (survivors : List Value) :
    KeepsAbsent excluded members codes survivors ↔ keepAbsent excluded codes members = survivors :=
  Proofs.Languages.Starlark.Lists.GoSet.keepsAbsent_iff excluded checked survivors

/-- The stable subsequence never grows beyond the original receiver. -/
theorem keepsAbsent_bound {excluded codes : List ScalarKey} {members survivors : List Value}
    (ran : KeepsAbsent excluded members codes survivors) : survivors.length ≤ members.length :=
  Proofs.Languages.Starlark.Lists.GoSet.keepsAbsent_bound ran

/-- The bounded snapshot and ordered collection rules describe the exact
result, including which operand supplied each stored value and its order. -/
theorem plansDifference_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error (List Value)) :
    PlansDifference heap receiver operand out ↔ planDifference heap receiver operand = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansDifference_iff heap receiver operand out

theorem differences_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    Differences state receiver operand out ↔ differenceAt receiver operand state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.differences_iff state receiver operand out

theorem differenceAt_error_preserves {state final : State} {receiver : Address} {operand : Value} {error : Error}
    (ran : differenceAt receiver operand state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.differenceAt_error_preserves ran

/-- Exactly one bounded, mutable set cell is appended even when the original
sets are frozen, actively iterated or aliases of one another. -/
theorem differenceAt_fresh_frame {state final : State} {receiver : Address} {operand value : Value}
    (ran : differenceAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.differenceAt_fresh_frame ran

end Silmaril.Languages.Starlark.Lists.GoSet

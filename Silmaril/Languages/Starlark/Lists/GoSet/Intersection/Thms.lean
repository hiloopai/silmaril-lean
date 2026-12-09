module

public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Intersection

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem selectsHits_iff (receiver : List ScalarKey) (fuel : Nat) (keys : List Value) (out : Except Error (List Value)) :
    SelectsHits receiver fuel keys out ↔ selectHits receiver fuel keys = out :=
  Proofs.Languages.Starlark.Lists.GoSet.selectsHits_iff receiver fuel keys out

/-- The whole operand is bounded even when it has no hits. -/
theorem selectsHits_bound {receiver : List ScalarKey} {fuel : Nat} {keys hits : List Value}
    (ran : SelectsHits receiver fuel keys (.ok hits)) : hits.length ≤ keys.length ∧ keys.length ≤ fuel :=
  Proofs.Languages.Starlark.Lists.GoSet.selectsHits_bound ran

/-- The bounded snapshot and ordered collection rules describe the exact
result, including which operand supplied each stored value and its order. -/
theorem plansIntersection_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error (List Value)) :
    PlansIntersection heap receiver operand out ↔ planIntersection heap receiver operand = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansIntersection_iff heap receiver operand out

theorem intersections_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    Intersections state receiver operand out ↔ intersectionAt receiver operand state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.intersections_iff state receiver operand out

theorem intersectionAt_error_preserves {state final : State} {receiver : Address} {operand : Value} {error : Error}
    (ran : intersectionAt receiver operand state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.intersectionAt_error_preserves ran

/-- Exactly one bounded, mutable set cell is appended even when the original
sets are frozen, actively iterated or aliases of one another. -/
theorem intersectionAt_fresh_frame {state final : State} {receiver : Address} {operand value : Value}
    (ran : intersectionAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.intersectionAt_fresh_frame ran

end Silmaril.Languages.Starlark.Lists.GoSet

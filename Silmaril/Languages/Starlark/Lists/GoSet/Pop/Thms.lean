module

public import Silmaril.Languages.Starlark.Lists.GoSet.Pop.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Pop

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem plansPop_iff (members : List Value) (out : Except Error (Option (List Value))) :
    PlansPop members out ↔ planPop members = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansPop_iff members out

theorem pops_iff (state : State) (address : Address) (out : Outcome Value) :
    Pops state address out ↔ popAt address state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.pops_iff state address out

/-- Dropping a validated first member has the same deletion plan as discarding
its own key. Pop does not need a second lookup or reconstruct a representative. -/
theorem planPop_discards_head {first : Value} {rest : List Value} {codes : List ScalarKey}
    (valid : Snapshot.CodesMembers Runtime.inputLimit (first :: rest) (.ok codes)) :
    PlansDiscard (first :: rest) first (.ok (some rest)) :=
  Proofs.Languages.Starlark.Lists.GoSet.planPop_discards_head valid

theorem popAt_error_preserves {state final : State} {address : Address} {error : Error}
    (ran : popAt address state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.popAt_error_preserves ran

/-- The typed empty-set fault precedes both mutation guards. -/
theorem popAt_empty {state : State} {address : Address} {frozen : Bool}
    (cell : state.heap[address]? = some ⟨.set [], frozen⟩) : popAt address state = .error .setPopEmpty state :=
  Proofs.Languages.Starlark.Lists.GoSet.popAt_empty cell

/-- Return the actual head, leaving the original tail at the same address
and preserving all other cells and the non-heap frame. -/
theorem popAt_nonempty_alias {state : State} {address : Address} {first : Value} {rest : List Value}
    {codes : List ScalarKey} (cell : state.heap[address]? = some ⟨.set (first :: rest), false⟩)
    (inactive : address ∉ state.iterators) (valid : Snapshot.CodesMembers Runtime.inputLimit (first :: rest) (.ok codes)) :
    ∃ final, popAt address state = .ok first final ∧
      (first :: rest).length ≤ Runtime.inputLimit ∧ final.heap[address]? = some ⟨.set rest, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.popAt_nonempty_alias cell inactive valid

end Silmaril.Languages.Starlark.Lists.GoSet

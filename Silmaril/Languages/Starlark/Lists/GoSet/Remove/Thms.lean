module

public import Silmaril.Languages.Starlark.Lists.GoSet.Remove.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Remove

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem plansRemove_iff (members : List Value) (key : Value) (out : Except Error (Option (List Value))) :
    PlansRemove members key out ↔ planRemove members key = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansRemove_iff members key out

theorem removes_iff (state : State) (address : Address) (key : Value) (out : Outcome Value) :
    Removes state address key out ↔ removeAt address key state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.removes_iff state address key out

theorem removeAt_error_preserves {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : removeAt address key state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.removeAt_error_preserves ran

/-- Guard or validation faults are not replaced with the missing-key fault. -/
theorem removeAt_preserves_discard_fault {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : discardAt address key state = .error error final) : removeAt address key state = .error error final :=
  Proofs.Languages.Starlark.Lists.GoSet.removeAt_preserves_discard_fault ran

theorem removeAt_missing {state : State} {address : Address} {key : Value} {members : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok none)) : removeAt address key state = .error .setRemoveMissing state :=
  Proofs.Languages.Starlark.Lists.GoSet.removeAt_missing cell inactive plan

/-- Hits use exactly discard's ordered successor and same-cell frame, with
at most the checked member bound and exactly one representative removed. -/
theorem removeAt_hit_alias {state : State} {address : Address} {key : Value} {members next : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok (some next))) :
    ∃ final, removeAt address key state = .ok (.scalar .none) final ∧
      discardAt address key state = .ok (.scalar .none) final ∧
      next.length + 1 = members.length ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[address]? = some ⟨.set next, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.removeAt_hit_alias cell inactive plan

end Silmaril.Languages.Starlark.Lists.GoSet

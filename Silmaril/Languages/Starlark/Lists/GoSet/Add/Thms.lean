module

public import Silmaril.Languages.Starlark.Lists.GoSet.Add.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Add

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem plansAdd_iff (members : List Value) (key : Value) (out : Except Error (Option (List Value))) :
    PlansAdd members key out ↔ planAdd members key = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansAdd_iff members key out

theorem adds_iff (state : State) (address : Address) (key : Value) (out : Outcome Value) :
    Adds state address key out ↔ addAt address key state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.adds_iff state address key out

theorem addAt_error_preserves {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : addAt address key state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.addAt_error_preserves ran

/-- Fresh insertion extends the ordered cell seen by every alias at the same
address, leaving all other cells and the non-heap frame unchanged. -/
theorem addAt_append_alias {state : State} {address : Address} {key : Value} {members next : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansAdd members key (.ok (some next))) :
    ∃ final, addAt address key state = .ok (.scalar .none) final ∧
      next = members ++ [key] ∧ next.length ≤ Runtime.inputLimit ∧
      final.heap[address]? = some ⟨.set next, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.addAt_append_alias cell inactive plan

open GoDictionary.Abstraction in
/-- Below the cap, the snapshot plan agrees with related scalar storage:
lookup hit is a no-op; on a miss, insertion exposes exactly the same members. -/
theorem planAdd_related (heap : Heap) (address : Address) (storage : Storage) (entries : List Entry)
    (value : Starlark.Value) (frozen : Bool) (related : Related heap scalarProfile storage.table entries)
    (room : entries.length < Runtime.inputLimit)
    (cell : heap[address]? = some ⟨.set storage.elements, frozen⟩) :
    ∃ hit, lookupEntry heap scalarProfile storage.table (.scalar value) = .ok hit ∧
      (match hit with
      | some _ => planAdd storage.elements (.scalar value) = .ok none
      | none => ∃ next, GoSet.insert heap storage (.scalar value) = .ok next ∧
          planAdd storage.elements (.scalar value) = .ok (some next.elements)) :=
  Proofs.Languages.Starlark.Lists.GoSet.planAdd_related heap address storage entries value frozen related room cell

end Silmaril.Languages.Starlark.Lists.GoSet

module

public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Discard

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem erasesFirst_iff (query : ScalarKey) (members : List Value) (codes : List ScalarKey)
    (aligned : members.length = codes.length) (out : Option (List Value)) :
    ErasesFirst query members codes out ↔ eraseFirst query members codes = out :=
  Proofs.Languages.Starlark.Lists.GoSet.erasesFirst_iff query members codes aligned out

theorem plansDiscard_iff (members : List Value) (key : Value) (out : Except Error (Option (List Value))) :
    PlansDiscard members key out ↔ planDiscard members key = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansDiscard_iff members key out

/-- The removed member is an original representative. The surviving prefix
and suffix are kept verbatim and concatenated in their original order. -/
theorem planDiscard_removes_one {members next : List Value} {key : Value}
    (plan : PlansDiscard members key (.ok (some next))) :
    ∃ (front rest : List Value) (member : Value) (query : ScalarKey),
      members = front ++ member :: rest ∧ next = front ++ rest ∧
      Snapshot.CodesKey key (.ok query) ∧ Snapshot.CodesKey member (.ok query) :=
  Proofs.Languages.Starlark.Lists.GoSet.planDiscard_removes_one plan

/-- Successful plans select a removal exactly when ordered scalar membership
would report a hit. The guard belongs to the edit, not to membership. -/
theorem planDiscard_contains {heap : Heap} {address : Address} {members : List Value}
    {frozen : Bool} {key : Value} {next : Option (List Value)}
    (cell : heap[address]? = some ⟨.set members, frozen⟩) (plan : PlansDiscard members key (.ok next)) :
    Snapshot.contains heap address key = .ok next.isSome :=
  Proofs.Languages.Starlark.Lists.GoSet.planDiscard_contains cell plan

theorem discards_iff (state : State) (address : Address) (key : Value) (out : Outcome Value) :
    Discards state address key out ↔ discardAt address key state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.discards_iff state address key out

theorem discardAt_error_preserves {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : discardAt address key state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.discardAt_error_preserves ran

theorem discardAt_absent {state : State} {address : Address} {key : Value} {members : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok none)) : discardAt address key state = .ok (.scalar .none) state :=
  Proofs.Languages.Starlark.Lists.GoSet.discardAt_absent cell inactive plan

theorem discardAt_remove_alias {state : State} {address : Address} {key : Value} {members next : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok (some next))) :
    ∃ final, discardAt address key state = .ok (.scalar .none) final ∧
      next.length + 1 = members.length ∧ final.heap[address]? = some ⟨.set next, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.GoSet.discardAt_remove_alias cell inactive plan

end Silmaril.Languages.Starlark.Lists.GoSet

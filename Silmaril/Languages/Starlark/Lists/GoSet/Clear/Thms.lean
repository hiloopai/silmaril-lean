module

public import Silmaril.Languages.Starlark.Lists.GoSet.Clear.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Clear

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

theorem plansClear_iff (members : List Value) (out : Except Error (Option (List Value))) :
    PlansClear members out ↔ planClear members = out :=
  Proofs.Languages.Starlark.Lists.GoSet.plansClear_iff members out

theorem clears_iff (state : State) (address : Address) (out : Outcome Value) :
    Clears state address out ↔ clearAt address state = out :=
  Proofs.Languages.Starlark.Lists.GoSet.clears_iff state address out

theorem clearAt_error_preserves {state final : State} {address : Address} {error : Error}
    (ran : clearAt address state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Lists.GoSet.clearAt_error_preserves ran

/-- A typed empty set is an unchanged success regardless of freeze or an
active guard for its address. -/
theorem clearAt_empty {state : State} {address : Address} {frozen : Bool}
    (cell : state.heap[address]? = some ⟨.set [], frozen⟩) : clearAt address state = .ok (.scalar .none) state :=
  Proofs.Languages.Starlark.Lists.GoSet.clearAt_empty cell

/-- Successful nonempty clear preserves the receiver address and the full
frame, empties exactly that cell, and makes a second call a no-op. -/
theorem clearAt_nonempty_alias {state : State} {address : Address} {first : Value} {rest : List Value}
    {codes : List ScalarKey} (cell : state.heap[address]? = some ⟨.set (first :: rest), false⟩)
    (inactive : address ∉ state.iterators) (valid : Snapshot.CodesMembers Runtime.inputLimit (first :: rest) (.ok codes)) :
    ∃ final, clearAt address state = .ok (.scalar .none) final ∧
      (first :: rest).length ≤ Runtime.inputLimit ∧ final.heap[address]? = some ⟨.set [], false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators ∧
      clearAt address final = .ok (.scalar .none) final :=
  Proofs.Languages.Starlark.Lists.GoSet.clearAt_nonempty_alias cell inactive valid

end Silmaril.Languages.Starlark.Lists.GoSet

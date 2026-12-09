module

public import Silmaril.Languages.Starlark.Lists.GoSet.Remove.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

theorem plansRemove_iff (members : List Value) (key : Value) (out : Except Error (Option (List Value))) :
    PlansRemove members key out ↔ planRemove members key = out := by
  have sound {out} (ran : PlansRemove members key out) : planRemove members key = out := by
    cases ran with
    | fault plan | missing plan | hit plan => simp [planRemove, (plansDiscard_iff ..).mp plan]
  refine ⟨sound, fun equal => ?_⟩
  suffices ∃ result, PlansRemove members key result by
    obtain ⟨_, ran⟩ := this
    exact ((sound ran).symm.trans equal) ▸ ran
  cases ran : planDiscard members key with
  | error => exact ⟨_, .fault ((plansDiscard_iff ..).mpr ran)⟩
  | ok next =>
    cases next with
    | none => exact ⟨_, .missing ((plansDiscard_iff ..).mpr ran)⟩
    | some => exact ⟨_, .hit ((plansDiscard_iff ..).mpr ran)⟩

theorem removes_iff (state : State) (address : Address) (key : Value) (out : Outcome Value) :
    Removes state address key out ↔ removeAt address key state = out :=
  Runtime.editsMembers_iff state address _ _ (fun members result => plansRemove_iff members key result) out

theorem removeAt_error_preserves {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : removeAt address key state = .error error final) : final = state := by
  cases (removes_iff ..).mpr ran <;> rfl

theorem removeAt_preserves_discard_fault {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : discardAt address key state = .error error final) : removeAt address key state = .error error final := by
  apply (removes_iff ..).mp
  cases (discards_iff ..).mpr ran with
  | guarded guard => exact .guarded guard
  | fault read inactive plan => exact .fault read inactive (.fault plan)

theorem removeAt_missing {state : State} {address : Address} {key : Value} {members : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok none)) : removeAt address key state = .error .setRemoveMissing state :=
  (removes_iff ..).mp (.fault (.live cell) inactive (.missing plan))

theorem removeAt_hit_alias {state : State} {address : Address} {key : Value} {members next : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok (some next))) :
    ∃ final, removeAt address key state = .ok (.scalar .none) final ∧
      discardAt address key state = .ok (.scalar .none) final ∧
      next.length + 1 = members.length ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[address]? = some ⟨.set next, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  have discard := (discards_iff ..).mp (.replace (.live cell) inactive plan)
  have remove := (removes_iff ..).mp (.replace (.live cell) inactive (.hit plan))
  obtain ⟨final, ran, shorter, read, others, size, bindings, slots, iterators⟩ :=
    discardAt_remove_alias cell inactive plan
  refine ⟨final, remove.trans (discard.symm.trans ran), ran, shorter, ?_, read, others, size, bindings, slots, iterators⟩
  cases plan with
  | result _ stored _ => exact Snapshot.codesMembers_bound stored

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet

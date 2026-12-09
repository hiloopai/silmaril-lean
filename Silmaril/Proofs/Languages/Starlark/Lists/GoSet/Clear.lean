module

public import Silmaril.Languages.Starlark.Lists.GoSet.Clear.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

theorem plansClear_iff (members : List Value) (out : Except Error (Option (List Value))) :
    PlansClear members out ↔ planClear members = out := by
  constructor
  · intro ran
    cases ran with
    | fault checked | wipe checked => simp [planClear, (Snapshot.codesMembers_iff ..).mp checked, Except.map]
  · intro equal
    subst out
    cases checked : Snapshot.memberCodes Runtime.inputLimit members with
    | error => simpa [planClear, checked, Except.map] using PlansClear.fault ((Snapshot.codesMembers_iff ..).mpr checked)
    | ok => simpa [planClear, checked, Except.map] using PlansClear.wipe ((Snapshot.codesMembers_iff ..).mpr checked)

theorem clears_iff (state : State) (address : Address) (out : Outcome Value) :
    Clears state address out ↔ clearAt address state = out := by
  have edit := Runtime.editsMembers_iff state address planClear PlansClear plansClear_iff out
  constructor
  · intro ran
    cases ran with
    | readFault observed | empty observed => simp [clearAt, (Runtime.observes_iff ..).mp observed]
    | nonempty observed editRun => simpa [clearAt, (Runtime.observes_iff ..).mp observed] using edit.mp editRun
  · intro equal
    cases read : Runtime.readCell state.heap address with
    | error error =>
      have result : .error error state = out := by simpa [clearAt, read] using equal
      exact result ▸ .readFault ((Runtime.observes_iff ..).mpr read)
    | ok snapshot =>
      obtain ⟨members, frozen⟩ := snapshot
      cases members with
      | nil =>
        have result : .ok (.scalar .none) state = out := by simpa [clearAt, read] using equal
        exact result ▸ .empty ((Runtime.observes_iff ..).mpr read)
      | cons first rest =>
        exact .nonempty ((Runtime.observes_iff ..).mpr read) (edit.mpr (by simpa [clearAt, read] using equal))

theorem clearAt_error_preserves {state final : State} {address : Address} {error : Error}
    (ran : clearAt address state = .error error final) : final = state := by
  cases (clears_iff ..).mpr ran with
  | readFault => rfl
  | nonempty _ edit => cases edit <;> rfl

theorem clearAt_empty {state : State} {address : Address} {frozen : Bool}
    (cell : state.heap[address]? = some ⟨.set [], frozen⟩) : clearAt address state = .ok (.scalar .none) state :=
  (clears_iff ..).mp (.empty (.live cell))

theorem clearAt_nonempty_alias {state : State} {address : Address} {first : Value} {rest : List Value}
    {codes : List ScalarKey} (cell : state.heap[address]? = some ⟨.set (first :: rest), false⟩)
    (inactive : address ∉ state.iterators) (valid : Snapshot.CodesMembers Runtime.inputLimit (first :: rest) (.ok codes)) :
    ∃ final, clearAt address state = .ok (.scalar .none) final ∧
      (first :: rest).length ≤ Runtime.inputLimit ∧ final.heap[address]? = some ⟨.set [], false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators ∧
      clearAt address final = .ok (.scalar .none) final := by
  have ran := (clears_iff ..).mp (.nonempty (.live cell) (.replace (.live cell) inactive (.wipe valid)))
  have inside := (Array.getElem?_eq_some_iff.mp cell).choose
  have cleared := Array.getElem?_setIfInBounds_self_of_lt (a := (⟨.set [], false⟩ : Cell)) inside
  refine ⟨_, ran, Snapshot.codesMembers_bound valid, cleared, ?_, by simp, rfl, rfl, rfl, clearAt_empty cleared⟩
  intro other otherNe
  exact Array.getElem?_setIfInBounds_ne (Ne.symm otherNe)

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet

module

public import Silmaril.Languages.Starlark.Lists.GoSet.Pop.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

theorem plansPop_iff (members : List Value) (out : Except Error (Option (List Value))) :
    PlansPop members out ↔ planPop members = out := by
  constructor
  · intro ran
    cases ran with
    | fault checked | dropHead checked => simp [planPop, (Snapshot.codesMembers_iff ..).mp checked, Except.map]
  · intro equal
    subst out
    cases checked : Snapshot.memberCodes Runtime.inputLimit members with
    | error => simpa [planPop, checked, Except.map] using PlansPop.fault ((Snapshot.codesMembers_iff ..).mpr checked)
    | ok => simpa [planPop, checked, Except.map] using PlansPop.dropHead ((Snapshot.codesMembers_iff ..).mpr checked)

private theorem bind_resume {α β : Type} (action : Meaning α) (next : α → Meaning β) (state : State) :
    (action >>= next) state = Outcome.resume (action state) next := by
  change EStateM.bind action next state = _
  unfold EStateM.bind Outcome.resume
  cases action state <;> rfl

theorem pops_iff (state : State) (address : Address) (out : Outcome Value) :
    Pops state address out ↔ popAt address state = out := by
  have edit := Runtime.editsMembers_iff state address planPop PlansPop plansPop_iff
  constructor
  · intro ran
    cases ran with
    | readFault observed | empty observed => simp [popAt, (Runtime.observes_iff ..).mp observed]
    | nonempty observed edited =>
      simp only [popAt, (Runtime.observes_iff ..).mp observed, bind_resume, (edit _).mp edited]
  · intro equal
    subst out
    cases read : Runtime.readCell state.heap address with
    | error => simpa [popAt, read] using Pops.readFault ((Runtime.observes_iff ..).mpr read)
    | ok snapshot =>
      obtain ⟨members, frozen⟩ := snapshot
      cases members with
      | nil => simpa [popAt, read] using Pops.empty ((Runtime.observes_iff ..).mpr read)
      | cons => simpa only [popAt, read, bind_resume] using Pops.nonempty ((Runtime.observes_iff ..).mpr read) ((edit _).mpr rfl)

theorem planPop_discards_head {first : Value} {rest : List Value} {codes : List ScalarKey}
    (valid : Snapshot.CodesMembers Runtime.inputLimit (first :: rest) (.ok codes)) :
    PlansDiscard (first :: rest) first (.ok (some rest)) := by
  cases valid with
  | cons head tail => exact .result head (.cons head tail) (.hit (front := []) (before := []) rfl rfl rfl (by simp))

theorem popAt_error_preserves {state final : State} {address : Address} {error : Error}
    (ran : popAt address state = .error error final) : final = state := by
  unfold popAt at ran
  split at ran <;> try (cases ran; rfl)
  rw [bind_resume] at ran
  unfold Runtime.editMembers at ran
  split at ran <;> cases ran <;> rfl

theorem popAt_empty {state : State} {address : Address} {frozen : Bool}
    (cell : state.heap[address]? = some ⟨.set [], frozen⟩) : popAt address state = .error .setPopEmpty state :=
  (pops_iff ..).mp (.empty (.live cell))

theorem popAt_nonempty_alias {state : State} {address : Address} {first : Value} {rest : List Value}
    {codes : List ScalarKey} (cell : state.heap[address]? = some ⟨.set (first :: rest), false⟩)
    (inactive : address ∉ state.iterators) (valid : Snapshot.CodesMembers Runtime.inputLimit (first :: rest) (.ok codes)) :
    ∃ final, popAt address state = .ok first final ∧
      (first :: rest).length ≤ Runtime.inputLimit ∧ final.heap[address]? = some ⟨.set rest, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  have ran := (pops_iff ..).mp (.nonempty (.live cell) (.replace (.live cell) inactive (.dropHead valid)))
  have inside := (Array.getElem?_eq_some_iff.mp cell).choose
  refine ⟨_, ran, Snapshot.codesMembers_bound valid, Array.getElem?_setIfInBounds_self_of_lt inside,
    ?_, by simp, rfl, rfl, rfl⟩
  intro other otherNe
  exact Array.getElem?_setIfInBounds_ne (Ne.symm otherNe)

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet

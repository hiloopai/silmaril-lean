module

public import Silmaril.Languages.Starlark.Functions.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions

open Silmaril.Languages.Starlark (AugmentedOp Binding)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)

theorem appliesIndexedSet_iff (state : State) (operation : IndexedSetOperation) (out : Outcome Value) :
    AppliesIndexedSet state operation out ↔ operation.apply state = out := by
  constructor
  · intro ran
    cases ran with
    | union ran => exact (GoSet.unions_iff ..).mp ran
    | difference ran => exact (GoSet.differences_iff ..).mp ran
    | intersection ran => exact (GoSet.intersections_iff ..).mp ran
    | symmetricDifference ran => exact (GoSet.symmetricDifferences_iff ..).mp ran
  · intro ran
    cases operation with
    | union => exact .union ((GoSet.unions_iff ..).mpr ran)
    | difference => exact .difference ((GoSet.differences_iff ..).mpr ran)
    | intersection => exact .intersection ((GoSet.intersections_iff ..).mpr ran)
    | symmetricDifference => exact .symmetricDifference ((GoSet.symmetricDifferences_iff ..).mpr ran)

theorem finishesIndexAugment_iff (target index : Value) (op : AugmentedOp) (previous : Value)
    (rhs : Outcome Value) (out : Outcome Flow) :
    FinishesIndexAugment target index op previous rhs out ↔ finishIndexAugment target index op previous rhs = out := by
  constructor
  · intro ran
    cases ran with
    | rhsFault => rfl
    | ordinary dispatch => simp only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch]
    | setOperation dispatch ran =>
      simp only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch, (appliesIndexedSet_iff ..).mp ran]
  · rintro rfl
    cases rhs with
    | error => exact .rhsFault
    | ok value state =>
      cases dispatch : indexedSetOperation target op previous value with
      | none => simpa only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch] using
          (FinishesIndexAugment.ordinary (index := index) (state := state) dispatch)
      | some operation => simpa only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch] using
          (FinishesIndexAugment.setOperation (index := index) dispatch ((appliesIndexedSet_iff state operation _).mpr rfl))

theorem finishSavedIndex_agrees (program : Program) (available : List DeclarationId) (state : State)
    (op : AugmentedOp) (receiver subscript previous rhs : Binding)
    (target index old value : Value) (out : Outcome Flow)
    (saved : savedIndexOperands state receiver subscript previous rhs = .ok (target, index, old, value)) :
    Exec program available state (.augmentSavedIndex op receiver subscript previous rhs) out ↔
      FinishesIndexAugment target index op old (.ok value state) out := by
  refine ⟨?_, Exec.augmentSavedIndex saved⟩
  intro ran
  cases ran with
  | augmentSavedIndex looked finished =>
    rw [saved] at looked
    cases looked
    exact finished
  | augmentSavedIndexReadError looked => rw [saved] at looked; cases looked

private theorem indexedSetApply_after_plan (operation : IndexedSetOperation) (state : State) :
    operation.apply state =
      match operation.plan state.heap with
      | .error error => .error error state
      | .ok members => .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set members, false⟩ } := by
  cases operation <;> rfl

private theorem finishIndexTarget_after_plan (target index previous value : Value) (op : AugmentedOp)
    (reached : State) (operation : IndexedSetOperation)
    (selected : indexedSetOperation target op previous value = some operation) :
    finishIndexAugment target index op previous (.ok value reached) =
      match operation.plan reached.heap with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex target index (.set reached.heap.size) allocated) fun _ => pure .next := by
  simp only [finishIndexAugment, Outcome.resume, applyIndexedAugment, selected, indexedSetApply_after_plan]
  cases operation.plan reached.heap <;> rfl

theorem finishIndexSet_after_plan (receiver : Address) (index previous value : Value) (op : AugmentedOp)
    (reached : State) (operation : IndexedSetOperation)
    (selected : indexedSetOperation (.list receiver) op previous value = some operation) :
    finishIndexAugment (.list receiver) index op previous (.ok value reached) =
      match operation.plan reached.heap with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex (.list receiver) index (.set reached.heap.size) allocated) fun _ => pure .next :=
  finishIndexTarget_after_plan (.list receiver) index previous value op reached operation selected

theorem finishDictSet_after_plan (receiver : Address) (key previous value : Value) (op : AugmentedOp)
    (reached : State) (operation : IndexedSetOperation)
    (selected : indexedSetOperation (.dict receiver) op previous value = some operation) :
    finishIndexAugment (.dict receiver) key op previous (.ok value reached) =
      match operation.plan reached.heap with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeDict receiver key (.set reached.heap.size) allocated) fun _ => pure .next :=
  finishIndexTarget_after_plan (.dict receiver) key previous value op reached operation selected

theorem finishIndexUnion_after_plan (receiver left right : Address) (index : Value) (reached : State) :
    finishIndexAugment (.list receiver) index .bitOr (.set left) (.ok (.set right) reached) =
      match GoSet.planUnion reached.heap left (some (.set right)) with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex (.list receiver) index (.set reached.heap.size) allocated) fun _ => pure .next := by
  exact finishIndexSet_after_plan receiver index (.set left) (.set right) .bitOr reached (.union left right) rfl

end Silmaril.Proofs.Languages.Starlark.Functions

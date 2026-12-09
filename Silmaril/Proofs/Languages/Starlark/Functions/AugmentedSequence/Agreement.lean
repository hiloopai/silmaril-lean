module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Languages.Starlark.Lists.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.AugmentedSequence

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering (denoteExpr)
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)

theorem string_add (left right : String) (state : State) :
    applyAugmented .add (.string left) (.string right) state =
      match checkSequenceSize (left.utf8ByteSize + right.utf8ByteSize) with
      | .ok () => .ok (.string (left ++ right)) state
      | .error error => .error error state := by
  change Lists.ScalarOp.apply (.binary .add) [.string left, .string right] state = _
  rw [Lists.ScalarOp.apply]
  cases checkSequenceSize (left.utf8ByteSize + right.utf8ByteSize) with
  | ok doneValue => cases doneValue; rfl
  | error => rfl

theorem string_mul (text : String) (count : Int) (state : State) :
    let out := match checkedRepeatCount text.utf8ByteSize count with
      | .ok copies => EStateM.Result.ok (.string (if copies = 0 then "" else String.ofList (repeatFields text.toList copies))) state
      | .error error => EStateM.Result.error error state
    applyAugmented .mul (.string text) (.scalar (.int count)) state = out ∧
      applyAugmented .mul (.scalar (.int count)) (.string text) state = out := by
  simp only
  have reversed : applyAugmented .mul (.scalar (.int count)) (.string text) state =
      applyAugmented .mul (.string text) (.scalar (.int count)) state := rfl
  rw [reversed]
  constructor <;>
    (change Lists.ScalarOp.apply (.binary .mul) [.string text, .scalar (.int count)] state = _;
      rw [Lists.ScalarOp.apply]; cases checkedRepeatCount text.utf8ByteSize count <;> rfl)

theorem tuple_add (left right : Address) (lhs rhs : List Lists.Value) (state : State)
    (readLeft : tupleElements left state = .ok lhs state)
    (readRight : tupleElements right state = .ok rhs state) :
    applyAugmented .add (.tuple left) (.tuple right) state =
      if lhs.length + rhs.length ≤ sequenceSizeLimit then allocateTuple (lhs ++ rhs) state
      else .error (.sequenceSizeLimit (lhs.length + rhs.length)) state :=
  Lists.concatenateContainers_of_fields allocateTuple left right state lhs rhs readLeft readRight

theorem tuple_mul (address : Address) (fields : List Lists.Value) (count : Int) (state : State)
    (read : tupleElements address state = .ok fields state) :
    let out := match checkedRepeatCount fields.length count with
      | .ok copies => allocateTuple (repeatFields fields copies) state
      | .error error => .error error state
    applyAugmented .mul (.tuple address) (.scalar (.int count)) state = out ∧
      applyAugmented .mul (.scalar (.int count)) (.tuple address) state = out :=
  ⟨Lists.repeatContainer_of_fields allocateTuple address count state fields read,
    Lists.repeatContainer_of_fields allocateTuple address count state fields read⟩

theorem allocateTuple_fresh (fields : List Lists.Value) (before after : State) (result : Lists.Value)
    (allocated : allocateTuple fields before = .ok result after) :
    result = .tuple before.heap.size ∧
      ∃ cache, after = { before with heap := before.heap.push ⟨.tuple fields cache, false⟩ } ∧
        after.heap[before.heap.size]? = some ⟨.tuple fields cache, false⟩ := by
  unfold allocateTuple at allocated
  cases allocated
  exact ⟨rfl, _, rfl, by simp⟩

private theorem editCell_failure (state failed : State) (address : Address)
    (edit : Contents → Except Lists.Error Contents) (error : Lists.Error)
    (ran : editCell address edit state = .error error failed) : failed = state := by
  simp only [editCell, getCell, bind, EStateM.bind] at ran
  cases live : state.heap[address]? with
  | none => rw [live] at ran; cases ran; rfl
  | some cell =>
    rw [live] at ran
    dsimp only at ran
    split at ran
    · cases ran; rfl
    · split at ran
      · cases ran; rfl
      · split at ran
        · cases ran; rfl
        · split at ran <;> cases ran <;> rfl

private theorem listElements_result (state : State) (address : Address) :
    listElements address state = match state.heap[address]? with
      | none => .error (.danglingAddress address) state
      | some ⟨.list fields, _⟩ => .ok fields state
      | some _ => .error (.wrongCellKind address) state := by
  cases live : state.heap[address]? with
  | none => simp only [listElements, projectCell, getCell, bind, EStateM.bind, live]
  | some cell =>
    rcases cell with ⟨contents, frozen⟩
    cases contents <;>
      simp only [listElements, projectCell, getCell, bind, EStateM.bind, live] <;> rfl

private theorem updateCell_failure (state failed : State) (address : Address)
    (edit : List Lists.Value → Except Lists.Error (List Lists.Value)) (error : Lists.Error)
    (ran : updateCell address edit state = .error error failed) : failed = state := by
  simp only [updateCell, bind, EStateM.bind, listElements_result] at ran
  cases live : state.heap[address]? with
  | none => rw [live] at ran; cases ran; rfl
  | some cell =>
    rw [live] at ran
    rcases cell with ⟨contents, frozen⟩
    cases contents <;> try (cases ran; rfl)
    case list fields =>
      dsimp only at ran
      cases checked : edit fields with
      | error fault =>
        have reached : fromExcept (edit fields) state = (.error fault state : Outcome (List Lists.Value)) := by
          rw [checked]
          rfl
        rw [reached] at ran
        cases ran
        rfl
      | ok replacement =>
        have reached : fromExcept (edit fields) state = .ok replacement state := by rw [checked]; rfl
        rw [reached] at ran
        exact editCell_failure state failed address _ error ran

private theorem writeIndex_failure (target index result : Lists.Value) (state failed : State)
    (error : Lists.Error) (ran : writeIndex target index result state = .error error failed) :
    failed = state := by
  cases target with
  | list address =>
    cases write : writeListIndex address index result state with
    | ok value final => simp [writeIndex, indexedListWriteResult, write] at ran
    | error fault final =>
      have same := updateCell_failure state final address _ fault write
      simp only [writeIndex, indexedListWriteResult, write, EStateM.Result.error.injEq] at ran
      exact ran.2.symm.trans same
  | dict address =>
    simp only [writeIndex, writeDict] at ran
    exact editCell_failure state failed address _ error ran
  | _ => cases ran; rfl

theorem exec_index_writeback
    {op : AugmentedOp} {program : Program} {available : List DeclarationId}
    {receiver subscript rhs : Lowering.Expr} {initial selected indexed loaded evaluated updated : State}
    {target index previous value result : Lists.Value} {out : Outcome Flow}
    (receiverRan : denoteExpr program available receiver initial = .ok target selected)
    (indexRan : denoteExpr program available subscript selected = .ok index indexed)
    (read : readIndex target index indexed = .ok previous loaded)
    (rhsRan : denoteExpr program available rhs loaded = .ok value evaluated)
    (operation : applyIndexedAugment target op previous value evaluated = .ok result updated) :
    Exec program available initial (.augmentIndexExpr op receiver subscript rhs) out ↔
      (Outcome.resume (writeIndex target index result updated) fun _ => pure .next) = out := by
  rw [Lowering.exec_augmentIndexExpr_iff_denoteExpr]
  simp only [receiverRan, indexRan, read, rhsRan, finishIndexAugment, operation, Outcome.resume]

theorem exec_index_failed
    {op : AugmentedOp} {program : Program} {available : List DeclarationId}
    {receiver subscript rhs : Lowering.Expr} {initial selected indexed loaded evaluated updated failed : State}
    {target index previous value result : Lists.Value} {error : Lists.Error}
    (receiverRan : denoteExpr program available receiver initial = .ok target selected)
    (indexRan : denoteExpr program available subscript selected = .ok index indexed)
    (read : readIndex target index indexed = .ok previous loaded)
    (rhsRan : denoteExpr program available rhs loaded = .ok value evaluated)
    (operation : applyIndexedAugment target op previous value evaluated = .ok result updated)
    (write : writeIndex target index result updated = .error error failed) :
    failed = updated ∧ Exec program available initial (.augmentIndexExpr op receiver subscript rhs) (.error error updated) := by
  have same := writeIndex_failure target index result updated failed error write
  subst failed
  exact ⟨rfl, Lowering.exec_augmentIndexExpr_of_write_failure receiverRan indexRan read rhsRan operation write⟩

theorem exec_name_writeback
    {op : AugmentedOp} {program : Program} {available : List DeclarationId}
    {target : Binding} {rhs : Lowering.Expr} {initial loaded evaluated updated : State}
    {previous value result : Lists.Value}
    (read : initial.read (.bound target) = .ok previous loaded)
    (rhsRan : denoteExpr program available rhs loaded = .ok value evaluated)
    (operation : applyAugmented op previous value evaluated = .ok result updated) :
    Exec program available initial (.augmentNameExpr op target rhs) (.ok .next (updated.write target result)) := by
  have unselected : namedSetOperation true op previous value = none := by
    unfold namedSetOperation
    split
    · exact nomatch operation
    · exact nomatch operation
    · exact nomatch operation
    · exact nomatch operation
    · rfl
  have applied : applyNamedAugmented true op previous value evaluated = .ok result updated := by
    cases op <;> try exact operation
    case add =>
      cases previous <;> try exact operation
      case bytes =>
        cases value <;> try exact operation
        exact nomatch operation
  rw [Lowering.exec_augmentNameExpr_iff_denoteExpr]
  simp only [read, rhsRan, finishNameAugment, Outcome.resume, unselected, applied]

end Silmaril.Proofs.Languages.Starlark.Functions.AugmentedSequence

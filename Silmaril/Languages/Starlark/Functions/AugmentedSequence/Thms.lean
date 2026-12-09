module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.AugmentedSequence.Agreement

public section

namespace Silmaril.Languages.Starlark.Functions.AugmentedSequence

open Lists
open Lists.Iteration (Flow)
open Lowering (denoteExpr)

/-- String concatenation keeps the reached state on success and on a byte limit error. -/
theorem string_add (left right : String) (state : State) :
    applyAugmented .add (.string left) (.string right) state =
      match checkSequenceSize (left.utf8ByteSize + right.utf8ByteSize) with
      | .ok () => .ok (.string (left ++ right)) state
      | .error error => .error error state :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.string_add left right state

/-- Both operand orders use the ordinary empty-carrier, count and size checks. -/
theorem string_mul (text : String) (count : Int) (state : State) :
    let out := match checkedRepeatCount text.utf8ByteSize count with
      | .ok copies => EStateM.Result.ok
          (.string (if copies = 0 then "" else String.ofList (repeatFields text.toList copies))) state
      | .error error => EStateM.Result.error error state
    applyAugmented .mul (.string text) (.scalar (.int count)) state = out ∧
      applyAugmented .mul (.scalar (.int count)) (.string text) state = out :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.string_mul text count state

/-- Concatenation passes the original child references in order to the tuple allocator. -/
theorem tuple_add (left right : Address) (lhs rhs : List Lists.Value) (state : State)
    (readLeft : tupleElements left state = .ok lhs state)
    (readRight : tupleElements right state = .ok rhs state) :
    applyAugmented .add (.tuple left) (.tuple right) state =
      if lhs.length + rhs.length ≤ sequenceSizeLimit then allocateTuple (lhs ++ rhs) state
      else .error (.sequenceSizeLimit (lhs.length + rhs.length)) state :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.tuple_add left right lhs rhs state readLeft readRight

/-- Repetition copies fields in order after the same checked count in both operand orders. -/
theorem tuple_mul (address : Address) (fields : List Lists.Value) (count : Int) (state : State)
    (read : tupleElements address state = .ok fields state) :
    let out := match checkedRepeatCount fields.length count with
      | .ok copies => allocateTuple (repeatFields fields copies) state
      | .error error => .error error state
    applyAugmented .mul (.tuple address) (.scalar (.int count)) state = out ∧
      applyAugmented .mul (.scalar (.int count)) (.tuple address) state = out :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.tuple_mul address fields count state read

/-- Allocation appends one fresh tuple with the supplied references and preserves the old heap prefix. -/
theorem allocateTuple_fresh (fields : List Lists.Value) (before after : State) (result : Lists.Value)
    (allocated : allocateTuple fields before = .ok result after) :
    result = .tuple before.heap.size ∧
      ∃ cache, after = { before with heap := before.heap.push ⟨.tuple fields cache, false⟩ } ∧
        after.heap[before.heap.size]? = some ⟨.tuple fields cache, false⟩ :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.allocateTuple_fresh fields before after result allocated

/-- Evaluate the receiver and index once, capture the old value before the RHS,
and attempt the write through the saved receiver and index. -/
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
      (Outcome.resume (writeIndex target index result updated) fun _ => pure .next) = out :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.exec_index_writeback receiverRan indexRan read rhsRan operation

/-- A failed write-back retains the entire post-operation state, including RHS
effects and any fresh result. -/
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
    failed = updated ∧ Exec program available initial (.augmentIndexExpr op receiver subscript rhs) (.error error updated) :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.exec_index_failed receiverRan indexRan read rhsRan operation write

/-- Local augmentation captures the old binding once and writes the result after the RHS. -/
theorem exec_name_writeback
    {op : AugmentedOp} {program : Program} {available : List DeclarationId}
    {target : Binding} {rhs : Lowering.Expr} {initial loaded evaluated updated : State}
    {previous value result : Lists.Value}
    (read : initial.read (.bound target) = .ok previous loaded)
    (rhsRan : denoteExpr program available rhs loaded = .ok value evaluated)
    (operation : applyAugmented op previous value evaluated = .ok result updated) :
    Exec program available initial (.augmentNameExpr op target rhs) (.ok .next (updated.write target result)) :=
  Proofs.Languages.Starlark.Functions.AugmentedSequence.exec_name_writeback read rhsRan operation

end Silmaril.Languages.Starlark.Functions.AugmentedSequence

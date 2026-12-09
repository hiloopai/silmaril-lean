module

public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Source.Defs
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Comprehensions.Expression

public section

namespace Silmaril.Languages.Starlark.Functions.Comprehensions

open Lists (State Outcome denote)
open Lists.Iteration (Flow truth)

/-- The independently defined body rules determine the exact outcome of a
resolved expression assignment. -/
theorem Expression.exec_iff_denote (program : Program) (available : List DeclarationId)
    (expr : Expression) (target : Binding) (state : State) (out : Outcome Flow) :
    Exec program available state (expr.body target) out ↔
      denoteBody program available (expr.body target) state = out :=
  exec_iff_denoteBody _ _ _ _ _

/-- A placed expression statement discards its result and restores the
caller frame, retaining the reached heap and the first error. -/
theorem Expression.exec_eval_iff_denote (program : Program) (available : List DeclarationId)
    (expr : Expression) (state : State) (out : Outcome Flow) :
    Exec program available state (expr.evalCode directStages) out ↔
      completeCall state none (denoteBody program available (expr.body expressionSlot) state) = out := by
  rw [exec_iff_denoteBody, Expression.evalCode, denoteBody] <;> rfl

/-- Scratch staging leaves the denotation exactly unchanged across nested
positions, including any errors, heap mutations and existing iterator guards. -/
theorem Expression.lower_preserves (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (target : Binding) (state : State)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (expr.lower target start) state =
      denoteBody program available (expr.body target) state :=
  ((Proofs.Languages.Starlark.Functions.Comprehensions.expression_exact
    program available expr admitted target start) state free).1.symm

/-- Exact checked-body agreement for assignment after scratch lowering. -/
theorem Expression.exec_iff_lowered (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (target : Binding) (state : State) (out : Outcome Flow)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (expr.body target) out ↔
      denoteBody program available (expr.lower target start) state = out := by
  rw [expr.lower_preserves program available admitted target state free start]
  exact expr.exec_iff_denote program available target state out

/-- The exact denotation of scratch-lowered return code also characterizes
the independent return derivation of the direct code. -/
theorem Expression.exec_return_iff_lowered (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (state : State) (out : Outcome Flow)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (expr.returnCode directStages) out ↔
      denoteBody program available (expr.returnCode (loweredStages start)) state = out := by
  rw [Proofs.Languages.Starlark.Functions.Comprehensions.return_exact program available expr admitted state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- A staged return evaluates its expression once. Only normal completion
enters the final return; failure retains the exact expression outcome. -/
theorem Expression.exec_return_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (expr : Expression) (state : State) (out : Outcome Flow) :
    Exec program available state (expr.returnCode directStages) out ↔
      Outcome.resume (denoteBody program available (expr.body expressionSlot) state)
        (fun flow => match flow with
          | .next => denoteBody program available (returnSaved expressionSlot)
          | signal => pure signal) = out := by
  rw [exec_iff_denoteBody, Expression.returnCode, denoteBody.eq_def] <;> rfl

/-- The binder receives the single RHS result after discarding private
bindings. An RHS error skips binding and retains the residual heap. -/
theorem Expression.denote_assignTarget (program : Program) (available : List DeclarationId)
    (expr : Expression) (target : Lists.Iteration.LoopTarget) (stages : ExpressionStages) (state : State) :
    denoteBody program available (expr.assignTargetCode target stages) state =
      match denoteBody program available (expr.returnCode stages) state with
      | .error error next => .error error (restoreCaller state next)
      | .ok (.returned value) next =>
        Outcome.resume (Lists.Iteration.bindTarget target value (restoreCaller state next)) fun () => pure .next
      | .ok signal next => .ok signal (restoreCaller state next) := by
  rw [Expression.assignTargetCode, denoteBody]
  rfl

/-- Scratch lowering preserves both RHS failure and any partial writes made
by the existing pattern binder. -/
theorem Expression.assignTarget_preserves (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (target : Lists.Iteration.LoopTarget)
    (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (expr.assignTargetCode target (loweredStages start)) state =
      denoteBody program available (expr.assignTargetCode target directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.assign_target_exact
    program available expr admitted target state free start

/-- Independent checked-body derivations determine the exact scratch-lowered
outcome, including the frame, heap and iterator guards. -/
theorem Expression.exec_assignTarget_iff_lowered (program : Program) (available : List DeclarationId)
    (expr : Expression) (admitted : expr.Admitted) (target : Lists.Iteration.LoopTarget)
    (state : State) (out : Outcome Flow) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (expr.assignTargetCode target directStages) out ↔
      denoteBody program available (expr.assignTargetCode target (loweredStages start)) state = out := by
  rw [expr.assignTarget_preserves program available admitted target state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- Lower the RHS and each reached store operand with the same exact outcome.
The residual state includes writes before any later unpack or store failure. -/
theorem assignPattern_preserves (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (targetAdmitted : pattern.Admitted)
    (rhsAdmitted : rhs.Admitted) (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (assignPatternCode pattern rhs (loweredStages start)) state =
      denoteBody program available (assignPatternCode pattern rhs directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.assign_pattern_exact
    program available pattern rhs targetAdmitted rhsAdmitted state free start

theorem exec_assignPattern_iff_lowered (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (targetAdmitted : pattern.Admitted)
    (rhsAdmitted : rhs.Admitted) (state : State) (out : Outcome Flow)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (assignPatternCode pattern rhs directStages) out ↔
      denoteBody program available (assignPatternCode pattern rhs (loweredStages start)) state = out := by
  rw [assignPattern_preserves program available pattern rhs targetAdmitted rhsAdmitted state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- The assignment evaluates its RHS once and uses the saved value for
the whole pattern. The continuation runs only after RHS success. -/
theorem assignPattern_phases (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (stages : ExpressionStages) (state : State) :
    denoteBody program available (assignPatternCode pattern rhs stages) state =
      restoreTemporaryBindings [patternSlot 0 0] state
        (Outcome.resume (denoteBody program available (rhs.compile stages (patternSlot 0 0))
          (enterTemporaryBindings [patternSlot 0 0] state)) fun
          | .next => denoteBody program available (pattern.code stages.plain (patternSlot 0 0) 1)
          | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.assign_pattern_phases program available pattern rhs stages state

/-- The operational rules run the single RHS stage before the whole pattern
and retain the reached outcome while restoring the private RHS binding. -/
theorem exec_assignPattern_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (stages : ExpressionStages)
    (state : State) (out : Outcome Flow) :
    Exec program available state (assignPatternCode pattern rhs stages) out ↔
      restoreTemporaryBindings [patternSlot 0 0] state
        (Outcome.resume (denoteBody program available (rhs.compile stages (patternSlot 0 0))
          (enterTemporaryBindings [patternSlot 0 0] state)) fun
          | .next => denoteBody program available (pattern.code stages.plain (patternSlot 0 0) 1)
          | signal => pure signal) = out := by
  rw [exec_iff_denoteBody, assignPattern_phases]

/-- Each visited node snapshots its immediate values before any child runs.
A local arity failure skips its children and leaves earlier writes intact. -/
theorem AssignmentPattern.sequence_denote (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (saved : Binding) (depth : Nat)
    (children : List AssignmentPattern) (state : State) :
    let slots := (List.range children.length).map (patternSlot depth)
    let unpack := Body.assignTargetExpr (.unpack slots) (.atom (readSaved saved))
    let visit := AssignmentPattern.childCode stages.plain depth 0 children
    denoteBody program available ((.sequence children : AssignmentPattern).code stages.plain saved depth) state =
      restoreTemporaryBindings slots state
        (Outcome.resume (denoteBody program available unpack (enterTemporaryBindings slots state)) fun
          | .next => denoteBody program available visit
          | signal => pure signal) := by
  dsimp only
  rw [AssignmentPattern.code, denoteBody.eq_def program available (.withTemporaryBindings _ _)]
  change restoreTemporaryBindings _ _ (denoteBody program available (.seq _ _) _) = _
  rw [denoteBody.eq_def program available (.seq _ _)] <;> rfl

/-- The next sibling sees the exact state from the previous child. A reached
error keeps that state and skips the remaining siblings. -/
theorem AssignmentPattern.children_denote (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (depth index : Nat) (first : AssignmentPattern)
    (rest : List AssignmentPattern) (state : State) :
    denoteBody program available (AssignmentPattern.childCode stages.plain depth index (first :: rest)) state =
      Outcome.resume
        (denoteBody program available (first.code stages.plain (patternSlot depth index) (depth + 1)) state) fun
        | .next => denoteBody program available (AssignmentPattern.childCode stages.plain depth (index + 1) rest)
        | signal => pure signal := by
  rw [AssignmentPattern.childCode, denoteBody.eq_def program available (.seq _ _)] <;> rfl

/-- A failed RHS never reaches unpacking or a target leaf. -/
theorem assignPattern_rhs_failure (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (rhs : Expression) (stages : ExpressionStages)
    (state failed : State) (error : Lists.Error)
    (ran : denoteBody program available (rhs.compile stages (patternSlot 0 0))
      (enterTemporaryBindings [patternSlot 0 0] state) = .error error failed) :
    denoteBody program available (assignPatternCode pattern rhs stages) state =
      restoreTemporaryBindings [patternSlot 0 0] state (.error error failed) := by
  rw [assignPattern_phases, ran] <;> rfl

/-- Scratch lowering of each staged operand leaves the exact assignment
outcome unchanged, including the heap, frame and iterator stack. -/
theorem setIndex_preserves (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (setIndexCode receiver subscript rhs (loweredStages start)) state =
      denoteBody program available (setIndexCode receiver subscript rhs directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.set_index_exact
    program available receiver subscript rhs receiverAdmitted subscriptAdmitted rhsAdmitted state free start

/-- The checked-body derivation determines the exact scratch-lowered store outcome. -/
theorem exec_setIndex_iff_lowered (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (out : Outcome Flow) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (setIndexCode receiver subscript rhs directStages) out ↔
      denoteBody program available (setIndexCode receiver subscript rhs (loweredStages start)) state = out := by
  rw [setIndex_preserves program available receiver subscript rhs receiverAdmitted subscriptAdmitted rhsAdmitted
    state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- The independent store rules run the RHS, receiver and subscript once in
that order. The final store uses the saved values and retains every reached
effect, including when validation or write-back fails. -/
theorem exec_setIndex_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let saved := fun index => Lowering.Expr.atom (readSaved (argumentSlot index))
    let stages := directStages
    Exec program available state (setIndexCode receiver subscript rhs stages) out ↔
      completeCall state none (Outcome.resume (eval (rhs.compile stages (argumentSlot 0)) state) fun
        | .next => fun afterRhs => Outcome.resume (eval (receiver.compile stages (argumentSlot 1)) afterRhs) fun
          | .next => fun afterReceiver =>
            Outcome.resume (eval (subscript.compile stages (argumentSlot 2)) afterReceiver) fun
              | .next => eval (.setIndexExpr (saved 1) (saved 2) (saved 0))
              | signal => pure signal
          | signal => pure signal
        | signal => pure signal) = out := by
  dsimp only
  rw [exec_iff_denoteBody, Proofs.Languages.Starlark.Functions.Comprehensions.set_index_order] <;> rfl

/-- RHS failure skips the receiver, index and store and retains its effects. -/
theorem setIndex_rhs_failure (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (stages : ExpressionStages) (state failed : State) (error : Lists.Error)
    (ran : denoteBody program available (rhs.compile stages (argumentSlot 0)) state = .error error failed) :
    denoteBody program available (setIndexCode receiver subscript rhs stages) state =
      .error error (restoreCaller state failed) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.set_index_rhs_failure
    program available receiver subscript rhs stages state failed error ran

/-- The independent rules evaluate the receiver and raw index once, then read the
old value before the RHS. The ordinary operator runs on the saved pair and
write-back uses the saved receiver and index in the reached heap. Frame
restoration retains the reached heap on success and on every failure. -/
theorem exec_augmentIndex_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (receiver subscript rhs : Expression) (stages : ExpressionStages) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let next := fun stage rest input => Outcome.resume (eval stage input) fun
      | .next => rest
      | signal => pure signal
    Exec program available state (augmentIndexCode op receiver subscript rhs stages) out ↔
      completeCall state none
        (next (receiver.compile stages (argumentSlot 0))
          (next (subscript.compile stages (argumentSlot 1))
            (next readIndexForAugment
              (next (rhs.compile stages (argumentSlot 3)) (eval (finishStagedIndex op))))) state) = out := by
  dsimp only
  rw [exec_iff_denoteBody,
    Proofs.Languages.Starlark.Functions.Comprehensions.augment_index_order] <;> rfl

/-- A completed staged RHS call (such as `set([...])`) restores the caller's
slot map and does not overwrite a distinct saved direct binding. -/
theorem compileCall_keeps_saved (program : Program) (available : List DeclarationId)
    (dest saved : Binding) (callee : Body) (shape : ArgumentShape) (operands : List (Binding → Body))
    (state reached : State) (signal : Flow) (other : saved ≠ dest) (unowned : state.slots dest = none)
    (done : denoteBody program available (compileCall dest callee shape operands) state = .ok signal reached) :
    reached.slots = state.slots ∧ reached.bindings saved = state.bindings saved :=
  Proofs.Languages.Starlark.Functions.Comprehensions.compileCall_keeps_saved
    program available dest saved callee shape operands state reached signal other unowned done

/-- After the once-only target stages and old-value read, an unfinished RHS
short-circuits the whole continuation. Completion always restores the caller
bindings and slots, retaining the reached heap and iterator stack. -/
theorem augmentIndex_rhs_handoff (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (receiver subscript rhs : Expression) (stages : ExpressionStages)
    (state selected indexed loaded : State)
    (recv : denoteBody program available (receiver.compile stages (argumentSlot 0)) state = .ok .next selected)
    (key : denoteBody program available (subscript.compile stages (argumentSlot 1)) selected = .ok .next indexed)
    (old : denoteBody program available readIndexForAugment indexed = .ok .next loaded) :
    denoteBody program available (augmentIndexCode op receiver subscript rhs stages) state =
      completeCall state none (Outcome.resume (denoteBody program available (rhs.compile stages (argumentSlot 3)) loaded) fun
        | .next => finishSavedIndexAugment op (argumentSlot 0) (argumentSlot 1) (argumentSlot 2) (argumentSlot 3)
        | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.augment_index_rhs_handoff
    program available op receiver subscript rhs stages state selected indexed loaded recv key old

/-- RHS refusal, including a work limit, restores the caller frame and
returns the exact RHS heap without attempting the operation or store. -/
theorem augmentIndex_rhs_refuses (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (receiver subscript rhs : Expression) (stages : ExpressionStages)
    (state selected indexed loaded failed : State) (error : Lists.Error)
    (recv : denoteBody program available (receiver.compile stages (argumentSlot 0)) state = .ok .next selected)
    (key : denoteBody program available (subscript.compile stages (argumentSlot 1)) selected = .ok .next indexed)
    (old : denoteBody program available readIndexForAugment indexed = .ok .next loaded)
    (ran : denoteBody program available (rhs.compile stages (argumentSlot 3)) loaded = .error error failed) :
    denoteBody program available (augmentIndexCode op receiver subscript rhs stages) state =
      .error error (restoreCaller state failed) := by
  rw [augmentIndex_rhs_handoff program available op receiver subscript rhs stages state selected indexed loaded recv key old, ran]
  rfl

/-- Changing the existing operand stages to scratch-lowered code preserves
both exits, including the exact heap and restored frame. -/
theorem augmentIndex_preserves (program : Program) (available : List DeclarationId) (op : AugmentedOp)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (augmentIndexCode op receiver subscript rhs (loweredStages start)) state =
      denoteBody program available (augmentIndexCode op receiver subscript rhs directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.stage_index_augment_exact
    program available receiver subscript rhs receiverAdmitted subscriptAdmitted rhsAdmitted state free start _

/-- The independent rules capture the local value before the RHS. The ordinary
operator runs on the saved pair and only a successful result is committed
to the language binding. On failure the reached heap survives frame restoration. -/
theorem exec_augmentName_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (target : Binding) (rhs : Expression) (stages : ExpressionStages) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let next := fun stage rest input => Outcome.resume (eval stage input) fun
      | .next => rest
      | signal => pure signal
    Exec program available state (augmentNameCode op target rhs stages) out ↔
      completeCall state (some target)
        (next (.assignExpr (argumentSlot 0) (.atom (readSaved target)))
          (next (rhs.compile stages (argumentSlot 1))
            (next (augmentSaved op (argumentSlot 0) (argumentSlot 1)) (eval (returnSaved (argumentSlot 0))))) state) = out := by
  dsimp only
  rw [exec_iff_denoteBody,
    Proofs.Languages.Starlark.Functions.Comprehensions.augment_name_order] <;> rfl

/-- Lowering the RHS of lexical augmentation preserves the entire outcome,
including the reached heap and restored frame on a join or RHS fault. -/
theorem augmentName_preserves (program : Program) (available : List DeclarationId) (op : AugmentedOp)
    (target : Binding) (rhs : Expression) (admitted : rhs.Admitted)
    (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (augmentNameCode op target rhs (loweredStages start)) state =
      denoteBody program available (augmentNameCode op target rhs directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.stage_name_augment_exact
    program available target rhs admitted state free start _

theorem exec_augmentName_iff_lowered (program : Program) (available : List DeclarationId) (op : AugmentedOp)
    (target : Binding) (rhs : Expression) (admitted : rhs.Admitted)
    (state : State) (out : Outcome Flow) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (augmentNameCode op target rhs directStages) out ↔
      denoteBody program available (augmentNameCode op target rhs (loweredStages start)) state = out :=
  (exec_iff_denoteBody _ _ _ _ _).trans (by rw [augmentName_preserves _ _ _ _ _ admitted _ free start])

/-- Once the target operands succeed, read the old value before the RHS.
The remaining code uses the saved target values. A read error skips the RHS. -/
theorem addIndex_after_target (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (stages : ExpressionStages) (state afterReceiver afterIndex : State)
    (recv : denoteBody program available (receiver.compile stages (argumentSlot 0)) state =
      .ok .next afterReceiver)
    (index : denoteBody program available (subscript.compile stages (argumentSlot 1)) afterReceiver =
      .ok .next afterIndex) :
    denoteBody program available (addIndexCode receiver subscript rhs stages) state =
      completeCall state none (Outcome.resume (denoteBody program available readIndexForAdd afterIndex) fun
        | .next => denoteBody program available (.seq (rhs.compile stages (argumentSlot 3)) writeIndexSum)
        | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.add_index_after_target
    program available receiver subscript rhs stages state afterReceiver afterIndex recv index

/-- Scratch lowering preserves all operand, read, arithmetic and write
outcomes of the checked integer subscript addition. -/
theorem addIndex_preserves (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (addIndexCode receiver subscript rhs (loweredStages start)) state =
      denoteBody program available (addIndexCode receiver subscript rhs directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.stage_index_augment_exact
    program available receiver subscript rhs receiverAdmitted subscriptAdmitted rhsAdmitted state free start _

theorem exec_addIndex_iff_lowered (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expression) (receiverAdmitted : receiver.Admitted)
    (subscriptAdmitted : subscript.Admitted) (rhsAdmitted : rhs.Admitted)
    (state : State) (out : Outcome Flow) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (addIndexCode receiver subscript rhs directStages) out ↔
      denoteBody program available (addIndexCode receiver subscript rhs (loweredStages start)) state = out := by
  rw [addIndex_preserves program available receiver subscript rhs receiverAdmitted subscriptAdmitted rhsAdmitted
    state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- The same preservation applies to lexical name addition. -/
theorem addName_preserves (program : Program) (available : List DeclarationId)
    (target : Binding) (rhs : Expression) (admitted : rhs.Admitted)
    (state : State) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (addNameCode target rhs (loweredStages start)) state =
      denoteBody program available (addNameCode target rhs directStages) state :=
  Proofs.Languages.Starlark.Functions.Comprehensions.stage_name_augment_exact
    program available target rhs admitted state free start _

theorem exec_addName_iff_lowered (program : Program) (available : List DeclarationId)
    (target : Binding) (rhs : Expression) (admitted : rhs.Admitted)
    (state : State) (out : Outcome Flow) (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (addNameCode target rhs directStages) out ↔
      denoteBody program available (addNameCode target rhs (loweredStages start)) state = out := by
  rw [addName_preserves program available target rhs admitted state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- Independent execution follows the declaration-order default stages in the
defining frame. Errors stop the fold and skip installation. The completion
uses the exact reached state and restores the caller's bindings. -/
theorem definition_exec_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (stages : ExpressionStages) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let install := eval (.seq (.define expressionSlot id) (returnSaved expressionSlot))
    let step := fun (item : Binding × Expression) (rest : Lists.Meaning Flow) input =>
      Outcome.resume (eval (item.2.compile stages (defaultSlot item.1)) input) fun
      | .next => rest
      | signal => pure signal
    Exec program available state (definitionWithDefaults stages target id defaults) out ↔
      completeCall state (some target) ((defaults.foldr step install) state) = out := by
  dsimp only
  rw [exec_iff_denoteBody, Proofs.Languages.Starlark.Functions.Comprehensions.definition_defaults_order] <;> rfl

/-- A reached staged lambda uses exactly the named-definition default code,
including the same slot reads at closure installation. -/
theorem closureWithDefaults_compile (stages : ExpressionStages) (target : Binding)
    (id : DeclarationId) (defaults : List (Binding × Expression)) :
    (Expression.closureWithDefaults id defaults).compile stages target =
      definitionWithDefaults stages target id defaults :=
  Proofs.Languages.Starlark.Functions.Comprehensions.closureWithDefaults_compile stages target id defaults

/-- The independent execution judgment follows the exact staged-default
order in the enclosing frame, then installs the closure with the saved values. -/
theorem stagedLambda_exec_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let install := eval (.seq (.define expressionSlot id) (returnSaved expressionSlot))
    let step := fun (item : Binding × Expression) (rest : Lists.Meaning Flow) input =>
      Outcome.resume (eval (item.2.body (defaultSlot item.1)) input) fun
      | .next => rest
      | signal => pure signal
    Exec program available state ((Expression.closureWithDefaults id defaults).body target) out ↔
      completeCall state (some target) ((defaults.foldr step install) state) = out := by
  rw [Expression.body, closureWithDefaults_compile]
  exact definition_exec_iff_denoteOrder program available target id defaults directStages state out

/-- After any successful prefix of defaults, a reached fault or call cutoff
skips the later defaults and installation. Only the caller frame is restored;
the failing stage decides the exact retained heap and iterator context. -/
theorem stagedLambda_default_failure_after (program : Program) (available : List DeclarationId)
    (target parameter : Binding) (id : DeclarationId) (expr : Expression)
    (earlier remaining : List (Binding × Expression)) (state ready failed : State) (error : Lists.Error)
    (reached : Exec program available state (earlier.foldr
      (fun (param, value) rest => .seq (value.body (defaultSlot param)) rest)
      (.total (.atomic .pass))) (.ok .next ready))
    (fault : Exec program available ready (expr.body (defaultSlot parameter)) (.error error failed)) :
    Exec program available state ((Expression.closureWithDefaults id (earlier ++ (parameter, expr) :: remaining)).body target)
      (.error error (restoreCaller state failed)) := by
  rw [Expression.body, closureWithDefaults_compile, exec_iff_denoteBody]
  exact Proofs.Languages.Starlark.Functions.Comprehensions.definition_default_failure_after
    program available directStages target parameter id expr earlier remaining state ready failed error
    ((exec_iff_denoteBody _ _ _ _ _).mp reached) ((exec_iff_denoteBody _ _ _ _ _).mp fault)

/-- A failed staged definition leaves the prior binding layout and direct
values intact, even after successful earlier defaults changed the heap. -/
theorem failedDefinition_keeps_bindings (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (stages : ExpressionStages) (state reached : State) (error : Lists.Error)
    (failed : denoteBody program available (definitionWithDefaults stages target id defaults) state =
      .error error reached) :
    reached.slots = state.slots ∧ reached.bindings = state.bindings :=
  Proofs.Languages.Starlark.Functions.Comprehensions.failed_definition_keeps_bindings
    program available target id defaults stages state reached error failed

/-- Replacing each admitted definition-time operand by scratch-lowered code
preserves the exact outcome and state of the complete definition. -/
theorem definition_defaults_preserved (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (admitted : ∀ item ∈ defaults, item.2.Admitted) (state : State)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    denoteBody program available (definitionWithDefaults (loweredStages start) target id defaults) state =
      denoteBody program available (definitionWithDefaults directStages target id defaults) state :=
  ((Proofs.Languages.Starlark.Functions.Comprehensions.definition_defaults_exact
    program available target id defaults admitted start) state free).1.symm

/-- The independent checked-body rules for a staged definition characterize
scratch-lowered execution, including errors, the heap and iterator guards. -/
theorem definition_exec_iff_lowered (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (defaults : List (Binding × Expression))
    (admitted : ∀ item ∈ defaults, item.2.Admitted) (state : State) (out : Outcome Flow)
    (free : Lowering.ScratchFree state) (start : Nat := 0) :
    Exec program available state (definitionWithDefaults directStages target id defaults) out ↔
      denoteBody program available (definitionWithDefaults (loweredStages start) target id defaults) state = out := by
  rw [definition_defaults_preserved program available target id defaults admitted state free start]
  exact exec_iff_denoteBody _ _ _ _ _

/-- A failed first default skips the remaining defaults and closure
installation. Its residual heap and iterator context survive frame restoration. -/
theorem definition_default_failure (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (target parameter : Binding) (id : DeclarationId) (expr : Expression)
    (rest : List (Binding × Expression)) (state failed : State) (error : Lists.Error)
    (ran : denoteBody program available (expr.compile stages (defaultSlot parameter)) state =
      .error error failed) :
    denoteBody program available (definitionWithDefaults stages target id ((parameter, expr) :: rest)) state =
      .error error (restoreCaller state failed) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.definition_default_failure
    program available stages target parameter id expr rest state failed error ran

/-- After the test has evaluated and been classified, only the selected
branch contributes to the final outcome or heap. -/
theorem conditional_selects (program : Program) (available : List DeclarationId)
    (stages : ExpressionStages) (test yes no : Expression) (target : Binding) (state next : State)
    (value : Lists.Value) (flag : Bool)
    (ran : denoteBody program available (test.compile stages expressionSlot) state = .ok .next next)
    (saved : denote (readSaved expressionSlot) next = .ok value next)
    (tested : truth value next = .ok flag next) :
    denoteBody program available ((Expression.branch test yes no).compile stages target) state =
      completeCall state (some target)
        (denoteBody program available
          (.seq ((if flag then yes else no).compile stages expressionSlot) (returnSaved expressionSlot)) next) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.conditional_selects
    program available stages test yes no target state next value flag ran saved tested

/-- A short circuit returns the original left value and keeps its effects.
The right-hand expression contributes no allocations or errors. -/
theorem logical_skips (program : Program) (available : List DeclarationId) (stages : ExpressionStages)
    (op : LogicalOp) (left right : Expression) (target : Binding) (state next : State)
    (value : Lists.Value) (flag : Bool)
    (ran : denoteBody program available (left.compile stages expressionSlot) state = .ok .next next)
    (saved : denote (readSaved expressionSlot) next = .ok value next)
    (tested : truth value next = .ok flag next)
    (skip : (if op = .and then flag else !flag) = false) :
    denoteBody program available ((Expression.logical op left right).compile stages target) state =
      .ok .next ((restoreCaller state next).write target value) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.logical_skips
    program available stages op left right target state next value flag ran saved tested skip

/-- A failing callee expression skips all argument stages. -/
theorem callee_failure (program : Program) (available : List DeclarationId) (stages : ExpressionStages)
    (callee : Lowering.Expr) (arguments : List Expression) (target : Binding)
    (state stopped : State) (error : Lists.Error)
    (failed : denoteBody program available (stages.plain (argumentSlot 0) callee) state = .error error stopped) :
    denoteBody program available ((Expression.callPos callee arguments).compile stages target) state =
      .error error (restoreCaller state stopped) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.callee_failure
    program available stages callee arguments target state stopped error failed

/-- The callee runs before the operand stages. The terminal call reads
the saved operands and uses the existing expansion and invocation rules. -/
theorem call_order (program : Program) (available : List DeclarationId) (target : Binding)
    (callee : Body) (shape : ArgumentShape) (operands : List (Binding → Body)) (state : State) :
    denoteBody program available (compileCall target callee shape operands) state =
      completeCall state (some target)
        (Outcome.resume (denoteBody program available callee state) fun
          | .next => denoteBody program available
              (stageArguments 1 operands fun saved =>
                .seq (.call (some expressionSlot) (readSaved (argumentSlot 0)) (Lowering.fillArguments shape saved))
                  (returnSaved expressionSlot))
          | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.call_order program available target callee shape operands state

/-- A failing comprehension-containing callee skips every argument group. -/
theorem call_callee_failure (program : Program) (available : List DeclarationId) (stages : ExpressionStages)
    (callee : Expression) (positional : List Expression) (keywords : List (String × Expression))
    (star starStar : Option Expression) (target : Binding) (state stopped : State) (error : Lists.Error)
    (failed : denoteBody program available (callee.compile stages (argumentSlot 0)) state = .error error stopped) :
    denoteBody program available ((Expression.call callee positional keywords star starStar).compile stages target) state =
      .error error (restoreCaller state stopped) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.call_callee_failure
    program available stages callee positional keywords star starStar target state stopped error failed

/-- Each argument stage runs once, and a failed stage contributes its
exact error and state without entering any later stage or dispatch. -/
theorem argument_order (program : Program) (available : List DeclarationId) (index : Nat)
    (first : Binding → Body) (rest : List (Binding → Body))
    (dispatch : List Lists.Expr → Body) (state : State) :
    denoteBody program available (stageArguments index (first :: rest) dispatch) state =
      Outcome.resume (denoteBody program available (first (argumentSlot index)) state) fun
      | .next => denoteBody program available
          (stageArguments (index + 1) rest fun saved => dispatch (readSaved (argumentSlot index) :: saved))
      | signal => pure signal :=
  Proofs.Languages.Starlark.Functions.Comprehensions.argument_order program available index first rest dispatch state

/-- A dictionary display runs the key, value and insertion in order.
A failure skips the rest of the entry and every later pair. -/
theorem display_entry_order (program : Program) (available : List DeclarationId)
    (key value : Binding → Body) (rest : Body) (state : State) :
    denoteBody program available (stageDisplayEntry key value rest) state =
      Outcome.resume (denoteBody program available (key (argumentSlot 0)) state) fun
        | .next => fun next =>
          Outcome.resume (denoteBody program available (value (argumentSlot 1)) next) fun
            | .next => fun next =>
              Outcome.resume (denoteBody program available
                (.insertDictEntry expressionSlot (argumentSlot 0) (argumentSlot 1)) next) fun
                | .next => denoteBody program available rest
                | signal => pure signal
            | signal => pure signal
        | signal => pure signal :=
  Proofs.Languages.Starlark.Functions.Comprehensions.display_entry_order program available key value rest state

/-- Subscript validation follows both successful operand evaluations.
Either operand can fail before indexing is attempted. -/
theorem index_order (program : Program) (available : List DeclarationId)
    (target : Binding) (receiver subscript : Binding → Body) (state : State) :
    denoteBody program available (compileIndex target receiver subscript) state =
      completeCall state (some target)
        (Outcome.resume (denoteBody program available (receiver (argumentSlot 0)) state) fun
          | .next => fun next =>
            Outcome.resume (denoteBody program available (subscript (argumentSlot 1)) next) fun
              | .next => denoteBody program available (.returnExpr
                  (.atom (.index (readSaved (argumentSlot 0)) (readSaved (argumentSlot 1)))))
              | signal => pure signal
          | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.pair_order program available target .index receiver subscript state

/-- Evaluate all scalar operands in order before applying the ordinary primitive.
The argument-step theorem gives the exact first failed stage and reached state. -/
theorem scalarOp_order (program : Program) (available : List DeclarationId)
    (target : Binding) (op : Lists.ScalarOp) (operands : List (Binding → Body)) (state : State) :
    denoteBody program available (compileSequence target (.scalarOp op ∘ operandList) operands) state =
      completeCall state (some target) (denoteBody program available
        (stageArguments 0 operands fun saved => .returnExpr (.atom (.scalarOp op (operandList saved)))) state) := by
  rw [compileSequence, denoteBody] <;> rfl

/-- Comparison reads both saved values from the state reached after the right
operand. A failed operand skips the comparison and subsequent stages. -/
theorem compare_order (program : Program) (available : List DeclarationId)
    (target : Binding) (op : Lists.ComparisonOp) (left right : Binding → Body) (state : State) :
    denoteBody program available (compilePair target (.compare op) left right) state =
      completeCall state (some target)
        (Outcome.resume (denoteBody program available (left (argumentSlot 0)) state) fun
          | .next => fun next =>
            Outcome.resume (denoteBody program available (right (argumentSlot 1)) next) fun
              | .next => denoteBody program available (.returnExpr
                  (.atom (.compare op (readSaved (argumentSlot 0)) (readSaved (argumentSlot 1)))))
              | signal => pure signal
          | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.pair_order program available target (.compare op) left right state

/-- Negation applies truth to the reached operand and returns an intrinsic Boolean. -/
theorem negate_order (program : Program) (available : List DeclarationId)
    (target : Binding) (operand : Binding → Body) (state : State) :
    let eval := denoteBody program available
    eval (compileNegate target operand) state =
      completeCall state (some target)
        (Outcome.resume (eval (operand expressionSlot) state) fun
          | .next => eval (.branch (readSaved expressionSlot)
              (.returnExpr (.atom (.scalar (.bool false)))) (.returnExpr (.atom (.scalar (.bool true)))))
          | signal => pure signal) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.negate_order program available target operand state

/-- A control operand stages once. Failure keeps its reached state, and the
continuation's flow and language bindings survive private-binder restoration. -/
theorem execControl_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (operand : Binding → Body) (consume : Lists.Expr → Body) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let saved := [expressionSlot]
    Exec program available state (compileControl operand consume) out ↔
      restoreTemporaryBindings saved state
        (Outcome.resume (eval (operand expressionSlot) (enterTemporaryBindings saved state)) fun
          | .next => eval (consume (readSaved expressionSlot))
          | signal => pure signal) = out := by
  rw [exec_iff_denoteBody, Proofs.Languages.Starlark.Functions.Comprehensions.control_order] <;> rfl

/-- Evaluate the receiver, start, stop and stride before reading a slice.
The first failed stage keeps its effects and skips every later stage. -/
theorem slice_order (program : Program) (available : List DeclarationId)
    (target : Binding) (receiver start stop stride : Binding → Body) (state : State) :
    let saved := [0, 1, 2, 3].map fun index => readSaved (argumentSlot index)
    let readback := denoteBody program available (.returnExpr (.atom (.slice (operandList saved))))
    let stages := [receiver (argumentSlot 0), start (argumentSlot 1),
      stop (argumentSlot 2), stride (argumentSlot 3)].map (denoteBody program available)
    let execute := stages.foldr (fun operand rest next => Outcome.resume (operand next) fun
      | .next => rest
      | signal => pure signal) readback
    denoteBody program available (compileSequence target (.slice ∘ operandList) [receiver, start, stop, stride]) state =
      completeCall state (some target) (execute state) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.slice_order program available target receiver start stop stride state

/-- A reached cursor item executes the mixed target before any later
clause. The ordinary loop rules keep the guard active during this bind. -/
theorem execGenerator_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Lists.Expr) (rest : Body)
    (state : State) (out : Outcome Flow) :
    let bind := pattern.code Body.assignExpr generatorItem 1
    let afterBind := fun next => Outcome.resume (denoteBody program available bind next) fun
      | .next => denoteBody program available rest
      | signal => pure signal
    Exec program available state (.forIn (.name generatorItem) iterable (.seq bind rest)) out ↔
      Lists.Iteration.denoteForIn (.name generatorItem) afterBind (denote iterable state) = out := by
  dsimp only
  rw [exec_iff_denoteBody, Proofs.Languages.Starlark.Functions.Comprehensions.generator_order] <;> rfl

/-- A reached bind error keeps the partial writes and stops the cursor.
Only the iterator stack is restored at this boundary. -/
theorem generatorBind_failure (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Lists.Expr) (rest : Body)
    (state ready entered stopped : State) (value item : Lists.Value) (guard : Option Lists.Address)
    (cursor tail : Lists.Iteration.SequentialCursor) (error : Lists.Error)
    (evaluated : denote iterable state = .ok value ready)
    (acquired : Lists.Iteration.acquireForIn value ready = .ok (guard, cursor) entered)
    (advanced : cursor.advance = some (item, tail))
    (failed : denoteBody program available (pattern.code Body.assignExpr generatorItem 1)
      ((Lists.Iteration.enterIterator entered guard).write generatorItem item) = .error error stopped) :
    denoteBody program available
        (.forIn (.name generatorItem) iterable (.seq (pattern.code Body.assignExpr generatorItem 1) rest)) state =
      .error error { stopped with iterators := entered.iterators } :=
  Proofs.Languages.Starlark.Functions.Comprehensions.generator_bind_failure
    program available pattern iterable rest state ready entered stopped value item guard cursor tail error
    evaluated acquired advanced failed

/-- Evaluate the iterable once, then run each mixed bind before the body.
Both temporary bindings are restored without reverting the reached heap. -/
theorem execForInPattern_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Expression) (body : Body) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let saved := [expressionSlot]
    let item := [generatorItem]
    let step := eval (bindGeneratorItem pattern body)
    Exec program available state (forInPatternCode pattern iterable body) out ↔
      restoreTemporaryBindings saved state
        (Outcome.resume (eval (iterable.body expressionSlot) (enterTemporaryBindings saved state)) fun
          | .next => fun next => restoreTemporaryBindings item next
            (Lists.Iteration.denoteForIn (.name generatorItem) step
              (denote (readSaved expressionSlot) (enterTemporaryBindings item next)))
          | signal => pure signal) = out := by
  dsimp only
  rw [exec_iff_denoteBody, Proofs.Languages.Starlark.Functions.Comprehensions.mixed_for_order] <;> rfl

/-- Binding failure propagates unchanged and leaves the body unreached. -/
theorem bindGeneratorItem_failure (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (body : Body) (state reached : State) (error : Lists.Error)
    (failed : denoteBody program available (pattern.code Body.assignExpr generatorItem 1) state =
      .error error reached) :
    denoteBody program available (bindGeneratorItem pattern body) state = .error error reached := by
  rw [bindGeneratorItem, denoteBody.eq_def program available (.seq _ _)]
  change Outcome.resume (denoteBody program available (pattern.code Body.assignExpr generatorItem 1) state)
    (fun | .next => denoteBody program available body | signal => pure signal) = _
  rw [failed]
  rfl

/-- A mixed loop leaves the iterator stack from iterable evaluation on
normal exhaustion, break, return or error. -/
theorem forInPattern_iterators (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (iterable : Expression) (body : Body) (state : State) :
    (Lists.Iteration.finishState (denoteBody program available (forInPatternCode pattern iterable body) state)).iterators =
      (Lists.Iteration.finishState (denoteBody program available (iterable.body expressionSlot)
        (enterTemporaryBindings [expressionSlot] state))).iterators :=
  Proofs.Languages.Starlark.Functions.Comprehensions.mixed_for_iterators program available pattern iterable body state

/-- A continuing body advances the cursor. Break ends the loop, and return
and error propagate with the reached state. -/
theorem forInPattern_cursor_step (program : Program) (available : List DeclarationId)
    (pattern : AssignmentPattern) (body : Body) (cursor tail : Lists.Iteration.SequentialCursor) (state : State) (item : Lists.Value)
    (advanced : cursor.advance = some (item, tail)) :
    let step := denoteBody program available (bindGeneratorItem pattern body)
    Lists.Iteration.denoteCursor (.name generatorItem) step cursor state =
      match step (state.write generatorItem item) with
      | .ok .next next | .ok .continueLoop next => Lists.Iteration.denoteCursor (.name generatorItem) step tail next
      | .ok .breakLoop next => .ok .next next
      | .ok (.returned value) next => .ok (.returned value) next
      | .error error next => .error error next :=
  Proofs.Languages.Starlark.Functions.Comprehensions.mixed_for_cursor_step program available pattern body cursor tail state item advanced

/-- At every comprehension depth, initialization and the first iterable run
before installing the generator's lexical slots. Both exits restore the
surrounding bindings and retain the heap of the reached computation. -/
theorem execScoped_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (target : Binding) (privateSlots locals : List Binding) (first : Lists.Iteration.LoopTarget)
    (initial iterable rest : Body) (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let entered := (resultSlot :: operandSlot :: privateSlots).foldl Lists.State.allocateSlot state
    let loop := Body.seq (.forIn first (.read (.bound operandSlot)) rest) returnResult
    Exec program available state (compileScopedWith target privateSlots locals first initial iterable rest) out ↔
      completeCall state (some target) (Outcome.resume (eval initial entered) fun
        | .next => fun ready => Outcome.resume (eval iterable ready) fun
          | .next => fun iterated =>
            Outcome.resume (completeCall iterated (some resultSlot)
              (eval loop (locals.foldl Lists.State.allocateSlot iterated))) fun
              | .next => eval returnResult
              | signal => pure signal
          | signal => pure signal
        | signal => pure signal) = out := by
  rw [exec_iff_denoteBody, Proofs.Languages.Starlark.Functions.Comprehensions.scoped_order] <;> rfl

/-- A failing first iterable leaves its effects and restores the caller.
The comprehension's lexical targets and first cursor are entered only after success. -/
theorem first_iterable_failure (program : Program) (available : List DeclarationId)
    (target : Binding) (privateSlots locals : List Binding) (first : Lists.Iteration.LoopTarget)
    (initial iterable rest : Body) (state ready stopped : Lists.State) (error : Lists.Error)
    (allocated : denoteBody program available initial
      ((resultSlot :: operandSlot :: privateSlots).foldl Lists.State.allocateSlot state) = .ok .next ready)
    (failed : denoteBody program available iterable ready = .error error stopped) :
    denoteBody program available (compileScopedWith target privateSlots locals first initial iterable rest) state =
      .error error (restoreCaller state stopped) :=
  Proofs.Languages.Starlark.Functions.Comprehensions.first_iterable_failure
    program available target privateSlots locals first initial iterable rest state ready stopped error allocated failed

/-- At a reached dictionary head, the key and value run before the shared
dictionary update. A failed key skips the value and either failure skips the update. -/
theorem dict_yield_order (program : Program) (available : List DeclarationId)
    (key value : Body) (state : State) :
    denoteBody program available (putYield key value) state =
      Outcome.resume (denoteBody program available key state) fun
        | .next => fun next =>
          Outcome.resume (denoteBody program available value next) fun
            | .next => denoteBody program available putResult
            | signal => pure signal
        | signal => pure signal :=
  Proofs.Languages.Starlark.Functions.Comprehensions.dict_yield_order program available key value state

end Silmaril.Languages.Starlark.Functions.Comprehensions

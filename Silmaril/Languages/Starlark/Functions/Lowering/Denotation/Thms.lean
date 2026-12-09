module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Source.Defs
public import Silmaril.Languages.Starlark.Functions.Expressions.Thms
public import Silmaril.Languages.Starlark.Functions.Thms
public import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome)
open Lists.Iteration (Flow LoopTarget truth denoteForIn finishState iterators_denoteForIn bindTarget)

/-- Every operational derivation agrees with direct denotation on the exact
result or error and final state. -/
theorem denoteExpr_eq_of_evaluates {program : Program} {available : List DeclarationId}
    {state : State} {expression : Expr} {out : Outcome Lists.Value}
    (ran : Evaluates program available state expression out) :
    denoteExpr program available expression state = out :=
  denoteExprWith_eq_of_evaluates (fun _ _ _ call => (exec_iff_denoteBody _ _ _ _ _).mp call) ran

/-- An expression with admissible atoms also has an operational derivation
for its denotational outcome. No initial heap or scratch-slot condition is needed. -/
theorem evaluates_iff_denoteExpr (program : Program) (available : List DeclarationId)
    {expression : Expr} (admitted : Admitted expression) (state : State) (out : Outcome Lists.Value) :
    Evaluates program available state expression out ↔ denoteExpr program available expression state = out :=
  ⟨denoteExpr_eq_of_evaluates,
    fun h => h ▸ evaluatesWith_denote program available (coreClosureRuns program available)
      (coreClosureMeaning program available)
      (fun _ _ => (exec_iff_denoteBody _ _ _ _ _).mpr rfl) admitted state⟩

/-- The receiver runs once before the subscript. The primitive reads from the
reached heap and earlier errors bypass the remaining work. -/
theorem execExpr_index_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (receiver subscript : Expr) (state : State) (out : Outcome Lists.Value) :
    ExecExpr program available state (.index receiver subscript) out ↔
      (Outcome.resume (denoteExpr program available receiver state) fun value next =>
        Outcome.resume (denoteExpr program available subscript next) (Lists.readIndex value)) = out := by
  rw [Functions.execExpr_iff_denoteExpr]
  change denoteExpr program available (.index receiver subscript) state = out ↔ _
  simp only [denoteExpr, denoteExprWith]

/-- All slice operands run in order before the primitive checks the carrier
and the bound values. Operand failure bypasses the primitive. -/
theorem execExpr_slice_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (receiver start stop stride : Expr) (state : State) (out : Outcome Lists.Value) :
    ExecExpr program available state (.slice receiver start stop stride) out ↔
      Outcome.resume (([receiver, start, stop, stride].mapM (denoteExpr program available)) state)
        Lists.readSliceOperands = out := by
  rw [Functions.execExpr_iff_denoteExpr]
  change denoteExpr program available (.slice receiver start stop stride) state = out ↔ _
  simp only [denoteExpr, denoteExprWith]
  rw [List.mapM_subtype (g := denoteExpr program available) (fun _ _ => rfl), List.unattach_attach]

/-- Comparison uses both reached values in the heap left by the right operand. -/
theorem execExpr_compare_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (op : Lists.ComparisonOp) (left right : Expr) (state : State) (out : Outcome Lists.Value) :
    ExecExpr program available state (.compare op left right) out ↔
      (Outcome.resume (denoteExpr program available left state) fun lhs next =>
        Outcome.resume (denoteExpr program available right next) (Lists.Comparison.apply op lhs)) = out := by
  rw [Functions.execExpr_iff_denoteExpr]
  change denoteExpr program available (.compare op left right) state = out ↔ _
  simp only [denoteExpr, denoteExprWith]

/-- A scalar operator only runs after its operands succeed in order. -/
theorem execExpr_scalarOp_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (op : Lists.ScalarOp) (operands : List Expr) (state : State) (out : Outcome Lists.Value) :
    ExecExpr program available state (.scalarOp op operands) out ↔
      Outcome.resume ((operands.mapM (denoteExpr program available)) state) op.apply = out := by
  rw [Functions.execExpr_iff_denoteExpr]
  change denoteExpr program available (.scalarOp op operands) state = out ↔ _
  simp only [denoteExpr, denoteExprWith]
  rw [List.mapM_subtype (g := denoteExpr program available) (fun _ _ => rfl), List.unattach_attach]

/-- Native return delivers the direct expression result or error with its exact residual state. -/
theorem exec_returnExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (expression : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.returnExpr expression) out ↔
      Outcome.resume (denoteExpr program available expression state)
        (fun value => pure (.returned value)) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- Assignment commits the value on success and propagates the exact expression error and state. -/
theorem exec_assignExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (target : Binding) (expression : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.assignExpr target expression) out ↔
      Outcome.resume (denoteExpr program available expression state)
        (fun value next => .ok .next (next.write target value)) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- Pattern assignment evaluates its RHS once before entering the shared binder. -/
theorem exec_assignTargetExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (target : LoopTarget) (rhs : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.assignTargetExpr target rhs) out ↔
      (Outcome.resume (denoteExpr program available rhs state) fun value next =>
        Outcome.resume (bindTarget target value next) fun () => pure .next) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- A subscript write evaluates RHS, receiver and subscript in order, then
applies the shared write primitive to the exact state left by the operands. -/
theorem exec_setIndexExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.setIndexExpr receiver subscript rhs) out ↔
      (Outcome.resume (denoteExpr program available rhs state) fun value next =>
        Outcome.resume (denoteExpr program available receiver next) fun target next =>
          Outcome.resume (denoteExpr program available subscript next) fun index next =>
            Outcome.resume (Lists.writePlainIndex target index value next) fun _ => pure .next) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- Indexed augmentation reads before its RHS and writes through the saved
target, passing the reached state of the operation to the final store. -/
theorem exec_augmentIndexExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (receiver subscript rhs : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.augmentIndexExpr op receiver subscript rhs) out ↔
      (Outcome.resume (denoteExpr program available receiver state) fun target next =>
        Outcome.resume (denoteExpr program available subscript next) fun index next =>
          Outcome.resume (Lists.readIndex target index next) fun previous next =>
            finishIndexAugment target index op previous (denoteExpr program available rhs next)) = out := by
  rw [exec_iff_denoteBody, denoteBody]

abbrev exec_addIndexExpr_iff_denoteExpr (program : Program) (available : List DeclarationId) :=
  exec_augmentIndexExpr_iff_denoteExpr program available .add

/-- A reached write failure reports the write's state, including the
successful operation's effects. -/
theorem exec_augmentIndexExpr_of_write_failure
    {op : AugmentedOp} {program : Program} {available : List DeclarationId} {receiver subscript rhs : Expr}
    {initial selected indexed loaded evaluated updated failed : State}
    {target index previous value result : Lists.Value} {error : Lists.Error}
    (receiverRan : denoteExpr program available receiver initial = .ok target selected)
    (indexRan : denoteExpr program available subscript selected = .ok index indexed)
    (read : Lists.readIndex target index indexed = .ok previous loaded)
    (rhsRan : denoteExpr program available rhs loaded = .ok value evaluated)
    (operation : applyIndexedAugment target op previous value evaluated = .ok result updated)
    (write : Lists.writeIndex target index result updated = .error error failed) :
    Exec program available initial (.augmentIndexExpr op receiver subscript rhs) (.error error failed) :=
  (exec_augmentIndexExpr_iff_denoteExpr _ _ _ _ _ _ _ _).2 (by
    simp only [receiverRan, indexRan, read, rhsRan, finishIndexAugment, operation, write, Outcome.resume])

abbrev exec_addIndexExpr_of_write_failure := @exec_augmentIndexExpr_of_write_failure .add

/-- Read the lexical slot before evaluating the RHS, then write only after
the operation succeeds, using the state it leaves. -/
theorem exec_augmentNameExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (op : AugmentedOp) (target : Binding) (rhs : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.augmentNameExpr op target rhs) out ↔
      (Outcome.resume (state.read (.bound target)) fun previous next =>
        finishNameAugment true op target previous (denoteExpr program available rhs next)) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- A successful test selects one body in its resulting state. Errors propagate with their state. -/
theorem exec_branchExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (test : Expr) (yes no : Body) (state : State) (out : Outcome Flow) :
    Exec program available state (.branchExpr test yes no) out ↔
      (Outcome.resume (Outcome.resume (denoteExpr program available test state) truth) fun flag next =>
        if flag then denoteBody program available yes next else denoteBody program available no next) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- A native loop acquires its iterator from the exact outcome of the direct operand. -/
theorem exec_forInExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (target : LoopTarget) (iterable : Expr) (body : Body) (state : State) (out : Outcome Flow) :
    Exec program available state (.forInExpr target iterable body) out ↔
      denoteForIn target (denoteBody program available body)
        (denoteExpr program available iterable state) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- The loop restores the guard stack left by iterable evaluation on every exit. -/
theorem iterators_forInExpr (program : Program) (available : List DeclarationId)
    (target : LoopTarget) (iterable : Expr) (body : Body) (state : State) :
    (finishState (denoteBody program available (.forInExpr target iterable body) state)).iterators =
      (finishState (denoteExpr program available iterable state)).iterators := by
  rw [denoteBody]
  exact iterators_denoteForIn target (denoteBody program available body) (denoteExpr program available iterable state)

/-- The definition evaluates defaults once in order before installing the closure.
A failed operand propagates its exact state through `Outcome.resume`. -/
theorem exec_define_iff_denoteDefaults (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (state : State) (out : Outcome Flow) :
    Exec program available state (.define target id) out ↔
      Outcome.resume ((defaultOperands program id).mapM (denoteExpr program available) state)
        (define program target id) = out := by
  rw [exec_iff_denoteBody, denoteBody]

end Silmaril.Languages.Starlark.Functions.Lowering

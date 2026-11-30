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
            Outcome.resume (Lists.writeIndex target index value next) fun _ => pure .next) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- Indexed `+=` reads before its RHS and writes through the saved target.
An in-place addition's effects survive even if the final store fails. -/
theorem exec_addIndexExpr_iff_denoteExpr (program : Program) (available : List DeclarationId)
    (receiver subscript rhs : Expr) (state : State) (out : Outcome Flow) :
    Exec program available state (.addIndexExpr receiver subscript rhs) out ↔
      (Outcome.resume (denoteExpr program available receiver state) fun target next =>
        Outcome.resume (denoteExpr program available subscript next) fun index next =>
          Outcome.resume (Lists.readIndex target index next) fun previous next =>
            Outcome.resume (denoteExpr program available rhs next) fun value next =>
              Outcome.resume (applyIndexedAdd previous value next) fun sum next =>
                Outcome.resume (Lists.writeIndex target index sum next) fun _ => pure .next) = out := by
  rw [exec_iff_denoteBody, denoteBody]

/-- A reached write failure reports the write's state, including the
successful in-place addition's effects. -/
theorem exec_addIndexExpr_of_write_failure
    {program : Program} {available : List DeclarationId} {receiver subscript rhs : Expr}
    {initial selected indexed loaded evaluated added failed : State}
    {target index previous value sum : Lists.Value} {error : Lists.Error}
    (receiverRan : denoteExpr program available receiver initial = .ok target selected)
    (indexRan : denoteExpr program available subscript selected = .ok index indexed)
    (read : Lists.readIndex target index indexed = .ok previous loaded)
    (rhsRan : denoteExpr program available rhs loaded = .ok value evaluated)
    (addition : applyIndexedAdd previous value evaluated = .ok sum added)
    (write : Lists.writeIndex target index sum added = .error error failed) :
    Exec program available initial (.addIndexExpr receiver subscript rhs) (.error error failed) :=
  (exec_addIndexExpr_iff_denoteExpr _ _ _ _ _ _ _).2 (by
    simp only [receiverRan, indexRan, read, rhsRan, addition, write, Outcome.resume])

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

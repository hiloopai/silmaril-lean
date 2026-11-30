module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Modules.Resolve.Thms
public import Silmaril.Languages.Starlark.Modules.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.Branch
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.CallArguments
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.SequenceDisplay
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.Target

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

/-- Existing module agreement applies to the normalized commands produced by the frontend. -/
theorem initializes_iff_run (parsed : ParsedModule) (out : Modules.Resolve.Result) :
    Modules.Resolve.Initializes parsed.toCommands (fun _ => none) {} #[] out ↔ parsed.run = out :=
  Modules.Resolve.initializes_iff_runModule parsed.toCommands (fun _ => none) {} #[] out

/-- After successful UTF-8 intake, the module judgment covers validation,
publication and the exact residual state of the public entry point. -/
theorem initializes_iff_runUtf8 {bytes : ByteArray} {parsed : ParsedModule}
    (parsedBytes : parseUtf8 bytes = .ok parsed) (out : Modules.Resolve.Result) :
    Modules.Resolve.Initializes parsed.toCommands (fun _ => none) {} #[] out ↔
      runUtf8 bytes = out.mapError IntakeError.validation := by
  rw [initializes_iff_run, runUtf8, parsedBytes]
  change _ ↔ parsed.run.mapError IntakeError.validation = out.mapError IntakeError.validation
  cases parsed.run <;> cases out <;> simp [Except.mapError]

/-- Successful lowering preserves explicit keyword names in source order,
including any repetitions for normalized validation. -/
theorem lowerNamedArguments_names {arguments : List LocatedNamedArgument}
    {lowered : List (String × Functions.Lowering.Resolve.SourceExpr)}
    (lowering : lowerNamedArguments arguments = .ok lowered) :
    lowered.map Prod.fst = arguments.map LocatedNamedArgument.name :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.lowerNamedArguments_names lowering

/-- The normalized call and its source spans have the same positional count,
ordered explicit names, and presence of each spread. -/
theorem lowerCall_operands {callee : String} {arguments : LocatedCallArguments}
    {result : LoweredCall} (lowering : lowerCall callee arguments = .ok result) :
    ∃ positional named star starStar,
      result.expression = .call (.scalar (.read callee)) positional named star starStar ∧
      result.spans = arguments.spans ∧
      callShape result.spans = Functions.Lowering.argumentShape positional named star starStar :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.lowerCall_operands lowering

/-- Successful application lowering uses exactly the lowered callee and preserves
the application's span, callee span, and grouped operand locations. -/
theorem lowerApplication_parts {span : Span} {callee : CallOperand}
    {arguments : LocatedCallArguments} {result : LoweredOperand}
    (lowering : lowerOperand (.call span callee arguments) = .ok result) :
    ∃ callable positional named star starStar,
      lowerOperand callee = .ok callable ∧
      result.expression = .call callable.expression positional named star starStar ∧
      result.applications.head? = some ⟨span, callee.span, arguments.spans⟩ ∧
      callShape arguments.spans = Functions.Lowering.argumentShape positional named star starStar :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.lowerApplication_parts lowering

open Functions.Lowering

/-- Resolving a lowered name pattern recovers its ordered lexical writes,
including repeated names. Tuple and list spellings have the same binder. -/
theorem resolveTarget_lowerTarget (slot : String → Binding) (unsupported : Modules.Resolve.Error)
    (target : TargetPattern) :
    Modules.Resolve.resolveTarget slot unsupported (lowerTarget target) = .ok (targetLayout slot target) :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.resolveTarget_lowerTarget slot unsupported target

/-- Module target leaves enter the global occurrence list at the command's
position, retaining repetitions for the collision check. -/
theorem assignTarget_globalNames (before after : List Modules.Resolve.Command)
    (target : TargetPattern) (rhs : Resolve.SourceExpr) :
    Modules.Resolve.globalNames (before ++ .assignTarget (lowerTarget target) rhs :: after) =
      Modules.Resolve.globalNames before ++ (targetLayout Modules.globalSlot target).2 ++
        Modules.Resolve.globalNames after := by
  simp [Modules.Resolve.globalNames, resolveTarget_lowerTarget, List.append_assoc]
  rfl

/-- A reached global pattern assignment uses one RHS result and the same
ordered binder as function suites. Its effects precede module publication. -/
theorem assignModuleTarget_agrees (span : Span) (target : TargetPattern) (value : CallOperand)
    (rhs : LoweredOperand) (lowered : lowerOperand value = .ok rhs)
    (block : Modules.Resolve.BlockContext) (program : Functions.Program)
    (resolved : Functions.Lowering.Expr) (reads : List Binding)
    (operand : Resolve.resolveTracked block.reads rhs.expression = .ok (resolved, reads))
    (host : Modules.Catalog) (state : Lists.State) (out : Modules.Result Unit) :
    let command := Modules.Resolve.Command.assignTarget (lowerTarget target) rhs.expression
    let pattern := (targetLayout Modules.globalSlot target).1
    let code := Modules.Command.exec (.assignTargetExpr pattern resolved)
    lowerCommand ⟨span, .assignTarget target value⟩ = .ok (some ⟨span, command, rhs.applications⟩) ∧
      Modules.Resolve.elaborateCommand block command program = .ok (code, program) ∧
      (Modules.Executes program host state code out ↔
        Modules.afterCode (Lists.Outcome.resume (denoteExpr program (List.range program.size) resolved state)
          fun value next => Lists.Outcome.resume (Lists.Iteration.bindTarget pattern value next) fun () =>
            pure .next) = out) := by
  refine ⟨by simp [lowerCommand_assignTarget, lowered, bind, Except.bind, pure, Except.pure],
    Modules.Resolve.elaborateCommand_patternAssignment _ _ _ _ _ _ _
      (resolveTarget_lowerTarget _ _ _) operand, ?_⟩
  rw [Modules.executes_iff_runCommand]
  simp only [Modules.runCommand, Modules.TopCode.body, Functions.run, Functions.denoteBody, denoteExpr]

/-- Every target leaf is a binder in the whole function, even when the
statement is unreachable. -/
theorem assignTarget_localNames (target : TargetPattern) (rhs : Resolve.SourceExpr) :
    (Modules.Resolve.Statement.assignTarget (lowerTarget target) rhs).localNames =
      .ok (targetLayout Modules.fileSlot target).2 := by
  simp [Modules.Resolve.Statement.localNames, resolveTarget_lowerTarget, bind, Except.bind, pure, Except.pure]

/-- Pattern assignment evaluates the RHS once before binding. An RHS
failure skips all writes and a failed nested target keeps reached writes. -/
theorem assignTarget_agrees (span : Span) (target : TargetPattern) (value : CallOperand)
    (rhs : LoweredOperand) (lowered : lowerOperand value = .ok rhs)
    (block : Modules.Resolve.BlockContext) (program : Functions.Program)
    (resolved : Functions.Lowering.Expr) (reads : List Binding)
    (operand : Resolve.resolveTracked block.reads rhs.expression = .ok (resolved, reads))
    (available : List Functions.DeclarationId) (state : Lists.State)
    (out : Lists.Outcome Lists.Iteration.Flow) :
    let statement := Modules.Resolve.Statement.assignTarget (lowerTarget target) rhs.expression
    let pattern := (targetLayout Modules.fileSlot target).1
    let code := Functions.Body.assignTargetExpr pattern resolved
    lowerBodyStmt span (.assignTarget target value) = .ok ⟨statement, rhs.applications⟩ ∧
      Modules.Resolve.compileBody block statement program = .ok (⟨code, reads⟩, program) ∧
      (Functions.Exec program available state code out ↔
        (Lists.Outcome.resume (denoteExpr program available resolved state) fun value next =>
          Lists.Outcome.resume (Lists.Iteration.bindTarget pattern value next) fun () => pure .next) = out) := by
  refine ⟨?_, Modules.Resolve.compileBody_patternAssignment _ _ _ _ _ _ _
      (resolveTarget_lowerTarget _ _ _) operand, exec_assignTargetExpr_iff_denoteExpr _ _ _ _ _ _⟩
  simp [lowerBodyStmt_assignTarget, lowered, bind, Except.bind, pure, Except.pure]

/-- A located simple indexed store declares no names. After elaboration,
its exact outcome uses one RHS, receiver and index evaluation in that order,
then performs the shared write in the resulting heap. -/
theorem setIndex_agrees (span : Span) (receiver subscript value : CallOperand)
    (target key rhs : LoweredOperand)
    (targetLowered : lowerOperand receiver = .ok target)
    (keyLowered : lowerOperand subscript = .ok key)
    (rhsLowered : lowerOperand value = .ok rhs)
    (block : Modules.Resolve.BlockContext) (program : Functions.Program)
    (targetCode keyCode rhsCode : Functions.Lowering.Expr)
    (targetReads keyReads rhsReads : List Binding)
    (targetRead : Resolve.resolveTracked block.reads target.expression = .ok (targetCode, targetReads))
    (keyRead : Resolve.resolveTracked block.reads key.expression = .ok (keyCode, keyReads))
    (rhsRead : Resolve.resolveTracked block.reads rhs.expression = .ok (rhsCode, rhsReads))
    (available : List Functions.DeclarationId) (state : Lists.State)
    (out : Lists.Outcome Lists.Iteration.Flow) :
    let statement := Modules.Resolve.Statement.setIndex target.expression key.expression rhs.expression
    let code := Functions.Body.setIndexExpr targetCode keyCode rhsCode
    lowerBodyStmt span (.setIndex receiver subscript value) =
        .ok ⟨statement, target.applications ++ key.applications ++ rhs.applications⟩ ∧
      statement.localNames = .ok [] ∧
      Modules.Resolve.compileBody block statement program =
        .ok (⟨code, rhsReads ++ (targetReads ++ keyReads)⟩, program) ∧
      (Functions.Exec program available state code out ↔
        (Lists.Outcome.resume (denoteExpr program available rhsCode state) fun value next =>
          Lists.Outcome.resume (denoteExpr program available targetCode next) fun receiver next =>
            Lists.Outcome.resume (denoteExpr program available keyCode next) fun index next =>
              Lists.Outcome.resume (Lists.writeIndex receiver index value next) fun () => pure .next) = out) := by
  refine ⟨?_, rfl, Modules.Resolve.compileBody_setIndex _ _ _ _ _ _ _ _ _ _ _ rhsRead targetRead keyRead,
    exec_setIndexExpr_iff_denoteExpr _ _ _ _ _ _ _⟩
  simp [lowerBodyStmt_setIndex, rhsLowered, targetLowered, keyLowered, bind, Except.bind, pure, Except.pure]

/-- Indexed `+=` uses one receiver and raw index across the old-value
read and the write-back. The state left by addition reaches the write. -/
theorem addIndex_agrees (span : Span) (receiver subscript value : CallOperand)
    (target key rhs : LoweredOperand)
    (targetLowered : lowerOperand receiver = .ok target)
    (keyLowered : lowerOperand subscript = .ok key)
    (rhsLowered : lowerOperand value = .ok rhs)
    (block : Modules.Resolve.BlockContext) (program : Functions.Program)
    (targetCode keyCode rhsCode : Functions.Lowering.Expr)
    (targetReads keyReads rhsReads : List Binding)
    (targetRead : Resolve.resolveTracked block.reads target.expression = .ok (targetCode, targetReads))
    (keyRead : Resolve.resolveTracked block.reads key.expression = .ok (keyCode, keyReads))
    (rhsRead : Resolve.resolveTracked block.reads rhs.expression = .ok (rhsCode, rhsReads))
    (available : List Functions.DeclarationId) (state : Lists.State)
    (out : Lists.Outcome Lists.Iteration.Flow) :
    let statement := Modules.Resolve.Statement.addIndex target.expression key.expression rhs.expression
    let code := Functions.Body.addIndexExpr targetCode keyCode rhsCode
    lowerBodyStmt span (.addIndex receiver subscript value) =
        .ok ⟨statement, target.applications ++ key.applications ++ rhs.applications⟩ ∧
      statement.localNames = .ok [] ∧
      Modules.Resolve.compileBody block statement program =
        .ok (⟨code, targetReads ++ keyReads ++ rhsReads⟩, program) ∧
      (Functions.Exec program available state code out ↔
        (Lists.Outcome.resume (denoteExpr program available targetCode state) fun target next =>
          Lists.Outcome.resume (denoteExpr program available keyCode next) fun index next =>
            Lists.Outcome.resume (Lists.readIndex target index next) fun previous next =>
              Lists.Outcome.resume (denoteExpr program available rhsCode next) fun value next =>
                Lists.Outcome.resume (Functions.applyIndexedAdd previous value next) fun sum next =>
                  Lists.Outcome.resume (Lists.writeIndex target index sum next) fun () => pure .next) = out) := by
  refine ⟨?_, rfl, Modules.Resolve.compileBody_addIndex _ _ _ _ _ _ _ _ _ _ _ targetRead keyRead rhsRead,
    exec_addIndexExpr_iff_denoteExpr _ _ _ _ _ _ _⟩
  simp [lowerBodyStmt_addIndex, targetLowered, keyLowered, rhsLowered, bind, Except.bind, pure, Except.pure]

/-- The collected loop binders are the target leaves followed by the suite's
binders. The iterable contributes reads only. -/
theorem forIn_localNames (target : TargetPattern) (iterable : Resolve.SourceExpr)
    (body : Modules.Resolve.Statement) :
    (Modules.Resolve.Statement.forInTarget (lowerTarget target) iterable body).localNames =
      body.localNames.map (fun names => (targetLayout Modules.fileSlot target).2 ++ names) := by
  simp [Modules.Resolve.Statement.localNames, resolveTarget_lowerTarget, bind, Except.bind, pure, Except.pure]
  cases body.localNames <;> rfl

/-- A located loop lowers and resolves compositionally. The native loop
retains writes reached during binding and restores the iterable's guard
stack on every exit, including failed unpacking before the suite. -/
theorem forIn_agrees (span : Span) (target : TargetPattern) (iterable : CallOperand)
    (body : List (LocatedStmt FunctionStmt)) (operand : LoweredOperand) (suite : List LoweredBody)
    (operandLowered : lowerOperand iterable = .ok operand)
    (suiteLowered : body.mapM (fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .ok suite)
    (block : Modules.Resolve.BlockContext) (initial final : Functions.Program)
    (resolved : Functions.Lowering.Expr) (reads : List Binding) (compiled : Modules.Resolve.ResolvedBody)
    (operandResolved : Resolve.resolveTracked block.reads operand.expression = .ok (resolved, reads))
    (suiteResolved : Modules.Resolve.compileBody block (LoweredBody.sequence suite) initial = .ok (compiled, final))
    (available : List Functions.DeclarationId) (state : Lists.State)
    (out : Lists.Outcome Lists.Iteration.Flow) :
    let statement := Modules.Resolve.Statement.forInTarget (lowerTarget target) operand.expression
      (LoweredBody.sequence suite)
    let layout := targetLayout Modules.fileSlot target
    let loop := Functions.Body.forInExpr layout.1 resolved compiled.code
    lowerBodyStmt span (.forIn target iterable body) =
        .ok ⟨statement, operand.applications ++ suite.flatMap LoweredBody.applications⟩ ∧
      Modules.Resolve.compileBody block statement initial = .ok (⟨loop, reads ++ compiled.reads⟩, final) ∧
      (Functions.Exec final available state loop out ↔
        Lists.Iteration.denoteForIn layout.1 (Functions.denoteBody final available compiled.code)
          (denoteExpr final available resolved state) = out) ∧
      (Lists.Iteration.finishState (Functions.denoteBody final available loop state)).iterators =
        (Lists.Iteration.finishState (denoteExpr final available resolved state)).iterators := by
  refine ⟨?_, Modules.Resolve.compileBody_patternFor _ _ _ _ _ _ _ _ _ _
      (resolveTarget_lowerTarget _ _ _) operandResolved suiteResolved,
    exec_forInExpr_iff_denoteExpr _ _ _ _ _ _ _, iterators_forInExpr _ _ _ _ _ _⟩
  simp [lowerBodyStmt_forIn, operandLowered, suiteLowered, bind, Except.bind, pure, Except.pure]

/-- Evaluate the resolved callee once, then evaluate operands from its resulting state. -/
theorem denoteCall_calleeFirst (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (callee : Functions.Lowering.Expr)
    (positional : List Functions.Lowering.Expr) (keywords : List (String × Functions.Lowering.Expr))
    (star starStar : Option Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.call callee positional keywords star starStar) state =
      match denoteExprWith program available bodyMeaning callee state with
      | .ok value next =>
        (do
          let operands ← (argumentExprs positional keywords star starStar).mapM
            (denoteExprWith program available bodyMeaning)
          denoteApplicationWith program available bodyMeaning
            (argumentShape positional keywords star starStar) (value :: operands)) next
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteCall_calleeFirst
    program available bodyMeaning callee positional keywords star starStar state

/-- A failed callee bypasses operand evaluation and preserves its error state. -/
theorem denoteCall_calleeError {program : Functions.Program} {available : List Functions.DeclarationId}
    {bodyMeaning : ClosureMeaning available} {callee : Functions.Lowering.Expr} {positional : List Functions.Lowering.Expr}
    {keywords : List (String × Functions.Lowering.Expr)} {star starStar : Option Functions.Lowering.Expr}
    {state next : Lists.State}
    {error : Lists.Error} (failure : denoteExprWith program available bodyMeaning callee state = .error error next) :
    denoteExprWith program available bodyMeaning (.call callee positional keywords star starStar) state =
      .error error next := by
  rw [denoteCall_calleeFirst, failure]

/-- A logical expression tests the left result before evaluating the right.
The skipped or failing branch returns the exact state reached so far. -/
theorem denoteLogical_order (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (op : LogicalOp)
    (left right : Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.logical op left right) state =
      match denoteExprWith program available bodyMeaning left state with
      | .ok value next =>
        match Lists.Iteration.truth value next with
        | .ok flag after =>
          if (if op = .and then flag else !flag) then
            denoteExprWith program available bodyMeaning right after
          else .ok value after
        | .error error after => .error error after
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteLogical_order
    program available bodyMeaning op left right state

/-- Run the condition and its truth test, then evaluate only the selected
arm from the resulting state. Condition failures retain their exact state. -/
theorem denoteConditional_order (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (test yes no : Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.branch test yes no) state =
      match denoteExprWith program available bodyMeaning test state with
      | .ok value next =>
        match Lists.Iteration.truth value next with
        | .ok flag after => denoteExprWith program available bodyMeaning (if flag then yes else no) after
        | .error error after => .error error after
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteConditional_order
    program available bodyMeaning test yes no state

/-- A resolved statement tests its expression once, then executes only the
selected suite from the resulting state. An `elif` lives in the false suite,
so an earlier true or failing test skips it. -/
theorem denoteBranchExpr_order (program : Functions.Program) (available : List Functions.DeclarationId)
    (test : Functions.Lowering.Expr) (yes no : Functions.Body) (state : Lists.State) :
    Functions.denoteBody program available (.branchExpr test yes no) state =
      match denoteExprWith program available
          (fun plan next => Functions.denoteBody program
            (Functions.withoutDeclaration available plan.id) plan.body next)
          test state with
      | .ok value next =>
        match Lists.Iteration.truth value next with
        | .ok flag after => Functions.denoteBody program available (if flag then yes else no) after
        | .error error after => .error error after
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteBranchExpr_order program available test yes no state

/-- Evaluate the elements in list order. Allocate the display only after every
element succeeds, and preserve the exact prefix state on failure. -/
theorem denoteList_order (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (elements : List Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.list elements) state =
      match (elements.mapM (denoteExprWith program available bodyMeaning)) state with
      | .ok values next => Lists.allocate values next
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteList_order program available bodyMeaning elements state

/-- Evaluate the first element once and start the remaining elements in its
resulting state. Either failure returns directly to the caller. -/
theorem denoteList_cons (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (first : Functions.Lowering.Expr)
    (rest : List Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.list (first :: rest)) state =
      match denoteExprWith program available bodyMeaning first state with
      | .ok value next =>
        match (rest.mapM (denoteExprWith program available bodyMeaning)) next with
        | .ok values after => Lists.allocate (value :: values) after
        | .error error after => .error error after
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteList_cons program available bodyMeaning first rest state

/-- Evaluate the elements in tuple order. Allocate the display only after every
element succeeds, and preserve the exact prefix state on failure. -/
theorem denoteTuple_order (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (elements : List Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.tuple elements) state =
      match (elements.mapM (denoteExprWith program available bodyMeaning)) state with
      | .ok values next => Lists.allocateTuple values next
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteTuple_order program available bodyMeaning elements state

/-- Evaluate the first element once and start the remaining elements in its
resulting state. Either failure returns directly to the caller. -/
theorem denoteTuple_cons (program : Functions.Program) (available : List Functions.DeclarationId)
    (bodyMeaning : ClosureMeaning available) (first : Functions.Lowering.Expr)
    (rest : List Functions.Lowering.Expr) (state : Lists.State) :
    denoteExprWith program available bodyMeaning (.tuple (first :: rest)) state =
      match denoteExprWith program available bodyMeaning first state with
      | .ok value next =>
        match (rest.mapM (denoteExprWith program available bodyMeaning)) next with
        | .ok values after => Lists.allocateTuple (value :: values) after
        | .error error after => .error error after
      | .error error next => .error error next :=
  Silmaril.Proofs.Languages.Starlark.Frontend.Module.denoteTuple_cons program available bodyMeaning first rest state

end Silmaril.Languages.Starlark.Frontend.Module

module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Modules.Resolve.Thms
public import Silmaril.Languages.Starlark.Modules.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.Branch
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.CallArguments
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.DictionaryDisplay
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

/-- A located root comprehension assignment, after lowering and checked lexical
elaboration, agrees with the existing comprehension denotation on the full command outcome. -/
theorem moduleComprehension_agrees (span root : Span) (name : String)
    (head : ComprehensionHead CallOperand) (target : TargetPattern) (iterable : CallOperand)
    (clauses : List (ComprehensionClause CallOperand))
    (rhs : Modules.Resolve.CompExpr) (applications : List ApplicationSpans)
    (lowered : lowerComprehension head target iterable clauses = .ok (rhs, applications))
    (block : Modules.Resolve.BlockContext) (initial final : Functions.Program)
    (value : Functions.Comprehensions.Expression) (reads : List Binding)
    (resolved : Modules.Resolve.elaborateAssignmentRhs block.reads rhs initial = .ok ((value, reads), final))
    (host : Modules.Catalog) (state : Lists.State) (out : Modules.Result Unit) :
    let normalized := Modules.Resolve.Command.assignCompExpr name rhs
    let command := Modules.Command.exec (.assignCompExpr name value)
    lowerCommand ⟨span, .assignCall name (.comprehension root head target iterable clauses)⟩ =
        .ok (some ⟨span, normalized, applications⟩) ∧
      Modules.Resolve.elaborateCommand block normalized initial = .ok (command, final) ∧
      (Modules.Executes final host state command out ↔
        Modules.afterCode (Functions.denoteBody final (List.range final.size) (value.body (Modules.globalSlot name))
          state) = out) :=
  ⟨by rw [lowerCommand_assignComprehension, lowered]; rfl,
    Modules.Resolve.elaborateCommand_assignCompExpr _ _ _ _ _ _ _ resolved,
    Modules.executes_iff_runCommand _ _ _ _ _⟩

/-- After checked elaboration, a comprehension at a function return has the
exact operational and denotational outcome of the existing return code. -/
theorem returnComprehension_agrees (span root : Span)
    (head : ComprehensionHead CallOperand) (target : TargetPattern) (iterable : CallOperand)
    (clauses : List (ComprehensionClause CallOperand))
    (rhs : Modules.Resolve.CompExpr) (applications : List ApplicationSpans)
    (lowered : lowerComprehension head target iterable clauses = .ok (rhs, applications))
    (block : Modules.Resolve.BlockContext) (initial final : Functions.Program)
    (value : Functions.Comprehensions.Expression) (reads : List Binding)
    (resolved : Modules.Resolve.elaborateAssignmentRhs block.reads rhs initial = .ok ((value, reads), final))
    (available : List Functions.DeclarationId) (state : Lists.State) (out : Lists.Outcome Lists.Iteration.Flow) :
    let normalized := Modules.Resolve.Statement.retCompExpr rhs
    let code := value.returnCode Functions.Comprehensions.directStages
    lowerBodyStmt span (.returnCall (.comprehension root head target iterable clauses)) =
        .ok ⟨normalized, applications⟩ ∧
      Modules.Resolve.compileBody block normalized initial = .ok (⟨code, reads⟩, final) ∧
      (Functions.Exec final available state code out ↔ Functions.denoteBody final available code state = out) :=
  ⟨by rw [lowerBodyStmt_returnComprehension, lowered]; rfl,
    Modules.Resolve.compileBody_retCompExpr _ _ _ _ _ _ resolved,
    Functions.exec_iff_denoteBody _ _ _ _ _⟩

/-- For a located dictionary display, compose ordered lowering and resolution
with allocation, key evaluation, value evaluation and insertion in pair order.
With admitted atoms the independent rules agree on the value or first error and its full state. -/
theorem dictionaryDisplay_agrees (span : Span) (entries : List (CallOperand × CallOperand))
    (lowered : List (LoweredOperand × LoweredOperand))
    (lowering : (entries.mapM fun (key, value) => do
      return (← lowerOperand key, ← lowerOperand value)) = .ok lowered)
    (context : Resolve.Context) (codes : List (Functions.Lowering.Expr × Functions.Lowering.Expr))
    (before after : List Binding)
    (resolved : ((lowered.mapM fun (pair : LoweredOperand × LoweredOperand) => do
      return (← Resolve.resolveExpr context pair.1.expression,
        ← Resolve.resolveExpr context pair.2.expression)) before) = .ok (codes, after))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (admitted : Admitted (.dict codes)) (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let source := Resolve.SourceExpr.dict (lowered.map fun (key, value) => (key.expression, value.expression))
    let eval := denoteExpr program available
    lowerOperand (.dict span entries) = .ok
        ⟨source, lowered.flatMap fun (key, value) => key.applications ++ value.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (.dict codes, after) ∧
      (Evaluates program available state (.dict codes) out ↔
        (Lists.Outcome.resume (Lists.allocateDict [] state) fun receiver next =>
          Lists.Outcome.resume (denoteEntries receiver (codes.map fun (key, value) => (eval key, eval value)) next)
            fun _ => pure receiver) = out) :=
  Proofs.Languages.Starlark.Frontend.Module.dictionaryDisplay_agrees
    span entries lowered lowering context codes before after resolved program available admitted state out

/-- Subscript lowering and lexical resolution compose with the exact
operational outcome in any expression position. -/
theorem index_agrees (span : Span) (receiver subscript : CallOperand)
    (target key : LoweredOperand)
    (targetLowered : lowerOperand receiver = .ok target)
    (keyLowered : lowerOperand subscript = .ok key)
    (context : Resolve.Context) (targetCode keyCode : Functions.Lowering.Expr)
    (before targetReads keyReads : List Binding)
    (targetRead : Resolve.resolveExpr context target.expression before = .ok (targetCode, targetReads))
    (keyRead : Resolve.resolveExpr context key.expression targetReads = .ok (keyCode, keyReads))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let source := Resolve.SourceExpr.index target.expression key.expression
    let code := Functions.Lowering.Expr.index targetCode keyCode
    lowerOperand (.index span receiver subscript) = .ok ⟨source, target.applications ++ key.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (code, keyReads) ∧
      (Functions.ExecExpr program available state code out ↔
        (Lists.Outcome.resume (denoteExpr program available targetCode state) fun target next =>
          Lists.Outcome.resume (denoteExpr program available keyCode next) (Lists.readIndex target)) = out) := by
  refine ⟨by simp [lowerOperand_index, targetLowered, keyLowered, bind, Except.bind, pure, Except.pure],
    by simp [Resolve.resolveExpr, bind, StateT.bind, Except.bind, targetRead, keyRead, pure, StateT.pure, Except.pure],
    execExpr_index_iff_denoteExpr _ _ _ _ _ _⟩

/-- Comparison and membership each lower and resolve two ordered operands,
then agree on the exact operational and denotational outcome. -/
theorem compare_agrees (span : Span) (op : Lists.ComparisonOp) (left right : CallOperand)
    (lhs rhs : LoweredOperand)
    (leftLowered : lowerOperand left = .ok lhs)
    (rightLowered : lowerOperand right = .ok rhs)
    (context : Resolve.Context) (leftCode rightCode : Functions.Lowering.Expr)
    (before leftReads rightReads : List Binding)
    (leftRead : Resolve.resolveExpr context lhs.expression before = .ok (leftCode, leftReads))
    (rightRead : Resolve.resolveExpr context rhs.expression leftReads = .ok (rightCode, rightReads))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let source := Resolve.SourceExpr.compare op lhs.expression rhs.expression
    let code := Functions.Lowering.Expr.compare op leftCode rightCode
    lowerOperand (.compare span op left right) = .ok ⟨source, lhs.applications ++ rhs.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (code, rightReads) ∧
      (Functions.ExecExpr program available state code out ↔
        (Lists.Outcome.resume (denoteExpr program available leftCode state) fun lhs next =>
          Lists.Outcome.resume (denoteExpr program available rightCode next) (Lists.Comparison.apply op lhs)) = out) := by
  refine ⟨by simp [lowerOperand_compare, leftLowered, rightLowered, bind, Except.bind, pure, Except.pure],
    by simp [Resolve.resolveExpr, bind, StateT.bind, Except.bind, leftRead, rightRead, pure, StateT.pure, Except.pure],
    execExpr_compare_iff_denoteExpr _ _ _ _ _ _ _⟩

/-- Negation resolves to one truth test with intrinsic Boolean alternatives. -/
theorem negate_elaborates (span : Span) (operand : CallOperand) (lowered : LoweredOperand)
    (lowering : lowerOperand operand = .ok lowered)
    (context : Resolve.Context) (code : Functions.Lowering.Expr) (before after : List Binding)
    (resolved : Resolve.resolveExpr context lowered.expression before = .ok (code, after)) :
    lowerOperand (.negate span operand) = .ok ⟨.negate lowered.expression, lowered.applications⟩ ∧
      Resolve.resolveExpr context (.negate lowered.expression) before =
        .ok (.branch code (.atom (.scalar (.bool false))) (.atom (.scalar (.bool true))), after) := by
  constructor
  · simp [lowerOperand_negate, lowering, bind, Except.bind, pure, Except.pure]
  · simp [Resolve.resolveExpr, bind, StateT.bind, Except.bind, resolved, pure, StateT.pure, Except.pure]

/-- The normalized operator retains the ordered operands and their nested
applications. Evaluation gives the first error or the scalar result in the reached state. -/
theorem scalarOp_agrees (span : Span) (op : Lists.ScalarOp) (operands : List CallOperand)
    (lowered : List LoweredOperand) (lowering : operands.mapM lowerOperand = .ok lowered)
    (context : Resolve.Context) (codes : List Functions.Lowering.Expr) (before after : List Binding)
    (resolved : ((lowered.map LoweredOperand.expression).mapM (Resolve.resolveExpr context)) before =
      .ok (codes, after))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let source := Resolve.SourceExpr.scalarOp op (lowered.map LoweredOperand.expression)
    let code := Functions.Lowering.Expr.scalarOp op codes
    lowerOperand (.scalarOp span op operands) = .ok ⟨source, lowered.flatMap LoweredOperand.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (code, after) ∧
      (Functions.ExecExpr program available state code out ↔
        Lists.Outcome.resume ((codes.mapM (denoteExpr program available)) state) op.apply = out) := by
  refine ⟨by simp [lowerOperand_scalarOp, lowering, bind, Except.bind, pure, Except.pure], ?_,
    execExpr_scalarOp_iff_denoteExpr _ _ _ _ _ _⟩
  simp [Resolve.resolveExpr_scalarOp, bind, StateT.bind, Except.bind, resolved, pure, StateT.pure, Except.pure]

/-- Slice elaboration preserves omission and threads lexical reads in
operand order. The reached outcome is the exact checked slice denotation. -/
theorem slice_agrees (span : Span) (receiver : CallOperand) (start stop stride : Option CallOperand)
    (target : LoweredOperand) (lo hi step : Option LoweredOperand)
    (targetLowered : lowerOperand receiver = .ok target)
    (startLowered : start.mapM lowerOperand = .ok lo)
    (stopLowered : stop.mapM lowerOperand = .ok hi)
    (strideLowered : stride.mapM lowerOperand = .ok step)
    (context : Resolve.Context) (targetCode : Functions.Lowering.Expr)
    (loCode hiCode stepCode : Option Functions.Lowering.Expr)
    (before targetReads loReads hiReads stepReads : List Binding)
    (targetRead : Resolve.resolveExpr context target.expression before = .ok (targetCode, targetReads))
    (startRead : ((lo.map LoweredOperand.expression).mapM (Resolve.resolveExpr context)) targetReads =
      .ok (loCode, loReads))
    (stopRead : ((hi.map LoweredOperand.expression).mapM (Resolve.resolveExpr context)) loReads =
      .ok (hiCode, hiReads))
    (strideRead : ((step.map LoweredOperand.expression).mapM (Resolve.resolveExpr context)) hiReads =
      .ok (stepCode, stepReads))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let source := Resolve.SourceExpr.slice target.expression (lo.map LoweredOperand.expression)
      (hi.map LoweredOperand.expression) (step.map LoweredOperand.expression)
    let omitted : Functions.Lowering.Expr := .atom (.scalar .none)
    let beginCode := loCode.getD omitted
    let endCode := hiCode.getD omitted
    let strideCode := stepCode.getD omitted
    let code := Functions.Lowering.Expr.slice targetCode beginCode endCode strideCode
    lowerOperand (.slice span receiver start stop stride) = .ok ⟨source, target.applications ++
      (lo.toList ++ hi.toList ++ step.toList).flatMap LoweredOperand.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (code, stepReads) ∧
      (Functions.ExecExpr program available state code out ↔
        Lists.Outcome.resume (([targetCode, beginCode, endCode, strideCode].mapM
          (denoteExpr program available)) state) Lists.readSliceOperands = out) := by
  refine ⟨by simp [lowerOperand_slice, targetLowered, startLowered, stopLowered, strideLowered,
      bind, Except.bind, pure, Except.pure],
    by simp [Resolve.resolveExpr, bind, StateT.bind, Except.bind, targetRead, startRead, stopRead, strideRead,
      pure, StateT.pure, Except.pure],
    execExpr_slice_iff_denoteExpr _ _ _ _ _ _ _ _⟩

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

/-- Indexed commands contribute no global or file-local declarations. -/
theorem moduleIndex_preserves_declarations (before after : List Modules.Resolve.Command)
    (op : Option AugmentedOp) (receiver subscript rhs : Resolve.SourceExpr) :
    let command := op.elim Modules.Resolve.Command.setIndex Modules.Resolve.Command.augmentIndex
      receiver subscript rhs
    Modules.Resolve.globalNames (before ++ command :: after) = Modules.Resolve.globalNames (before ++ after) ∧
      Modules.Resolve.fileNames (before ++ command :: after) = Modules.Resolve.fileNames (before ++ after) := by
  cases op <;> simp [Modules.Resolve.globalNames, Modules.Resolve.fileNames]

/-- After successful operand elaboration, a simple module store reaches the
same exact outcome as its RHS-first denotation, before publication. -/
theorem setModuleIndex_agrees (span : Span) (receiver subscript value : CallOperand)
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
    (host : Modules.Catalog) (state : Lists.State) (out : Modules.Result Unit) :
    let command := Modules.Resolve.Command.setIndex target.expression key.expression rhs.expression
    let code := Modules.Command.exec (.setIndexExpr targetCode keyCode rhsCode)
    let eval := denoteExpr program (List.range program.size)
    lowerCommand ⟨span, .setIndex receiver subscript value⟩ =
        .ok (some ⟨span, command, target.applications ++ key.applications ++ rhs.applications⟩) ∧
      Modules.Resolve.elaborateCommand block command program = .ok (code, program) ∧
      (Modules.Executes program host state code out ↔
        Modules.afterCode (Lists.Outcome.resume (eval rhsCode state) fun value next =>
          Lists.Outcome.resume (eval targetCode next) fun target next =>
            Lists.Outcome.resume (eval keyCode next) fun index next =>
              Lists.Outcome.resume (Lists.writeIndex target index value next) fun () => pure .next) = out) := by
  refine ⟨by simp [lowerCommand_setIndex, rhsLowered, targetLowered, keyLowered, bind, Except.bind, pure, Except.pure],
    Modules.Resolve.elaborateCommand_setIndex _ _ _ _ _ _ _ _ _ _ _ rhsRead targetRead keyRead, ?_⟩
  rw [Modules.executes_iff_runCommand]
  simp only [Modules.runCommand, Modules.TopCode.body, Functions.run, Functions.denoteBody, denoteExpr]

/-- Augmented module stores save the reached target and old value before the
RHS and pass the operation's exact state to write-back. -/
theorem augmentModuleIndex_agrees (span : Span) (op : AugmentedOp) (receiver subscript value : CallOperand)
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
    (host : Modules.Catalog) (state : Lists.State) (out : Modules.Result Unit) :
    let command := Modules.Resolve.Command.augmentIndex op target.expression key.expression rhs.expression
    let code := Modules.Command.exec (.augmentIndexExpr op targetCode keyCode rhsCode)
    let eval := denoteExpr program (List.range program.size)
    lowerCommand ⟨span, .augmentIndex op receiver subscript value⟩ =
        .ok (some ⟨span, command, target.applications ++ key.applications ++ rhs.applications⟩) ∧
      Modules.Resolve.elaborateCommand block command program = .ok (code, program) ∧
      (Modules.Executes program host state code out ↔
        Modules.afterCode (Lists.Outcome.resume (eval targetCode state) fun target next =>
          Lists.Outcome.resume (eval keyCode next) fun index next =>
            Lists.Outcome.resume (Lists.readIndex target index next) fun previous next =>
              Lists.Outcome.resume (eval rhsCode next) fun value next =>
                Lists.Outcome.resume (Functions.applyAugmented op previous value next) fun result next =>
                  Lists.Outcome.resume (Lists.writeIndex target index result next) fun () => pure .next) = out) := by
  refine ⟨by simp [lowerCommand_augmentIndex, targetLowered, keyLowered, rhsLowered, bind, Except.bind, pure, Except.pure],
    Modules.Resolve.elaborateCommand_augmentIndex _ _ _ _ _ _ _ _ _ _ _ _ targetRead keyRead rhsRead, ?_⟩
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

/-- Each indexed augmented operation uses one receiver and raw index
across the old-value read and the write-back. -/
theorem augmentIndex_agrees (span : Span) (op : AugmentedOp) (receiver subscript value : CallOperand)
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
    let statement := Modules.Resolve.Statement.augmentIndex op target.expression key.expression rhs.expression
    let code := Functions.Body.augmentIndexExpr op targetCode keyCode rhsCode
    lowerBodyStmt span (.augmentIndex op receiver subscript value) =
        .ok ⟨statement, target.applications ++ key.applications ++ rhs.applications⟩ ∧
      statement.localNames = .ok [] ∧
      Modules.Resolve.compileBody block statement program =
        .ok (⟨code, targetReads ++ keyReads ++ rhsReads⟩, program) ∧
      (Functions.Exec program available state code out ↔
        (Lists.Outcome.resume (denoteExpr program available targetCode state) fun target next =>
          Lists.Outcome.resume (denoteExpr program available keyCode next) fun index next =>
            Lists.Outcome.resume (Lists.readIndex target index next) fun previous next =>
              Lists.Outcome.resume (denoteExpr program available rhsCode next) fun value next =>
                Lists.Outcome.resume (Functions.applyIndexedAugment op previous value next) fun result next =>
                  Lists.Outcome.resume (Lists.writeIndex target index result next) fun () => pure .next) = out) := by
  refine ⟨?_, rfl, Modules.Resolve.compileBody_augmentIndex _ _ _ _ _ _ _ _ _ _ _ _ targetRead keyRead rhsRead,
    exec_augmentIndexExpr_iff_denoteExpr _ _ _ _ _ _ _ _⟩
  simp [lowerBodyStmt_augmentIndex, targetLowered, keyLowered, rhsLowered, bind, Except.bind, pure, Except.pure]

abbrev addIndex_agrees (span : Span) := augmentIndex_agrees span .add

/-- The name is a local declaration. Its old slot is read before the RHS,
and the write uses the exact state reached by the operation. -/
theorem augmentName_agrees (span : Span) (op : AugmentedOp) (name : String) (value : CallOperand)
    (rhs : LoweredOperand) (lowered : lowerOperand value = .ok rhs)
    (block : Modules.Resolve.BlockContext) (program : Functions.Program)
    (resolved : Functions.Lowering.Expr) (reads : List Binding)
    (rhsRead : Resolve.resolveTracked block.reads rhs.expression = .ok (resolved, reads))
    (available : List Functions.DeclarationId) (state : Lists.State)
    (out : Lists.Outcome Lists.Iteration.Flow) :
    let statement := Modules.Resolve.Statement.augmentName op name rhs.expression
    let slot := Modules.fileSlot name
    let code := Functions.Body.augmentNameExpr op slot resolved
    lowerBodyStmt span (.augmentName op name value) = .ok ⟨statement, rhs.applications⟩ ∧
      statement.localNames = .ok [name] ∧
      Modules.Resolve.compileBody block statement program = .ok (⟨code, slot :: reads⟩, program) ∧
      (Functions.Exec program available state code out ↔
        (Lists.Outcome.resume (state.read (.bound slot)) fun previous next =>
          Lists.Outcome.resume (denoteExpr program available resolved next) fun value next =>
            Lists.Outcome.resume (Functions.applyAugmented op previous value next) fun result next =>
              .ok .next (next.write slot result)) = out) := by
  refine ⟨?_, rfl, Modules.Resolve.compileBody_augmentName _ _ _ _ _ _ _ rhsRead,
    exec_augmentNameExpr_iff_denoteExpr _ _ _ _ _ _ _⟩
  simp [lowerBodyStmt_augmentName, lowered, bind, Except.bind, pure, Except.pure]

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

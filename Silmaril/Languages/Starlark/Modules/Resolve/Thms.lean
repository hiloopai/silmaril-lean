module

public import Silmaril.Languages.Starlark.Modules.Resolve.Operational.Defs
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs
import Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Eval

public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

/-- A successful elaboration has the collected globals in source order,
direct commands without scratch locals, and passes resolved validation. -/
theorem checked_of_resolve {commands : List Command} {linked : Functions.Program} {resolved : ResolvedModule}
    {profile : Functions.Lowering.Resolve.Profile}
    (h : resolve commands linked profile = .ok resolved) :
    elaborateCommands commands linked profile = .ok (resolved.source.commands, resolved.program) ∧
      resolved.source.globals = globalNames commands ∧ resolved.source.temporaryNames = [] ∧
      validateSource resolved.program resolved.source = .ok () :=
  Proofs.Languages.Starlark.Modules.Resolve.checked_of_resolve h

/-- Exact adequacy after checked elaboration, including static rejection,
runtime errors, the final state and publication. -/
theorem initializes_iff_runModule (commands : List Command) (host : Catalog)
    (caller : Lists.State) (linked : Functions.Program) (out : Result)
    (profile : Functions.Lowering.Resolve.Profile := {}) :
    InitializesWith profile commands host caller linked out ↔ runModule commands host caller linked profile = out :=
  ⟨Proofs.Languages.Starlark.Modules.Resolve.eq_runModule_of_initializes,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.Resolve.initializes_runModule commands host caller linked profile⟩

open Functions Lowering.Resolve in
/-- A branch resolves its test in the collected block and compiles both suites
in order. The test introduces no declarations. -/
theorem compileBody_plainBranch (block : BlockContext) (test : Lowering.Resolve.SourceExpr)
    (yes no : Statement) (program middle final : Program) (condition : Lowering.Expr)
    (reads : List Binding) (consequent alternative : ResolvedBody)
    (operand : resolveTracked block.reads test = .ok (condition, reads))
    (compiledYes : compileBody block yes program = .ok (consequent, middle))
    (compiledNo : compileBody block no middle = .ok (alternative, final)) :
    compileBody block (.branch test yes no) program =
      .ok (⟨.branchExpr condition consequent.code alternative.code,
        reads ++ consequent.reads ++ alternative.reads⟩, final) := by
  simp [compileBody, readExpr, operand, compiledYes, compiledNo, Except.mapError,
    bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve in
/-- A name-target loop resolves its iterable in the collected block, then
compiles the suite. The target already has a slot in the function frame. -/
theorem compileBody_plainFor (block : BlockContext) (target : String) (iterable : Lowering.Resolve.SourceExpr)
    (body : Statement) (program final : Program) (value : Lowering.Expr) (reads : List Binding)
    (suite : ResolvedBody) (operand : resolveTracked block.reads iterable = .ok (value, reads))
    (compiled : compileBody block body program = .ok (suite, final)) :
    compileBody block (.forIn target iterable body) program =
      .ok (⟨.forInExpr (fileSlot target) value suite.code, reads ++ suite.reads⟩, final) := by
  simp [compileBody, readExpr, operand, compiled, Except.mapError,
    bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve Lists.Iteration in
/-- Pattern resolution introduces owned binder occurrences, while the iterable
and suite supply all the reads. -/
theorem compileBody_patternFor (block : BlockContext) (target iterable : Lowering.Resolve.SourceExpr)
    (body : Statement) (program final : Program) (layout : LoopTarget × List String)
    (value : Lowering.Expr) (reads : List Binding) (suite : ResolvedBody)
    (checked : resolveTarget fileSlot .unsupportedLoopTarget target = .ok layout)
    (operand : resolveTracked block.reads iterable = .ok (value, reads))
    (compiled : compileBody block body program = .ok (suite, final)) :
    compileBody block (.forInTarget target iterable body) program =
      .ok (⟨.forInExpr layout.1 value suite.code, reads ++ suite.reads⟩, final) := by
  simp [compileBody, checked, readExpr, operand, compiled, Except.mapError,
    bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve Lists.Iteration in
/-- A name-pattern assignment obtains its write slots from the target
and its reads from the RHS in the collected block. -/
theorem compileBody_patternAssignment (block : BlockContext) (target rhs : Lowering.Resolve.SourceExpr)
    (program : Program) (layout : LoopTarget × List String) (value : Lowering.Expr) (reads : List Binding)
    (checked : resolveTarget fileSlot .unsupportedAssignmentTarget target = .ok layout)
    (operand : resolveTracked block.reads rhs = .ok (value, reads)) :
    compileBody block (.assignTarget target rhs) program =
      .ok (⟨.assignTargetExpr layout.1 value, reads⟩, program) := by
  simp [compileBody, checked, readExpr, operand, Except.mapError,
    bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve in
/-- Resolve the RHS, receiver and subscript in evaluation order. -/
theorem compileBody_setIndex (block : BlockContext) (receiver subscript rhs : Lowering.Resolve.SourceExpr)
    (program : Program) (target key value : Lowering.Expr) (targetReads keyReads valueReads : List Binding)
    (rhsRead : resolveTracked block.reads rhs = .ok (value, valueReads))
    (targetRead : resolveTracked block.reads receiver = .ok (target, targetReads))
    (keyRead : resolveTracked block.reads subscript = .ok (key, keyReads)) :
    compileBody block (.setIndex receiver subscript rhs) program =
      .ok (⟨.setIndexExpr target key value, valueReads ++ (targetReads ++ keyReads)⟩, program) := by
  simp [compileBody, resolveSetIndex, resolveSubscript, readExpr, rhsRead, targetRead, keyRead,
    Except.mapError, bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve in
/-- Augmentation resolves the target operands before the RHS. -/
theorem compileBody_augmentIndex (block : BlockContext) (op : AugmentedOp)
    (receiver subscript rhs : Lowering.Resolve.SourceExpr)
    (program : Program) (target key value : Lowering.Expr) (targetReads keyReads valueReads : List Binding)
    (targetRead : resolveTracked block.reads receiver = .ok (target, targetReads))
    (keyRead : resolveTracked block.reads subscript = .ok (key, keyReads))
    (rhsRead : resolveTracked block.reads rhs = .ok (value, valueReads)) :
    compileBody block (.augmentIndex op receiver subscript rhs) program =
      .ok (⟨.augmentIndexExpr op target key value, targetReads ++ keyReads ++ valueReads⟩, program) := by
  simp [compileBody, resolveAugmentIndex, resolveSubscript, readExpr, rhsRead, targetRead, keyRead,
    Except.mapError, bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

abbrev compileBody_addIndex (block : BlockContext) := compileBody_augmentIndex block .add

open Functions in
/-- A placed test and both suites resolve in the function's collected block. -/
theorem compileBody_placedBranch (block : BlockContext) (test : CompExpr) (yes no : Statement)
    (initial afterTest middle final : Program) (value : Comprehensions.Expression)
    (reads : List Binding) (consequent alternative : ResolvedBody)
    (resolved : elaborateAssignmentRhs block.reads test initial = .ok ((value, reads), afterTest))
    (compiledYes : compileBody block yes afterTest = .ok (consequent, middle))
    (compiledNo : compileBody block no middle = .ok (alternative, final)) :
    compileBody block (.branchCompExpr test yes no) initial =
      .ok (⟨Comprehensions.compileControl value.body (fun saved => .branch saved consequent.code alternative.code),
        reads ++ consequent.reads ++ alternative.reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [compileBody, bind, StateT.bind, Except.bind, resolved, compiledYes, compiledNo, pure, StateT.pure, Except.pure]

open Functions Lists.Iteration in
/-- A placed iterable resolves before compiling the suite and uses the same target layout. -/
theorem compileBody_placedFor (block : BlockContext) (target : Lowering.Resolve.SourceExpr)
    (iterable : CompExpr) (body : Statement) (initial afterIterable final : Program)
    (layout : LoopTarget × List String) (value : Comprehensions.Expression) (reads : List Binding)
    (suite : ResolvedBody) (checked : resolveTarget fileSlot .unsupportedLoopTarget target = .ok layout)
    (resolved : elaborateAssignmentRhs block.reads iterable initial = .ok ((value, reads), afterIterable))
    (compiled : compileBody block body afterIterable = .ok (suite, final)) :
    compileBody block (.forInTargetCompExpr target iterable body) initial =
      .ok (⟨Comprehensions.compileControl value.body (fun saved => .forIn layout.1 saved suite.code),
        reads ++ suite.reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [compileBody, bind, StateT.bind, Except.bind, checked, resolved, compiled, lift_ok, pure, StateT.pure, Except.pure]

open Functions in
/-- A mixed loop resolves its iterable, store operands and suite against
the same enclosing function layout. Only lexical leaves declare names. -/
theorem compileBody_mixedFor (block : BlockContext) (target : Lowering.Resolve.SourceExpr)
    (iterable : CompExpr) (body : Statement) (initial afterIterable final : Program)
    (shape : Comprehensions.AssignmentPattern Lowering.Resolve.SourceExpr) (names : List String)
    (pattern : Comprehensions.AssignmentPattern) (value : Comprehensions.Expression)
    (reads targetReads : List Binding) (suite : ResolvedBody)
    (checked : parseLoopPattern target = .ok (shape, names))
    (resolved : elaborateAssignmentRhs block.reads iterable initial = .ok ((value, reads), afterIterable))
    (stores : resolveAssignmentOperands block.reads shape = .ok (pattern, targetReads))
    (compiled : compileBody block body afterIterable = .ok (suite, final)) :
    compileBody block (.forInMixed target iterable body) initial =
      .ok (⟨Comprehensions.forInPatternCode pattern value suite.code, reads ++ targetReads ++ suite.reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [compileBody, checked, resolved, stores, compiled, bind, StateT.bind, Except.bind,
    lift_ok, pure, StateT.pure, Except.pure]

open Functions in
/-- A checked comprehension RHS supplies the function assignment body and its free reads. -/
theorem compileBody_assignCompExpr (block : BlockContext) (name : String) (rhs : CompExpr)
    (program final : Program) (value : Comprehensions.Expression) (reads : List Binding)
    (resolved : elaborateAssignmentRhs block.reads rhs program = .ok ((value, reads), final)) :
    compileBody block (.assignCompExpr name rhs) program =
      .ok (⟨value.body (fileSlot name), reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [compileBody, bind, StateT.bind, Except.bind, resolved, pure, StateT.pure, Except.pure]

open Functions in
/-- A checked comprehension RHS also supplies the direct return body. -/
theorem compileBody_retCompExpr (block : BlockContext) (rhs : CompExpr)
    (program final : Program) (value : Comprehensions.Expression) (reads : List Binding)
    (resolved : elaborateAssignmentRhs block.reads rhs program = .ok ((value, reads), final)) :
    compileBody block (.retCompExpr rhs) program =
      .ok (⟨value.returnCode Comprehensions.directStages, reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [compileBody, bind, StateT.bind, Except.bind, resolved, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve in
/-- Name augmentation reads and writes the same local slot, with the RHS
resolved in the collected lexical block. -/
theorem compileBody_augmentName (block : BlockContext) (op : AugmentedOp)
    (name : String) (rhs : Lowering.Resolve.SourceExpr) (program : Program)
    (value : Lowering.Expr) (reads : List Binding)
    (rhsRead : resolveTracked block.reads rhs = .ok (value, reads)) :
    compileBody block (.augmentName op name rhs) program =
      .ok (⟨.augmentNameExpr op (fileSlot name) value, fileSlot name :: reads⟩, program) := by
  simp [compileBody, readExpr, rhsRead, Except.mapError, bind, StateT.bind, Except.bind,
    lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve Lists.Iteration in
/-- Module pattern assignment uses global slots and the existing RHS
resolver in the collected module block. -/
theorem elaborateCommand_patternAssignment (block : BlockContext) (target rhs : Lowering.Resolve.SourceExpr)
    (program : Program) (layout : LoopTarget × List String) (value : Lowering.Expr) (reads : List Binding)
    (checked : resolveTarget globalSlot .unsupportedAssignmentTarget target = .ok layout)
    (operand : resolveTracked block.reads rhs = .ok (value, reads)) :
    elaborateCommand block (.assignTarget target rhs) program =
      .ok (.exec (.assignTargetExpr layout.1 value), program) := by
  simp [elaborateCommand, checked, readExpr, operand, Except.mapError,
    bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions in
/-- Module assignment consumes the same checked comprehension plan in a global destination. -/
theorem elaborateCommand_assignCompExpr (block : BlockContext) (name : String) (rhs : CompExpr)
    (program final : Program) (value : Comprehensions.Expression) (reads : List Binding)
    (resolved : elaborateAssignmentRhs block.reads rhs program = .ok ((value, reads), final)) :
    elaborateCommand block (.assignCompExpr name rhs) program = .ok (.exec (.assignCompExpr name value), final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [elaborateCommand, bind, StateT.bind, Except.bind, resolved, pure, StateT.pure, Except.pure]

open Functions in
/-- Both placements compile an expression statement without assigning a language name. -/
theorem elaboratesPlacedEval (block : BlockContext) (source : CompExpr)
    (initial final : Program) (value : Comprehensions.Expression) (reads : List Binding)
    (resolved : elaborateAssignmentRhs block.reads source initial = .ok ((value, reads), final)) :
    elaborateCommand block (.evalCompExpr source) initial = .ok (.exec (.evalCompExpr value), final) ∧
      compileBody block (.evalCompExpr source) initial = .ok (⟨value.evalCode Comprehensions.directStages, reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [elaborateCommand, compileBody, bind, StateT.bind, Except.bind, resolved, pure, StateT.pure, Except.pure]

open Functions Lists.Iteration in
/-- A placed RHS for a name pattern uses the existing ordered binder in either block. -/
theorem elaboratesPlacedPattern (block : BlockContext) (target : Lowering.Resolve.SourceExpr)
    (source : CompExpr) (initial final : Program) (layout : LoopTarget × List String)
    (value : Comprehensions.Expression) (reads : List Binding)
    (checked : resolveTarget (fun name => ⟨block.writes, name⟩) .unsupportedAssignmentTarget target = .ok layout)
    (resolved : elaborateAssignmentRhs block.reads source initial = .ok ((value, reads), final)) :
    elaborateCommand block (.assignTargetCompExpr target source) initial =
        .ok (.exec (.assignTargetCompExpr layout.1 value), final) ∧
      compileBody block (.assignTargetCompExpr target source) initial =
        .ok (⟨value.assignTargetCode layout.1 Comprehensions.directStages, reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [elaborateCommand, compileBody, compileCompAssignment, checked, resolved,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

open Functions in
/-- A mixed target elaborates through the existing ordered assignment plan
in both module and function code. Store reads follow the RHS in the plan. -/
theorem elaboratesMixedPattern (block : BlockContext) (target : Lowering.Resolve.SourceExpr)
    (rhs : CompExpr) (initial final : Program) (result : ResolvedPatternAssignment)
    (mixed : resolveTarget (fun name => ⟨block.writes, name⟩) .unsupportedAssignmentTarget target =
      .error .unsupportedAssignmentTarget)
    (resolved : elaboratePatternAssignment block.reads block.writes target rhs initial = .ok (result, final)) :
    elaborateCommand block (.assignTargetCompExpr target rhs) initial =
        .ok (.exec (.assignPatternCompExpr result.pattern result.rhs), final) ∧
      compileBody block (.assignTargetCompExpr target rhs) initial =
        .ok (⟨Comprehensions.assignPatternCode result.pattern result.rhs Comprehensions.directStages,
          result.rhsReads ++ result.targetReads⟩, final) := by
  simp [elaborateCommand, compileBody, compileCompAssignment, mixed, resolved,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

open Functions in
/-- Placed indexed stores elaborate their RHS, receiver and subscript in runtime order. -/
theorem elaboratesPlacedSetIndex (block : BlockContext) (receiver subscript rhs : CompExpr)
    (initial afterRhs afterReceiver final : Program) (target key value : Comprehensions.Expression)
    (rhsReads targetReads keyReads : List Binding)
    (rhsResolved : elaborateAssignmentRhs block.reads rhs initial = .ok ((value, rhsReads), afterRhs))
    (targetResolved : elaborateAssignmentRhs block.reads receiver afterRhs = .ok ((target, targetReads), afterReceiver))
    (keyResolved : elaborateAssignmentRhs block.reads subscript afterReceiver = .ok ((key, keyReads), final)) :
    elaborateCommand block (.setIndexCompExpr receiver subscript rhs) initial =
        .ok (.exec (.setIndexCompExpr target key value), final) ∧
      compileBody block (.setIndexCompExpr receiver subscript rhs) initial =
        .ok (⟨Comprehensions.setIndexCode target key value Comprehensions.directStages,
          rhsReads ++ targetReads ++ keyReads⟩, final) := by
  simp only [elaborateAssignmentRhs] at rhsResolved targetResolved keyResolved
  simp [elaborateCommand, compileBody, resolveSetIndexCompExpr, rhsResolved, targetResolved, keyResolved,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

open Functions in
/-- Placed indexed augmentation elaborates the operands in target-first order
and uses the same checked body for module commands and function statements. -/
theorem elaboratesPlacedAugmentIndex (block : BlockContext) (op : AugmentedOp)
    (receiver subscript rhs : CompExpr) (initial afterReceiver afterSubscript final : Program)
    (target key value : Comprehensions.Expression) (targetReads keyReads rhsReads : List Binding)
    (targetResolved : elaborateAssignmentRhs block.reads receiver initial = .ok ((target, targetReads), afterReceiver))
    (keyResolved : elaborateAssignmentRhs block.reads subscript afterReceiver = .ok ((key, keyReads), afterSubscript))
    (rhsResolved : elaborateAssignmentRhs block.reads rhs afterSubscript = .ok ((value, rhsReads), final)) :
    elaborateCommand block (.augmentIndexCompExpr op receiver subscript rhs) initial =
        .ok (.exec (.augmentIndexCompExpr op target key value), final) ∧
      compileBody block (.augmentIndexCompExpr op receiver subscript rhs) initial =
        .ok (⟨Comprehensions.augmentIndexCode op target key value Comprehensions.directStages,
          targetReads ++ keyReads ++ rhsReads⟩, final) := by
  simp only [elaborateAssignmentRhs] at targetResolved keyResolved rhsResolved
  simp [elaborateCommand, compileBody, resolveAugmentIndexCompExpr, targetResolved, keyResolved, rhsResolved,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

open Functions in
/-- Placed local augmentation records the old binding read before the RHS reads. -/
theorem elaboratesPlacedAugmentName (block : BlockContext) (op : AugmentedOp) (name : String)
    (rhs : CompExpr) (initial final : Program) (value : Comprehensions.Expression) (reads : List Binding)
    (resolved : elaborateAssignmentRhs block.reads rhs initial = .ok ((value, reads), final)) :
    compileBody block (.augmentNameCompExpr op name rhs) initial =
      .ok (⟨Comprehensions.augmentNameCode op (fileSlot name) value Comprehensions.directStages,
        fileSlot name :: reads⟩, final) := by
  simp only [elaborateAssignmentRhs] at resolved
  simp [compileBody, resolved, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve in
/-- Resolve the three operands with the ordinary module read environment. -/
theorem elaborateCommand_setIndex (block : BlockContext) (receiver subscript rhs : Lowering.Resolve.SourceExpr)
    (program : Program) (target key value : Lowering.Expr) (targetReads keyReads valueReads : List Binding)
    (rhsRead : resolveTracked block.reads rhs = .ok (value, valueReads))
    (targetRead : resolveTracked block.reads receiver = .ok (target, targetReads))
    (keyRead : resolveTracked block.reads subscript = .ok (key, keyReads)) :
    elaborateCommand block (.setIndex receiver subscript rhs) program =
      .ok (.exec (.setIndexExpr target key value), program) := by
  simp [elaborateCommand, resolveSetIndex, resolveSubscript, readExpr, rhsRead, targetRead, keyRead,
    Except.mapError, bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

open Functions Lowering.Resolve in
/-- Resolve the target operands before the RHS using the function-suite rule. -/
theorem elaborateCommand_augmentIndex (block : BlockContext) (op : AugmentedOp)
    (receiver subscript rhs : Lowering.Resolve.SourceExpr)
    (program : Program) (target key value : Lowering.Expr) (targetReads keyReads valueReads : List Binding)
    (targetRead : resolveTracked block.reads receiver = .ok (target, targetReads))
    (keyRead : resolveTracked block.reads subscript = .ok (key, keyReads))
    (rhsRead : resolveTracked block.reads rhs = .ok (value, valueReads)) :
    elaborateCommand block (.augmentIndex op receiver subscript rhs) program =
      .ok (.exec (.augmentIndexExpr op target key value), program) := by
  simp [elaborateCommand, resolveAugmentIndex, resolveSubscript, readExpr, rhsRead, targetRead, keyRead,
    Except.mapError, bind, StateT.bind, Except.bind, lift_ok, pure, StateT.pure, Except.pure]

end Silmaril.Languages.Starlark.Modules.Resolve

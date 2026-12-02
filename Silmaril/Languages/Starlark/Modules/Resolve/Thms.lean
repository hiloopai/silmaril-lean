module

public import Silmaril.Languages.Starlark.Modules.Resolve.Operational.Defs
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs
import Silmaril.Proofs.Languages.Starlark.Modules.Resolve.Eval

public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

/-- A successful elaboration has the collected globals in source order,
direct commands without scratch locals, and passes resolved validation. -/
theorem checked_of_resolve {commands : List Command} {linked : Functions.Program} {resolved : ResolvedModule}
    (h : resolve commands linked = .ok resolved) :
    elaborateCommands commands linked = .ok (resolved.source.commands, resolved.program) ∧
      resolved.source.globals = globalNames commands ∧ resolved.source.temporaryNames = [] ∧
      validateSource resolved.program resolved.source = .ok () :=
  Proofs.Languages.Starlark.Modules.Resolve.checked_of_resolve h

/-- Exact adequacy after checked elaboration, including static rejection,
runtime errors, the final state and publication. -/
theorem initializes_iff_runModule (commands : List Command) (host : Catalog)
    (caller : Lists.State) (linked : Functions.Program) (out : Result) :
    Initializes commands host caller linked out ↔ runModule commands host caller linked = out :=
  ⟨Proofs.Languages.Starlark.Modules.Resolve.eq_runModule_of_initializes,
    fun h => h ▸ Proofs.Languages.Starlark.Modules.Resolve.initializes_runModule commands host caller linked⟩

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

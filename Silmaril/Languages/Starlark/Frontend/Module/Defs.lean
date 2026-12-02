module

public import Silmaril.Languages.Starlark.Frontend.Defs
public import Silmaril.Languages.Starlark.Modules.Resolve.Defs

/-! # Source text to normalized Starlark modules

The adapter preserves command order and locations and uses the existing checked
module entry point for resolution, execution, and publication.
-/

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (Published)

/-- The complete application span, its callee, and its grouped operands. -/
structure ApplicationSpans where
  span : Span
  callee : Span
  operands : CallSpans

structure LocatedCommand where
  span : Span
  command : Modules.Resolve.Command
  /-- Applications in source statement order and preorder within each expression. -/
  applications : List ApplicationSpans := []

/-- The outer application of a top-level call assignment or call statement. -/
def LocatedCommand.application (command : LocatedCommand) : Option ApplicationSpans :=
  match command.command with
  | .assign _ (.list _) | .eval (.list _) | .assign _ (.tuple _) | .eval (.tuple _)
  | .assign _ (.dict _) | .eval (.dict _) | .assign _ (.index ..) | .eval (.index ..) => none
  | .assignCompExpr .. => none
  | .assign _ (.slice ..) | .eval (.slice ..) => none
  | .assign _ (.compare ..) | .eval (.compare ..) | .assign _ (.negate _) | .eval (.negate _) => none
  | .assign _ (.scalarOp ..) | .eval (.scalarOp ..) => none
  | .assignTarget _ (.call ..) => command.applications.head?
  | .assign .. | .eval .. => command.applications.head?
  | _ => none

def LocatedCommand.callSpans (command : LocatedCommand) : Option CallSpans :=
  command.application.map ApplicationSpans.operands

def LocatedCommand.nestedCalls (command : LocatedCommand) : List ApplicationSpans :=
  if command.application.isSome then command.applications.drop 1 else command.applications

structure ParsedModule where
  commands : List LocatedCommand

@[expose] def ParsedModule.toCommands (parsed : ParsedModule) : List Modules.Resolve.Command :=
  parsed.commands.map LocatedCommand.command

private def lowerExpr (span : Span) : SourceExpr →
    Except Diagnostic Functions.Lowering.Resolve.SourceExpr
  | .unary .negative (.int value) => pure (.scalar (.int (-value)))
  | .unary .positive (.int value) => pure (.scalar (.int value))
  | .unary .. | .binary .. => .error ⟨.unsupported .operator, span⟩
  | .conditional test yes no =>
    return .conditional (← lowerExpr span test) (← lowerExpr span yes) (← lowerExpr span no)
  | .logical op left right => return .logical op (← lowerExpr span left) (← lowerExpr span right)
  | .int value => pure (.scalar (.int value))
  | .float bits => pure (.scalar (.float bits))
  | .read name => pure (.scalar (.read name))

private def lowerStmt (span : Span) : SourceStmt → Except Diagnostic Modules.Resolve.Statement
  | .pass => pure .pass
  | .assign name rhs => return .assign name (← lowerExpr span rhs)
  | .eval value => return .eval (← lowerExpr span value)
  | .ret value => return .ret (← value.mapM (lowerExpr span))
  | .seq first rest => return .seq (← lowerStmt span first) (← lowerStmt span rest)
  | .branch test yes no =>
    return .branch (← lowerExpr span test) (← lowerStmt span yes) (← lowerStmt span no)

private def lowerArgument (argument : LocatedArgument) :
    Except Diagnostic Functions.Lowering.Resolve.SourceExpr := lowerExpr argument.span argument.expr

/-- Lower a scalar named group in order and retain every name. -/
def lowerNamedArguments (arguments : List LocatedNamedArgument) :
    Except Diagnostic (List (String × Functions.Lowering.Resolve.SourceExpr)) :=
  arguments.mapM fun argument => do
    return (argument.name, ← lowerArgument argument.value)

private def lowerDisplay : CollectionDisplay → Except Diagnostic Functions.Lowering.Resolve.SourceExpr
  | .sequence isTuple operands => do
    let elements ← operands.mapM lowerArgument
    return if isTuple then .tuple elements else .list elements
  | .mapping operands => do
    let entries ← lowerNamedArguments operands
    return .dict (entries.map fun (name, value) => (.string name, value))

structure LoweredOperand where
  expression : Functions.Lowering.Resolve.SourceExpr
  applications : List ApplicationSpans := []

private def lowerGroupedCall (callee : Functions.Lowering.Resolve.SourceExpr) (arguments : LocatedCallArguments)
    (lower : (operand : CallOperand) → sizeOf operand < sizeOf arguments → Except Diagnostic LoweredOperand) :
    Except Diagnostic LoweredOperand := do
  let positional ← arguments.positional.attach.mapM fun ⟨operand, member⟩ =>
    lower operand (by
      have := List.sizeOf_lt_of_mem member
      cases arguments; simp_all <;> omega)
  let named ← arguments.named.attach.mapM fun ⟨argument, member⟩ => do
    have smaller : sizeOf argument.value < sizeOf arguments := by
      have := List.sizeOf_lt_of_mem member
      cases arguments; cases argument; simp_all <;> omega
    return (argument.name, ← lower argument.value smaller)
  let star ← arguments.star.attach.mapM fun ⟨spread, member⟩ =>
    lower spread.operand (by cases arguments; cases spread; simp_all <;> omega)
  let starStar ← arguments.starStar.attach.mapM fun ⟨spread, member⟩ =>
    lower spread.operand (by cases arguments; cases spread; simp_all <;> omega)
  return ⟨.call callee (positional.map LoweredOperand.expression)
      (named.map fun (name, value) => (name, value.expression))
      (star.map LoweredOperand.expression) (starStar.map LoweredOperand.expression),
    positional.flatMap LoweredOperand.applications ++ named.flatMap (LoweredOperand.applications ∘ Prod.snd) ++
      star.toList.flatMap LoweredOperand.applications ++ starStar.toList.flatMap LoweredOperand.applications⟩

def lowerOperand : CallOperand → Except Diagnostic LoweredOperand
  | .scalar value => return { expression := ← lowerArgument value }
  | .display _ (.sequence isTuple elements) => do
    let lowered ← elements.attach.mapM fun ⟨element, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      lowerOperand element
    let values := lowered.map LoweredOperand.expression
    return ⟨if isTuple then .tuple values else .list values, lowered.flatMap LoweredOperand.applications⟩
  | .display _ (.mapping entries) => do
    let lowered ← entries.attach.mapM fun ⟨entry, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf entry.value < sizeOf entry := by cases entry; simp; omega
      return (entry.name, ← lowerOperand entry.value)
    return ⟨.dict (lowered.map fun (key, value) => (.string key, value.expression)),
      lowered.flatMap (LoweredOperand.applications ∘ Prod.snd)⟩
  | .call span callee arguments => do
    let root : ApplicationSpans := ⟨span, callee.span, LocatedCallArguments.spans arguments⟩
    let callable ← lowerOperand callee
    let lowered ← lowerGroupedCall callable.expression arguments fun operand _ => lowerOperand operand
    return { lowered with applications := root :: (callable.applications ++ lowered.applications) }
  | .logical _ op left right => do
    let left ← lowerOperand left
    let right ← lowerOperand right
    return ⟨.logical op left.expression right.expression, left.applications ++ right.applications⟩
  | .group _ body => lowerOperand body
  | .conditional _ test yes no => do
    let yes ← lowerOperand yes
    let test ← lowerOperand test
    let no ← lowerOperand no
    return ⟨.conditional test.expression yes.expression no.expression,
      yes.applications ++ test.applications ++ no.applications⟩
  | .list _ elements => do
    let lowered ← elements.attach.mapM fun ⟨element, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      lowerOperand element
    return ⟨.list (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩
  | .tuple _ elements => do
    let lowered ← elements.attach.mapM fun ⟨element, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      lowerOperand element
    return ⟨.tuple (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩
  | .string _ value => return { expression := .string value }
  | .index _ receiver subscript => do
    let receiver ← lowerOperand receiver
    let subscript ← lowerOperand subscript
    return ⟨.index receiver.expression subscript.expression, receiver.applications ++ subscript.applications⟩
  | .slice _ receiver start stop stride => do
    let receiver ← lowerOperand receiver
    let start ← start.mapM lowerOperand
    let stop ← stop.mapM lowerOperand
    let stride ← stride.mapM lowerOperand
    return ⟨.slice receiver.expression (start.map LoweredOperand.expression)
        (stop.map LoweredOperand.expression) (stride.map LoweredOperand.expression),
      receiver.applications ++ (start.toList ++ stop.toList ++ stride.toList).flatMap LoweredOperand.applications⟩
  | .compare _ op left right => do
    let lhs ← lowerOperand left
    let rhs ← lowerOperand right
    return ⟨.compare op lhs.expression rhs.expression, lhs.applications ++ rhs.applications⟩
  | .negate _ operand => do
    let value ← lowerOperand operand
    return ⟨.negate value.expression, value.applications⟩
  | .scalarOp _ op operands => do
    let lowered ← operands.attach.mapM fun operand => do
      have := List.sizeOf_lt_of_mem operand.property
      lowerOperand operand.val
    return ⟨.scalarOp op (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩
  | .dict _ entries => do
    let lowered ← entries.attach.mapM fun ⟨(key, value), member⟩ => do
      have := List.sizeOf_lt_of_mem member
      return (← lowerOperand key, ← lowerOperand value)
    return ⟨.dict (lowered.map fun (key, value) => (key.expression, value.expression)),
      lowered.flatMap fun (key, value) => key.applications ++ value.applications⟩
  | .comprehension span .. => throw ⟨.unsupported .comprehensionPosition, span⟩
termination_by operand => sizeOf operand
decreasing_by all_goals (simp_all <;> omega)

structure LoweredCall where
  expression : Functions.Lowering.Resolve.SourceExpr
  spans : CallSpans
  nestedCalls : List ApplicationSpans

/-- Project the span groups onto the normalized binder's argument shape. -/
def callShape (spans : CallSpans) : Functions.ArgumentShape :=
  Functions.Lowering.argumentShape spans.positional spans.named spans.star spans.starStar

/-- Lower the groups in source order for an already lowered callee. -/
def lowerCallWithCallee (callee : Functions.Lowering.Resolve.SourceExpr) (arguments : LocatedCallArguments) :
    Except Diagnostic LoweredCall := do
  let lowered ← lowerGroupedCall callee arguments (fun operand _ => lowerOperand operand)
  return ⟨lowered.expression, arguments.spans, lowered.applications⟩

def lowerCall (callee : String) (arguments : LocatedCallArguments) : Except Diagnostic LoweredCall :=
  lowerCallWithCallee (.scalar (.read callee)) arguments

/-- Lower the callee before the argument groups and retain their application locations. -/
theorem lowerOperand_call (span : Span) (callee : CallOperand) (arguments : LocatedCallArguments) :
    lowerOperand (.call span callee arguments) = (do
      let callable ← lowerOperand callee
      let call ← lowerCallWithCallee callable.expression arguments
      return ⟨call.expression, ⟨span, callee.span, call.spans⟩ :: (callable.applications ++ call.nestedCalls)⟩) := by
  simp only [lowerOperand.eq_4, lowerCallWithCallee, bind_assoc, pure_bind]

/-- Retain the short-circuit node and collect the operand application spans in source order. -/
theorem lowerOperand_logical (span : Span) (op : LogicalOp) (left right : CallOperand) :
    lowerOperand (.logical span op left right) = (do
      let lhs ← lowerOperand left
      let rhs ← lowerOperand right
      return ⟨.logical op lhs.expression rhs.expression, lhs.applications ++ rhs.applications⟩) :=
  lowerOperand.eq_5 span op left right

/-- Retain the normalized conditional and order its application spans by source position. -/
theorem lowerOperand_conditional (span : Span) (test yes no : CallOperand) :
    lowerOperand (.conditional span test yes no) = (do
      let consequent ← lowerOperand yes
      let condition ← lowerOperand test
      let alternative ← lowerOperand no
      return ⟨.conditional condition.expression consequent.expression alternative.expression,
        consequent.applications ++ condition.applications ++ alternative.applications⟩) :=
  lowerOperand.eq_7 span test yes no

/-- Lower the elements into the existing list node and keep their application locations in order. -/
theorem lowerOperand_list (span : Span) (elements : List CallOperand) :
    lowerOperand (.list span elements) = (do
      let lowered ← elements.mapM lowerOperand
      return ⟨.list (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩) := by
  rw [lowerOperand.eq_8]
  rw [List.mapM_subtype (g := lowerOperand) (fun _ _ => rfl), List.unattach_attach]

/-- Lower tuple elements in order and retain their application locations. -/
theorem lowerOperand_tuple (span : Span) (elements : List CallOperand) :
    lowerOperand (.tuple span elements) = (do
      let lowered ← elements.mapM lowerOperand
      return ⟨.tuple (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩) := by
  rw [lowerOperand.eq_9]
  rw [List.mapM_subtype (g := lowerOperand) (fun _ _ => rfl), List.unattach_attach]

/-- A subscript lowers both operands and retains their applications in order. -/
theorem lowerOperand_index (span : Span) (receiver subscript : CallOperand) :
    lowerOperand (.index span receiver subscript) = (do
      let receiver ← lowerOperand receiver
      let subscript ← lowerOperand subscript
      return ⟨.index receiver.expression subscript.expression, receiver.applications ++ subscript.applications⟩) :=
  lowerOperand.eq_11 span receiver subscript

/-- Lower the receiver and present bounds in source order, preserving omissions. -/
theorem lowerOperand_slice (span : Span) (receiver : CallOperand) (start stop stride : Option CallOperand) :
    lowerOperand (.slice span receiver start stop stride) = (do
      let receiver ← lowerOperand receiver
      let start ← start.mapM lowerOperand
      let stop ← stop.mapM lowerOperand
      let stride ← stride.mapM lowerOperand
      return ⟨.slice receiver.expression (start.map LoweredOperand.expression)
          (stop.map LoweredOperand.expression) (stride.map LoweredOperand.expression),
        receiver.applications ++
          (start.toList ++ stop.toList ++ stride.toList).flatMap LoweredOperand.applications⟩) :=
  lowerOperand.eq_12 span receiver start stop stride

theorem lowerOperand_compare (span : Span) (op : Lists.ComparisonOp) (left right : CallOperand) :
    lowerOperand (.compare span op left right) = (do
      let lhs ← lowerOperand left
      let rhs ← lowerOperand right
      return ⟨.compare op lhs.expression rhs.expression, lhs.applications ++ rhs.applications⟩) :=
  lowerOperand.eq_13 span op left right

theorem lowerOperand_negate (span : Span) (operand : CallOperand) :
    lowerOperand (.negate span operand) = (do
      let value ← lowerOperand operand
      return ⟨.negate value.expression, value.applications⟩) :=
  lowerOperand.eq_14 span operand

/-- Arithmetic lowering retains operand order and the locations of nested calls. -/
theorem lowerOperand_scalarOp (span : Span) (op : Lists.ScalarOp) (operands : List CallOperand) :
    lowerOperand (.scalarOp span op operands) = (do
      let lowered ← operands.mapM lowerOperand
      return ⟨.scalarOp op (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩) := by
  rw [lowerOperand.eq_15]
  rw [List.mapM_subtype (g := lowerOperand) (fun _ _ => rfl), List.unattach_attach]

/-- Lower each key before its value and retain the applications of both. -/
theorem lowerOperand_dict (span : Span) (entries : List (CallOperand × CallOperand)) :
    lowerOperand (.dict span entries) = (do
      let lowered ← entries.mapM fun (key, value) => do
        return (← lowerOperand key, ← lowerOperand value)
      return ⟨.dict (lowered.map fun (key, value) => (key.expression, value.expression)),
        lowered.flatMap fun (key, value) => key.applications ++ value.applications⟩) := by
  rw [lowerOperand.eq_16]
  rw [List.mapM_subtype (g := fun (key, value) => do
    return (← lowerOperand key, ← lowerOperand value)) (by rintro ⟨_, _⟩ _; rfl), List.unattach_attach]

/-- Normalize name-only targets without lowering any of their leaves as reads. -/
@[expose] def lowerTarget : TargetPattern → Functions.Lowering.Resolve.SourceExpr
  | .name _ name => .scalar (.read name)
  | .grouped _ target => lowerTarget target
  | .tuple _ children => .tuple (children.map lowerTarget)
  | .list _ children => .list (children.map lowerTarget)

/-- The lexical slots and leaf occurrences of a target in write order. -/
@[expose] def targetLayout (slot : String → Binding) :
    TargetPattern → Lists.Iteration.LoopTarget × List String
  | .name _ name => (.name (slot name), [name])
  | .grouped _ target => targetLayout slot target
  | .tuple _ children | .list _ children =>
    let layouts := children.map (targetLayout slot)
    (.sequence (layouts.map Prod.fst), layouts.flatMap Prod.snd)

def lowerComprehensionTail {Yield : Type} (yielded : Yield) :
    List (ComprehensionClause CallOperand) →
      Except Diagnostic (Modules.Resolve.CompTail Yield × List ApplicationSpans)
  | [] => pure (.yield yielded, [])
  | .forIn target iterable :: clauses => do
    let value ← lowerOperand iterable
    let (rest, applications) ← lowerComprehensionTail yielded clauses
    return (.forIn (lowerTarget target) value.expression rest, value.applications ++ applications)
  | .filter test :: clauses => do
    let value ← lowerOperand test
    let (rest, applications) ← lowerComprehensionTail yielded clauses
    return (.filter value.expression rest, value.applications ++ applications)

/-- Lower ordinary operands and leave the lexical block to the checked comprehension resolver. -/
def lowerComprehension (head : ComprehensionHead CallOperand) (target : TargetPattern)
    (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand)) :
    Except Diagnostic (Modules.Resolve.CompExpr × List ApplicationSpans) := do
  match head with
  | .list element =>
    let element ← lowerOperand element
    let first ← lowerOperand iterable
    let (rest, applications) ← lowerComprehensionTail element.expression clauses
    return (.list ⟨lowerTarget target, first.expression, rest⟩,
      element.applications ++ first.applications ++ applications)
  | .dict key value =>
    let key ← lowerOperand key
    let value ← lowerOperand value
    let first ← lowerOperand iterable
    let (rest, applications) ← lowerComprehensionTail (key.expression, value.expression) clauses
    return (.dict ⟨lowerTarget target, first.expression, rest⟩,
      key.applications ++ value.applications ++ first.applications ++ applications)

/-- A normalized function statement or suite and its ordered applications. -/
structure LoweredBody where
  statement : Modules.Resolve.Statement
  applications : List ApplicationSpans := []

@[expose] def LoweredBody.sequence (body : List LoweredBody) : Modules.Resolve.Statement :=
  match body.reverse with
  | [] => .pass
  | last :: preceding => preceding.foldl (fun rest first => .seq first.statement rest) last.statement

private def lowerBodyValue (plain : Functions.Lowering.Resolve.SourceExpr → Modules.Resolve.Statement)
    (comprehension : Modules.Resolve.CompExpr → Modules.Resolve.Statement) :
    CallOperand → Except Diagnostic LoweredBody
  | .comprehension _ head pattern iterable clauses => do
    let (comp, applications) ← lowerComprehension head pattern iterable clauses
    return ⟨comprehension comp, applications⟩
  | value => do
    let lowered ← lowerOperand value
    return ⟨plain lowered.expression, lowered.applications⟩

def lowerBodyStmt (span : Span) (source : FunctionStmt) : Except Diagnostic LoweredBody := do
  match source with
  | .scalar stmt => return { statement := ← lowerStmt span stmt }
  | .returnCall value =>
    lowerBodyValue (fun expr => .ret (some expr)) .retCompExpr value
  | .assignCall target value =>
    lowerBodyValue (.assign target) (.assignCompExpr target) value
  | .evalCall value =>
    let call ← lowerOperand value
    return ⟨.eval call.expression, call.applications⟩
  | .branch test yes no =>
    let test ← lowerOperand test
    let yes ← yes.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    let no ← no.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    return ⟨.branch test.expression (LoweredBody.sequence yes) (LoweredBody.sequence no),
      test.applications ++ yes.flatMap LoweredBody.applications ++ no.flatMap LoweredBody.applications⟩
  | .forIn target iterable body =>
    let iterable ← lowerOperand iterable
    let body ← body.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    return ⟨.forInTarget (lowerTarget target) iterable.expression (LoweredBody.sequence body),
      iterable.applications ++ body.flatMap LoweredBody.applications⟩
  | .breakLoop => return ⟨.breakLoop, []⟩
  | .continueLoop => return ⟨.continueLoop, []⟩
  | .assignTarget target value =>
    let rhs ← lowerOperand value
    return ⟨.assignTarget (lowerTarget target) rhs.expression, rhs.applications⟩
  | .setIndex receiver subscript value =>
    let rhs ← lowerOperand value
    let receiver ← lowerOperand receiver
    let subscript ← lowerOperand subscript
    return ⟨.setIndex receiver.expression subscript.expression rhs.expression,
      receiver.applications ++ subscript.applications ++ rhs.applications⟩
  | .augmentIndex op receiver subscript value =>
    let receiver ← lowerOperand receiver
    let subscript ← lowerOperand subscript
    let rhs ← lowerOperand value
    return ⟨.augmentIndex op receiver.expression subscript.expression rhs.expression,
      receiver.applications ++ subscript.applications ++ rhs.applications⟩
  | .augmentName op name value =>
    let rhs ← lowerOperand value
    return ⟨.augmentName op name rhs.expression, rhs.applications⟩
termination_by sizeOf source
decreasing_by all_goals (simp_all <;> omega)

/-- A comprehension at a lexical assignment root uses the normalized comprehension path. -/
theorem lowerBodyStmt_assignComprehension (span root : Span) (name : String)
    (head : ComprehensionHead CallOperand) (target : TargetPattern)
    (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand)) :
    lowerBodyStmt span (.assignCall name (.comprehension root head target iterable clauses)) = (do
      let (comp, applications) ← lowerComprehension head target iterable clauses
      return ⟨.assignCompExpr name comp, applications⟩) := by
  rw [lowerBodyStmt.eq_3, lowerBodyValue]

/-- A comprehension at a return root uses the normalized comprehension path. -/
theorem lowerBodyStmt_returnComprehension (span root : Span)
    (head : ComprehensionHead CallOperand) (target : TargetPattern)
    (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand)) :
    lowerBodyStmt span (.returnCall (.comprehension root head target iterable clauses)) = (do
      let (comp, applications) ← lowerComprehension head target iterable clauses
      return ⟨.retCompExpr comp, applications⟩) := by
  rw [lowerBodyStmt.eq_2, lowerBodyValue]

/-- Normalize augmented indexed assignment with one copy of each operand. -/
theorem lowerBodyStmt_augmentIndex (span : Span) (op : AugmentedOp) (receiver subscript value : CallOperand) :
    lowerBodyStmt span (.augmentIndex op receiver subscript value) = (do
      let receiver ← lowerOperand receiver
      let subscript ← lowerOperand subscript
      let rhs ← lowerOperand value
      return ⟨.augmentIndex op receiver.expression subscript.expression rhs.expression,
        receiver.applications ++ subscript.applications ++ rhs.applications⟩) := by
  rw [lowerBodyStmt.eq_11]

abbrev lowerBodyStmt_addIndex (span : Span) := lowerBodyStmt_augmentIndex span .add

theorem lowerBodyStmt_augmentName (span : Span) (op : AugmentedOp) (name : String) (value : CallOperand) :
    lowerBodyStmt span (.augmentName op name value) = (do
      let rhs ← lowerOperand value
      return ⟨.augmentName op name rhs.expression, rhs.applications⟩) := by
  rw [lowerBodyStmt.eq_12]

/-- Preserve source-order locations and normalize the three store operands. -/
theorem lowerBodyStmt_setIndex (span : Span) (receiver subscript value : CallOperand) :
    lowerBodyStmt span (.setIndex receiver subscript value) = (do
      let rhs ← lowerOperand value
      let receiver ← lowerOperand receiver
      let subscript ← lowerOperand subscript
      return ⟨.setIndex receiver.expression subscript.expression rhs.expression,
        receiver.applications ++ subscript.applications ++ rhs.applications⟩) := by
  rw [lowerBodyStmt.eq_10]

/-- Pattern assignment lowers its single RHS and retains its applications. -/
theorem lowerBodyStmt_assignTarget (span : Span) (target : TargetPattern) (value : CallOperand) :
    lowerBodyStmt span (.assignTarget target value) = (do
      let rhs ← lowerOperand value
      return ⟨.assignTarget (lowerTarget target) rhs.expression, rhs.applications⟩) := by
  rw [lowerBodyStmt.eq_9]

/-- Lower the iterable before the suite and retain the order of their applications. -/
theorem lowerBodyStmt_forIn (span : Span) (target : TargetPattern) (iterable : CallOperand)
    (body : List (LocatedStmt FunctionStmt)) :
    lowerBodyStmt span (.forIn target iterable body) = (do
      let operand ← lowerOperand iterable
      let suite ← body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
      return ⟨.forInTarget (lowerTarget target) operand.expression (LoweredBody.sequence suite),
        operand.applications ++ suite.flatMap LoweredBody.applications⟩) := by
  rw [lowerBodyStmt.eq_6]
  rw [List.mapM_subtype (g := fun stmt => lowerBodyStmt stmt.span stmt.stmt) (fun _ _ => rfl),
    List.unattach_attach]

private def lowerParameter (parameter : LocatedParameter) :
    Except Diagnostic (Modules.Resolve.SourceParameter × List ApplicationSpans) := do
  let defaultValue ← parameter.defaultValue.mapM lowerOperand
  return (⟨parameter.name, defaultValue.map (Modules.Resolve.CompExpr.plain ∘ LoweredOperand.expression)⟩,
    defaultValue.toList.flatMap LoweredOperand.applications)

private def lowerFunction (fn : LocatedFunction FunctionStmt) :
    Except Diagnostic (Modules.Resolve.Command × List ApplicationSpans) := do
  let positional ← fn.parameters.mapM lowerParameter
  let keywordOnly ← (fn.keywordOnly.map LocatedKeywordOnly.parameters |>.getD []).mapM lowerParameter
  let varargs := (fn.keywordOnly.bind LocatedKeywordOnly.collector).map LocatedPositionalCollector.name
  let kwargs := fn.kwargs.map LocatedKeywordCollector.name
  let body ← fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
  return (.define fn.name
      { positional := positional.map Prod.fst, keywordOnly := keywordOnly.map Prod.fst, varargs, kwargs }
      (LoweredBody.sequence body),
    (positional ++ keywordOnly).flatMap Prod.snd ++ body.flatMap LoweredBody.applications)

/-- Lower a located file command, erasing empty statements. -/
def lowerCommand (source : LocatedFileCommand) :
    Except Diagnostic (Option LocatedCommand) := do
  let located (command : Modules.Resolve.Command) : Option LocatedCommand :=
    some { span := source.span, command }
  match source.command with
  | .simple .pass => return none
  | .simple (.assign name rhs) => return located (.assign name (← lowerExpr source.span rhs))
  | .simple (.eval value) => return located (.eval (← lowerExpr source.span value))
  | .simple _ => .error ⟨.unsupported .compoundStatement, source.span⟩
  | .define fn =>
    let (command, applications) ← lowerFunction fn
    return some ⟨source.span, command, applications⟩
  | .assignDisplay target display => return located (.assign target (← lowerDisplay display))
  | .assignCall target value =>
    match value with
    | .comprehension _ head pattern iterable clauses =>
      let (comp, applications) ← lowerComprehension head pattern iterable clauses
      return some ⟨source.span, .assignCompExpr target comp, applications⟩
    | _ =>
      let call ← lowerOperand value
      return some ⟨source.span, .assign target call.expression, call.applications⟩
  | .evalCall value =>
    let call ← lowerOperand value
    return some ⟨source.span, .eval call.expression, call.applications⟩
  | .load label imports =>
    return located (.load label.text (imports.map fun item => ⟨item.exported.text, item.localName.text⟩))
  | .assignTarget target value =>
    let rhs ← lowerOperand value
    return some ⟨source.span, .assignTarget (lowerTarget target) rhs.expression, rhs.applications⟩
  | .setIndex receiver subscript value =>
    let rhs ← lowerOperand value
    let receiver ← lowerOperand receiver
    let subscript ← lowerOperand subscript
    return some ⟨source.span, .setIndex receiver.expression subscript.expression rhs.expression,
      receiver.applications ++ subscript.applications ++ rhs.applications⟩
  | .augmentIndex op receiver subscript value =>
    let receiver ← lowerOperand receiver
    let subscript ← lowerOperand subscript
    let rhs ← lowerOperand value
    return some ⟨source.span, .augmentIndex op receiver.expression subscript.expression rhs.expression,
      receiver.applications ++ subscript.applications ++ rhs.applications⟩

/-- A comprehension at a module assignment root uses the checked comprehension command. -/
theorem lowerCommand_assignComprehension (span root : Span) (name : String)
    (head : ComprehensionHead CallOperand) (target : TargetPattern)
    (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand)) :
    lowerCommand ⟨span, .assignCall name (.comprehension root head target iterable clauses)⟩ = (do
      let (comp, applications) ← lowerComprehension head target iterable clauses
      return some ⟨span, .assignCompExpr name comp, applications⟩) := by
  rw [lowerCommand]

/-- Module pattern assignment keeps the RHS applications in order. -/
theorem lowerCommand_assignTarget (span : Span) (target : TargetPattern) (value : CallOperand) :
    lowerCommand ⟨span, .assignTarget target value⟩ = (do
      let rhs ← lowerOperand value
      return some ⟨span, .assignTarget (lowerTarget target) rhs.expression, rhs.applications⟩) := by
  rw [lowerCommand]

theorem lowerCommand_setIndex (span : Span) (receiver subscript value : CallOperand) :
    lowerCommand ⟨span, .setIndex receiver subscript value⟩ = (do
      let rhs ← lowerOperand value
      let receiver ← lowerOperand receiver
      let subscript ← lowerOperand subscript
      return some ⟨span, .setIndex receiver.expression subscript.expression rhs.expression,
        receiver.applications ++ subscript.applications ++ rhs.applications⟩) := by
  rw [lowerCommand]

theorem lowerCommand_augmentIndex (span : Span) (op : AugmentedOp) (receiver subscript value : CallOperand) :
    lowerCommand ⟨span, .augmentIndex op receiver subscript value⟩ = (do
      let receiver ← lowerOperand receiver
      let subscript ← lowerOperand subscript
      let rhs ← lowerOperand value
      return some ⟨span, .augmentIndex op receiver.expression subscript.expression rhs.expression,
        receiver.applications ++ subscript.applications ++ rhs.applications⟩) := by
  rw [lowerCommand]

private def lowerCommands (source : List LocatedFileCommand) : Except Diagnostic ParsedModule := do
  return ⟨(← source.mapM lowerCommand).filterMap id⟩

/-- Parse a file and produce the normalized module commands with their source spans. -/
def parse (source : String) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFile source)

/-- Parse and normalize original UTF-8 file bytes. -/
def parseUtf8 (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8 source)

/-- Initialize a module with an empty import catalog. Use the finite loader for load graphs. -/
@[expose] def ParsedModule.run (parsed : ParsedModule) : Modules.Resolve.Result :=
  Modules.Resolve.runModule parsed.toCommands (fun _ => none) {}

inductive IntakeError where
  | frontend (diagnostic : Diagnostic)
  | validation (error : Modules.Resolve.Error)
  deriving DecidableEq, Repr

/-- Frontend and validation failures precede the runtime result. Runtime failure
carries the existing residual state and no publication. -/
@[expose] def runUtf8 (source : ByteArray) : Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8 source).mapError .frontend
  parsed.run.mapError .validation

end Silmaril.Languages.Starlark.Frontend.Module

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
  /-- Applications in statement order and preorder within each expression.
Mixed patterns record the RHS before the target applications. -/
  applications : List ApplicationSpans := []

/-- The outer application of a top-level call assignment or call statement. -/
def LocatedCommand.application (command : LocatedCommand) : Option ApplicationSpans :=
  match command.command with
  | .assign _ (.list _) | .eval (.list _) | .assign _ (.tuple _) | .eval (.tuple _)
  | .assign _ (.dict _) | .eval (.dict _) | .assign _ (.index ..) | .eval (.index ..) => none
  | .assignCompExpr _ (.call ..) | .evalCompExpr (.call ..) => command.applications.head?
  | .assignCompExpr .. | .evalCompExpr .. => none
  | .assign _ (.slice ..) | .eval (.slice ..) => none
  | .assign _ (.compare ..) | .eval (.compare ..) | .assign _ (.negate _) | .eval (.negate _) => none
  | .assign _ (.scalarOp ..) | .eval (.scalarOp ..) => none
  | .assignTarget _ (.call ..) | .assignTargetCompExpr _ (.call ..)
  | .assignTargetCompExpr _ (.plain (.call ..)) => command.applications.head?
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
  | .lambda span .. => throw ⟨.unsupported .lambda, span⟩
  | .bytes _ payload => return { expression := .bytes payload }
termination_by operand => sizeOf operand
decreasing_by all_goals (simp_all <;> omega)

theorem lowerOperand_string (span : Span) (text : String) :
    lowerOperand (.string span text) = .ok { expression := .string text } := by
  simp only [lowerOperand]; rfl

theorem lowerOperand_bytes (span : Span) (payload : Array UInt8) :
    lowerOperand (.bytes span payload) = .ok { expression := .bytes payload } := by
  simp only [lowerOperand]; rfl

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

private def lowerNameGenerator : TargetPattern ⊕ CallOperand → Except Diagnostic TargetPattern
  | .inl target => .ok target
  | .inr target => .error ⟨.unsupported .comprehensionPosition, target.span⟩

private def lowerGenerator : TargetPattern ⊕ CallOperand →
    Except Diagnostic (Functions.Lowering.Resolve.SourceExpr × List ApplicationSpans)
  | .inl target => .ok (lowerTarget target, [])
  | .inr target => do
    let lowered ← lowerOperand target
    return (lowered.expression, lowered.applications)

def lowerComprehensionTail {Yield : Type} (yielded : Yield) :
    List (ComprehensionClause CallOperand) →
      Except Diagnostic (Modules.Resolve.CompTail Yield × List ApplicationSpans)
  | [] => pure (.yield yielded, [])
  | .forIn target iterable :: clauses => do
    let target ← lowerNameGenerator target
    let value ← lowerOperand iterable
    let (rest, applications) ← lowerComprehensionTail yielded clauses
    return (.forIn (lowerTarget target) value.expression rest, value.applications ++ applications)
  | .filter test :: clauses => do
    let value ← lowerOperand test
    let (rest, applications) ← lowerComprehensionTail yielded clauses
    return (.filter value.expression rest, value.applications ++ applications)

/-- Lower ordinary operands and leave the lexical block to the checked comprehension resolver. -/
def lowerComprehension (head : ComprehensionHead CallOperand) (target : TargetPattern ⊕ CallOperand)
    (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand)) :
    Except Diagnostic (Modules.Resolve.CompExpr × List ApplicationSpans) := do
  let target ← lowerNameGenerator target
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

abbrev LoweredPlacement :=
  (Functions.Lowering.Resolve.SourceExpr ⊕ Modules.Resolve.CompExpr) × List ApplicationSpans

def placedExpr (operand : LoweredPlacement) : Modules.Resolve.CompExpr :=
  operand.1.elim .plain id

private def placedTail {Yield : Type} (yielded : Yield) :
    List (ComprehensionClause LoweredPlacement (TargetPattern ⊕ CallOperand)) →
      Except Diagnostic (Modules.Resolve.CompTail Yield Modules.Resolve.CompExpr × List ApplicationSpans)
  | [] => pure (.yield yielded, [])
  | .forIn target iterable :: clauses => do
    let (target, calls) ← lowerGenerator target
    let (rest, applications) ← placedTail yielded clauses
    return (.forIn target (placedExpr iterable) rest, calls ++ iterable.2 ++ applications)
  | .filter test :: clauses => do
    let (rest, applications) ← placedTail yielded clauses
    return (.filter (placedExpr test) rest, test.2 ++ applications)

private def lowerLambdaParameter (parameter : LocatedParameter) :
    Except Diagnostic ((String × Option Functions.Lowering.Resolve.SourceExpr) × List ApplicationSpans) := do
  let value ← parameter.defaultValue.mapM lowerOperand
  return ((parameter.name, value.map LoweredOperand.expression), value.toList.flatMap LoweredOperand.applications)

/-- Normalize defaults as ordinary operands in positional then keyword order. -/
def lowerLambdaHeader (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (kwargs : Option LocatedKeywordCollector) : Except Diagnostic (Modules.Resolve.LambdaSignature × List ApplicationSpans) := do
  let positional ← positional.mapM lowerLambdaParameter
  let keywords ← (keywordOnly.toList.flatMap LocatedKeywordOnlyOf.parameters).mapM lowerLambdaParameter
  let header : Modules.Resolve.LambdaSignature :=
    ⟨positional.map Prod.fst, keywords.map Prod.fst,
      (keywordOnly.bind LocatedKeywordOnlyOf.collector).map LocatedPositionalCollector.name,
      kwargs.map LocatedKeywordCollector.name⟩
  return (header, (positional ++ keywords).flatMap Prod.snd)

def lowerLambdaWith (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (kwargs : Option LocatedKeywordCollector) (body : Unit → Except Diagnostic LoweredPlacement) :
    Except Diagnostic LoweredPlacement := do
  let (header, calls) ← lowerLambdaHeader positional keywordOnly kwargs
  let value ← body ()
  return (.inr (.lambda header (placedExpr value)), calls ++ value.2)

abbrev PlacedLambdaParameters := List (String × Option Modules.Resolve.CompExpr)

structure PlacedLambdaHeader where
  positional : PlacedLambdaParameters
  keywordOnly : PlacedLambdaParameters
  varargs : Option String
  kwargs : Option String
  applications : List ApplicationSpans

/-- Reuse expression placement for each default, in parameter order. The
size budget witnesses that all these operands are proper lambda subtrees. -/
def lowerPlacedLambdaHeaderWith (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (kwargs : Option LocatedKeywordCollector)
    (lower : (operand : CallOperand) → sizeOf operand < sizeOf positional + sizeOf keywordOnly →
      Except Diagnostic LoweredPlacement) : Except Diagnostic PlacedLambdaHeader := do
  let parameter (located : LocatedParameter) (smaller : sizeOf located < sizeOf positional + sizeOf keywordOnly) := do
    let value ← located.defaultValue.attach.mapM fun ⟨operand, present⟩ =>
      have : sizeOf operand < sizeOf located := by
        obtain ⟨span, name, stored, nameSpan⟩ := located
        change stored = some operand at present
        subst stored
        simp
        omega
      lower operand (by omega)
    return ((located.name, value.map placedExpr), value.toList.flatMap Prod.snd)
  let ps ← positional.attach.mapM fun ⟨located, member⟩ =>
    have := List.sizeOf_lt_of_mem member
    parameter located (by omega)
  let ks ← match h : keywordOnly with
    | none => pure []
    | some keys => keys.parameters.attach.mapM fun ⟨located, member⟩ => do
        have small := List.sizeOf_lt_of_mem member
        have : sizeOf keys.parameters < sizeOf keywordOnly := by
          change sizeOf (LocatedKeywordOnlyOf.parameters keys) < _
          rw [h]
          cases keys
          simp
          omega
        parameter located (by omega)
  return ⟨ps.map Prod.fst, ks.map Prod.fst,
    (keywordOnly.bind LocatedKeywordOnlyOf.collector).map LocatedPositionalCollector.name,
    kwargs.map LocatedKeywordCollector.name, (ps ++ ks).flatMap Prod.snd⟩

def PlacedLambdaHeader.emit (header : PlacedLambdaHeader) (body : LoweredPlacement) : LoweredPlacement :=
  (.inr (.lambdaWithDefaults header.positional header.keywordOnly header.varargs header.kwargs (placedExpr body)),
    header.applications ++ body.2)

/-- Preserve the ordinary header route when possible, including its original
errors. Only a comprehension placement refusal selects the staged path. -/
def lowerLambdaAt (ordinary : Except Diagnostic (Modules.Resolve.LambdaSignature × List ApplicationSpans))
    (staged : Unit → Except Diagnostic PlacedLambdaHeader) (body : Unit → Except Diagnostic LoweredPlacement) :
    Except Diagnostic LoweredPlacement := do
  match ordinary with
  | .ok (header, calls) =>
    let value ← body ()
    return (.inr (.lambda header (placedExpr value)), calls ++ value.2)
  | .error error =>
    if error.kind = .unsupported .comprehensionPosition then
      let header ← staged ()
      return header.emit (← body ())
    else .error error

structure ReusedGeneratorSite where
  outer : String
  inner : String
  first : CallOperand
  second : CallOperand
  filters : List CallOperand
  parameters : List LocatedParameter
  keywordOnly : Option LocatedKeywordOnly
  kwargs : Option LocatedKeywordCollector
  body : CallOperand

private def withoutGroups : CallOperand → CallOperand
  | .group _ operand => withoutGroups operand
  | operand => operand

private def ordinaryFilters : List (ComprehensionClause CallOperand) → Option (List CallOperand)
  | [] => some []
  | .filter test :: rest => (ordinaryFilters rest).map (test :: ·)
  | .forIn .. :: _ => none

/-- Recognize only a nested list site, with name binders and a directly
yielded lambda. Unrelated comprehensions never select slot reuse. -/
def reusedGeneratorSite? (head : ComprehensionHead CallOperand) (target : TargetPattern ⊕ CallOperand)
    (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand)) : Option ReusedGeneratorSite := do
  let .list nested := head | none
  let .inl (.name _ outer) := target | none
  let [] := clauses | none
  let .comprehension _ (.list yield) (.inl (.name _ inner)) second innerClauses := withoutGroups nested | none
  let .lambda _ parameters keywordOnly kwargs body := withoutGroups yield | none
  let filters ← ordinaryFilters innerClauses
  return ⟨outer, inner, iterable, second, filters, parameters, keywordOnly, kwargs, body⟩

/-- Normalize the head and clauses in source order, leaving execution order
to the ordinary staged loops. No staged defaults or bodies in the yielded lambda. -/
def lowerReusedGenerator (site : ReusedGeneratorSite) : Except Diagnostic LoweredPlacement := do
  let (header, headerCalls) ← lowerLambdaHeader site.parameters site.keywordOnly site.kwargs
  let body ← lowerOperand site.body
  let second ← lowerOperand site.second
  let filters ← site.filters.mapM lowerOperand
  let first ← lowerOperand site.first
  return (.inr (.reusedGenerator ⟨site.outer, site.inner, first.expression, second.expression,
    filters.map LoweredOperand.expression, header, body.expression⟩),
    headerCalls ++ body.applications ++ second.applications ++ filters.flatMap LoweredOperand.applications ++ first.applications)

/-- The shape gate supplies the two name binders, and this rule records the
ordered successful lowering of its independent operand positions. -/
inductive NormalizesReusedGenerator (site : ReusedGeneratorSite) : LoweredPlacement → Prop where
  | emit {header headerCalls body second filters first} :
      lowerLambdaHeader site.parameters site.keywordOnly site.kwargs = .ok (header, headerCalls) →
      lowerOperand site.body = .ok body → lowerOperand site.second = .ok second →
      site.filters.mapM lowerOperand = .ok filters → lowerOperand site.first = .ok first →
      NormalizesReusedGenerator site (.inr (.reusedGenerator ⟨site.outer, site.inner, first.expression,
        second.expression, filters.map LoweredOperand.expression, header, body.expression⟩),
        headerCalls ++ body.applications ++ second.applications ++ filters.flatMap LoweredOperand.applications ++ first.applications)

/-- Lambda bodies can stage comprehensions. Other closure literals in their
bound regions stay outside the profile unless the nested reused site above
recognizes them. -/
inductive PlacementMode where
  | moduleExpr
  | moduleGenerator
  | lambdaBody
  | lambdaGenerator
  deriving DecidableEq

def PlacementMode.inGenerator : PlacementMode → PlacementMode
  | .moduleExpr | .moduleGenerator => .moduleGenerator
  | .lambdaBody | .lambdaGenerator => .lambdaGenerator

/-- Preserve ordinary sibling subtrees; use checked placement for operands
that contain a comprehension or lambda. -/
def lowerPlacementWith (mode : PlacementMode) : CallOperand → Except Diagnostic LoweredPlacement
  | .group _ body => lowerPlacementWith mode body
  | .lambda span parameters keywordOnly kwargs body =>
    if mode = .lambdaGenerator then .error ⟨.unsupported .lambda, span⟩
    else if mode = .moduleGenerator then
      lowerLambdaWith parameters keywordOnly kwargs (fun () => lowerPlacementWith .lambdaBody body)
    else lowerLambdaAt (lowerLambdaHeader parameters keywordOnly kwargs)
      (fun () => lowerPlacedLambdaHeaderWith parameters keywordOnly kwargs fun operand _ =>
        lowerPlacementWith .lambdaGenerator operand)
      (fun () => lowerPlacementWith .lambdaBody body)
  | operand => do
    let error ← match lowerOperand operand with
      | .ok value => return (.inl value.expression, value.applications)
      | .error error => pure error
    unless error.kind == .unsupported .comprehensionPosition || error.kind == .unsupported .lambda do throw error
    match operand with
    | .comprehension _ head target iterable clauses => do
      let error ← match lowerComprehension head target iterable clauses with
        | .ok (expr, applications) => return (.inr expr, applications)
        | .error error => pure error
      if mode = .lambdaBody then
        if let some site := reusedGeneratorSite? head target iterable clauses then
          return ← lowerReusedGenerator site
      unless error.kind == .unsupported .comprehensionPosition || error.kind == .unsupported .lambda do throw error
      let head : ComprehensionHead LoweredPlacement ← match head with
        | .list element => pure (.list (← lowerPlacementWith mode.inGenerator element))
        | .dict key value => pure (.dict (← lowerPlacementWith mode.inGenerator key)
            (← lowerPlacementWith mode.inGenerator value))
      let (target, targetCalls) ← lowerGenerator target
      let first ← lowerPlacementWith mode iterable
      let clauses : List (ComprehensionClause LoweredPlacement (TargetPattern ⊕ CallOperand)) ← clauses.attach.mapM fun ⟨clause, member⟩ => do
        have smaller := List.sizeOf_lt_of_mem member
        match shape : clause with
        | .forIn target iterable =>
          have : sizeOf (ComprehensionClause.forIn target iterable) < sizeOf clauses := by
            simpa only [shape] using smaller
          return .forIn target (← lowerPlacementWith mode.inGenerator iterable)
        | .filter test =>
          have : sizeOf (ComprehensionClause.filter test) < sizeOf clauses := by
            simpa only [shape] using smaller
          return .filter (← lowerPlacementWith mode.inGenerator test)
      match head with
      | .list element =>
        let (rest, applications) ← placedTail (placedExpr element) clauses
        return (.inr (.listComprehension target (placedExpr first) rest),
          element.2 ++ targetCalls ++ first.2 ++ applications)
      | .dict key value =>
        let (rest, applications) ← placedTail (placedExpr key, placedExpr value) clauses
        return (.inr (.dictComprehension target (placedExpr first) rest),
          key.2 ++ value.2 ++ targetCalls ++ first.2 ++ applications)
    | .list _ elements | .tuple _ elements =>
      let values ← elements.attach.mapM fun ⟨element, member⟩ => do
        have := List.sizeOf_lt_of_mem member
        lowerPlacementWith mode element
      let display := match operand with
        | .tuple .. => Modules.Resolve.CompExpr.tupleDisplay
        | _ => Modules.Resolve.CompExpr.listDisplay
      return (.inr (display (values.map placedExpr)), values.flatMap Prod.snd)
    | .dict _ entries =>
      let pairs ← entries.attach.mapM fun ⟨(key, value), member⟩ => do
        have := List.sizeOf_lt_of_mem member
        return (← lowerPlacementWith mode key, ← lowerPlacementWith mode value)
      return (.inr (.dictDisplay (pairs.map fun (key, value) => (placedExpr key, placedExpr value))),
        pairs.flatMap fun (key, value) => key.2 ++ value.2)
    | .index _ receiver subscript =>
      let receiver ← lowerPlacementWith mode receiver
      let subscript ← lowerPlacementWith mode subscript
      return (.inr (.index (placedExpr receiver) (placedExpr subscript)), receiver.2 ++ subscript.2)
    | .slice _ receiver start stop stride =>
      let receiver ← lowerPlacementWith mode receiver
      let start ← start.mapM (lowerPlacementWith mode)
      let stop ← stop.mapM (lowerPlacementWith mode)
      let stride ← stride.mapM (lowerPlacementWith mode)
      return (.inr (.slice (placedExpr receiver) (start.map placedExpr) (stop.map placedExpr) (stride.map placedExpr)),
        receiver.2 ++ (start.toList ++ stop.toList ++ stride.toList).flatMap Prod.snd)
    | .logical _ op left right =>
      let lhs ← lowerPlacementWith mode left
      let rhs ← lowerPlacementWith mode right
      return (.inr (.logical op (placedExpr lhs) (placedExpr rhs)), lhs.2 ++ rhs.2)
    | .conditional _ test yes no =>
      let yes ← lowerPlacementWith mode yes
      let test ← lowerPlacementWith mode test
      let no ← lowerPlacementWith mode no
      return (.inr (.branch (placedExpr test) (placedExpr yes) (placedExpr no)), yes.2 ++ test.2 ++ no.2)
    | .call span callee arguments =>
      let root : ApplicationSpans := ⟨span, callee.span, LocatedCallArguments.spans arguments⟩
      let callable ← lowerPlacementWith mode callee
      let positional ← arguments.positional.attach.mapM fun ⟨argument, member⟩ => do
        have := List.sizeOf_lt_of_mem member
        have : sizeOf argument < sizeOf arguments := by cases arguments; simp_all <;> omega
        lowerPlacementWith mode argument
      let named ← arguments.named.attach.mapM fun ⟨argument, member⟩ => do
        have := List.sizeOf_lt_of_mem member
        have : sizeOf argument.value < sizeOf arguments := by cases arguments; cases argument; simp_all <;> omega
        return (argument.name, ← lowerPlacementWith mode argument.value)
      let star ← arguments.star.attach.mapM fun ⟨spread, member⟩ => do
        have : sizeOf spread.operand < sizeOf arguments := by cases arguments; cases spread; simp_all <;> omega
        lowerPlacementWith mode spread.operand
      let starStar ← arguments.starStar.attach.mapM fun ⟨spread, member⟩ => do
        have : sizeOf spread.operand < sizeOf arguments := by cases arguments; cases spread; simp_all <;> omega
        lowerPlacementWith mode spread.operand
      return (.inr (.call (placedExpr callable) (positional.map placedExpr)
        (named.map fun (name, argument) => (name, placedExpr argument)) (star.map placedExpr) (starStar.map placedExpr)),
        root :: (callable.2 ++ positional.flatMap Prod.snd ++ named.flatMap (·.2.2) ++
          (star.toList ++ starStar.toList).flatMap Prod.snd))
    | .scalarOp _ op operands =>
      let values ← operands.attach.mapM fun ⟨operand, member⟩ => do
        have := List.sizeOf_lt_of_mem member
        lowerPlacementWith mode operand
      return (.inr (.scalarOp op (values.map placedExpr)), values.flatMap Prod.snd)
    | .compare _ op left right =>
      let lhs ← lowerPlacementWith mode left
      let rhs ← lowerPlacementWith mode right
      return (.inr (.compare op (placedExpr lhs) (placedExpr rhs)), lhs.2 ++ rhs.2)
    | .negate _ operand =>
      let value ← lowerPlacementWith mode operand
      return (.inr (.negate (placedExpr value)), value.2)
    | _ => throw error
termination_by operand => sizeOf operand
decreasing_by all_goals (simp_all <;> omega)

abbrev lowerPlacement := lowerPlacementWith .moduleExpr

/-- The return expression admits checked comprehensions, independently of its defaults. -/
abbrev lowerLambdaBody := lowerPlacementWith .lambdaBody

/-- Default placement admits comprehensions but does not relax the existing
restrictions on nested closure literals in a staged default. -/
def lowerPlacedLambdaHeader (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (kwargs : Option LocatedKeywordCollector) : Except Diagnostic PlacedLambdaHeader :=
  lowerPlacedLambdaHeaderWith positional keywordOnly kwargs fun operand _ =>
    lowerPlacementWith .lambdaGenerator operand

inductive NormalizesLambda (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (kwargs : Option LocatedKeywordCollector) (body : CallOperand) : Except Diagnostic LoweredPlacement → Prop where
  | headerError {error} : lowerLambdaHeader positional keywordOnly kwargs = .error error →
      error.kind ≠ .unsupported .comprehensionPosition →
      NormalizesLambda positional keywordOnly kwargs body (.error error)
  | stagedHeaderError {original error} : lowerLambdaHeader positional keywordOnly kwargs = .error original →
      original.kind = .unsupported .comprehensionPosition →
      lowerPlacedLambdaHeader positional keywordOnly kwargs = .error error →
      NormalizesLambda positional keywordOnly kwargs body (.error error)
  | stagedBodyError {original header error} : lowerLambdaHeader positional keywordOnly kwargs = .error original →
      original.kind = .unsupported .comprehensionPosition →
      lowerPlacedLambdaHeader positional keywordOnly kwargs = .ok header → lowerLambdaBody body = .error error →
      NormalizesLambda positional keywordOnly kwargs body (.error error)
  | emitStaged {original header value} : lowerLambdaHeader positional keywordOnly kwargs = .error original →
      original.kind = .unsupported .comprehensionPosition →
      lowerPlacedLambdaHeader positional keywordOnly kwargs = .ok header → lowerLambdaBody body = .ok value →
      NormalizesLambda positional keywordOnly kwargs body (.ok (header.emit value))
  | bodyError {header calls error} : lowerLambdaHeader positional keywordOnly kwargs = .ok (header, calls) →
      lowerLambdaBody body = .error error → NormalizesLambda positional keywordOnly kwargs body (.error error)
  | emit {header calls value} : lowerLambdaHeader positional keywordOnly kwargs = .ok (header, calls) →
      lowerLambdaBody body = .ok value → NormalizesLambda positional keywordOnly kwargs body
        (.ok (.inr (.lambda header (placedExpr value)), calls ++ value.2))

theorem lowerPlacement_lambda (mode : PlacementMode) (span : Span) (positional : List LocatedParameter)
    (keywordOnly : Option LocatedKeywordOnly) (kwargs : Option LocatedKeywordCollector) (body : CallOperand)
    (outside : mode ≠ .lambdaGenerator) (outsideModule : mode ≠ .moduleGenerator) :
    lowerPlacementWith mode (.lambda span positional keywordOnly kwargs body) =
      lowerLambdaAt (lowerLambdaHeader positional keywordOnly kwargs)
        (fun () => lowerPlacedLambdaHeader positional keywordOnly kwargs) (fun () => lowerLambdaBody body) := by
  rw [lowerPlacementWith.eq_2]
  simp [outside, outsideModule, lowerPlacedLambdaHeader]

/-- Module comprehension regions retain the original ordinary-default
route. Giving a lambda staged defaults does not bypass generator limits. -/
theorem lowerModuleGeneratorLambda_ordinary (span : Span) (positional : List LocatedParameter)
    (keywordOnly : Option LocatedKeywordOnly) (kwargs : Option LocatedKeywordCollector) (body : CallOperand) :
    lowerPlacementWith .moduleGenerator (.lambda span positional keywordOnly kwargs body) =
      lowerLambdaWith positional keywordOnly kwargs (fun () => lowerLambdaBody body) := by
  rw [lowerPlacementWith.eq_2] <;> rfl

/-- Refuse a closure literal at its own span before entering any header or body. -/
theorem lowerGeneratorLambda_refused (span : Span) (positional : List LocatedParameter)
    (keywordOnly : Option LocatedKeywordOnly) (kwargs : Option LocatedKeywordCollector) (body : CallOperand) :
    lowerPlacementWith .lambdaGenerator (.lambda span positional keywordOnly kwargs body) =
      .error ⟨.unsupported .lambda, span⟩ := by
  rw [lowerPlacementWith.eq_2]
  simp

/-- Parentheses are transparent to expression placement. -/
theorem lowerPlacement_group (span : Span) (operand : CallOperand) :
    lowerPlacement (.group span operand) = lowerPlacement operand :=
  lowerPlacementWith.eq_1 .moduleExpr span operand

/-- Ordinary tuple values retain item order and application locations. -/
theorem lowerPlacement_bareTuple {span : Span} {items : List CallOperand} {lowered : List LoweredOperand}
    (ran : items.mapM lowerOperand = .ok lowered) :
    lowerPlacement (.tuple span items) = .ok
      (.inl (.tuple (lowered.map LoweredOperand.expression)), lowered.flatMap LoweredOperand.applications) := by
  unfold lowerPlacement
  rw [lowerPlacementWith.eq_def]
  simp only [lowerOperand_tuple, ran, bind, Except.bind, pure, Except.pure]

open Modules.Resolve in
private def finishIndexedAssignment {Assignment : Type}
    (plain : Functions.Lowering.Resolve.SourceExpr → Functions.Lowering.Resolve.SourceExpr →
      Functions.Lowering.Resolve.SourceExpr → Assignment)
    (placed : CompExpr → CompExpr → CompExpr → Assignment)
    (receiver subscript rhs : LoweredPlacement) : Assignment × List ApplicationSpans :=
  let assignment := match receiver.1, subscript.1, rhs.1 with
    | .inl receiver, .inl subscript, .inl rhs => plain receiver subscript rhs
    | _, _, _ => placed (placedExpr receiver) (placedExpr subscript) (placedExpr rhs)
  (assignment, receiver.2 ++ subscript.2 ++ rhs.2)

open Modules.Resolve in
/-- Lower an indexed store in evaluation order and retain its source-order spans. -/
def lowerIndexedAssignment {Assignment : Type}
    (plain : Functions.Lowering.Resolve.SourceExpr → Functions.Lowering.Resolve.SourceExpr →
      Functions.Lowering.Resolve.SourceExpr → Assignment)
    (placed : CompExpr → CompExpr → CompExpr → Assignment)
    (receiver subscript rhs : CallOperand) : Except Diagnostic (Assignment × List ApplicationSpans) := do
  let rhs ← lowerPlacement rhs
  let receiver ← lowerPlacement receiver
  let subscript ← lowerPlacement subscript
  return finishIndexedAssignment plain placed receiver subscript rhs

/-- Place the two plain-store operands in RHS-before-receiver order. The
application metadata stays in source order, like indexed assignment. -/
def lowerFieldAssignment (span : Span) (target : FieldStoreTarget) (rhs : CallOperand) :
    Except Diagnostic (Modules.Resolve.FieldAssignment Modules.Resolve.CompExpr × List ApplicationSpans) := do
  let value ← lowerPlacement rhs
  let receiver ← lowerPlacement target.receiver
  let site := ⟨target.field.text, span, target.dot, target.field.span, rhs.span, target.receiver.span⟩
  return (⟨site, placedExpr value, placedExpr receiver⟩, receiver.2 ++ value.2)

open Modules.Resolve in
/-- Lower augmented target operands before the RHS. -/
def lowerIndexedAugmentation {Assignment : Type}
    (plain : Functions.Lowering.Resolve.SourceExpr → Functions.Lowering.Resolve.SourceExpr →
      Functions.Lowering.Resolve.SourceExpr → Assignment)
    (placed : CompExpr → CompExpr → CompExpr → Assignment)
    (receiver subscript rhs : CallOperand) : Except Diagnostic (Assignment × List ApplicationSpans) := do
  let receiver ← lowerPlacement receiver
  let subscript ← lowerPlacement subscript
  let rhs ← lowerPlacement rhs
  return finishIndexedAssignment plain placed receiver subscript rhs

/-- A normalized function statement or suite and its ordered applications. -/
structure LoweredBody where
  statement : Modules.Resolve.Statement
  applications : List ApplicationSpans := []

@[expose] def LoweredBody.sequence (body : List LoweredBody) : Modules.Resolve.Statement :=
  match body.reverse with
  | [] => .pass
  | last :: preceding => preceding.foldl (fun rest first => .seq first.statement rest) last.statement

private def lowerBodyValue (plain : Functions.Lowering.Resolve.SourceExpr → Modules.Resolve.Statement)
    (comprehension : Modules.Resolve.CompExpr → Modules.Resolve.Statement)
    (value : CallOperand) : Except Diagnostic LoweredBody := do
  let (expression, applications) ← lowerPlacement value
  return ⟨expression.elim plain comprehension, applications⟩

/-- Lower a default through the same recursive placement as other module operands. -/
def lowerParameter (parameter : LocatedParameter) :
    Except Diagnostic (Modules.Resolve.SourceParameter × List ApplicationSpans) := do
  let defaultValue ← parameter.defaultValue.mapM lowerPlacement
  return (⟨parameter.name, defaultValue.map placedExpr⟩, defaultValue.toList.flatMap Prod.snd)

/-- An ordinary header operand retains the same lowered expression and applications. -/
theorem lowerParameter_plain (parameter : LocatedParameter) (operand : CallOperand)
    (rhs : Functions.Lowering.Resolve.SourceExpr) (applications : List ApplicationSpans)
    (present : parameter.defaultValue = some operand)
    (lowered : lowerPlacement operand = .ok (.inl rhs, applications)) :
    lowerParameter parameter = .ok (⟨parameter.name, some (.plain rhs)⟩, applications) := by
  simp [lowerParameter, present, lowered, Option.mapM, Functor.map, Except.map,
    bind, Except.bind, pure, Except.pure, placedExpr]

/-- A placed header operand retains its recursively lowered plan and applications. -/
theorem lowerParameter_placed (parameter : LocatedParameter) (operand : CallOperand)
    (rhs : Modules.Resolve.CompExpr) (applications : List ApplicationSpans)
    (present : parameter.defaultValue = some operand)
    (lowered : lowerPlacement operand = .ok (.inr rhs, applications)) :
    lowerParameter parameter = .ok (⟨parameter.name, some rhs⟩, applications) := by
  simp [lowerParameter, present, lowered, Option.mapM, Functor.map, Except.map,
    bind, Except.bind, pure, Except.pure, placedExpr]

/-- Normalize positional defaults before keyword-only defaults, retaining header spans. -/
def lowerFunctionHeader (fn : LocatedFunction FunctionStmt) :
    Except Diagnostic (Modules.Resolve.SourceSignature × List ApplicationSpans) := do
  let positional ← fn.parameters.mapM lowerParameter
  let keywordOnly ← (fn.keywordOnly.map LocatedKeywordOnly.parameters |>.getD []).mapM lowerParameter
  let varargs := (fn.keywordOnly.bind LocatedKeywordOnly.collector).map LocatedPositionalCollector.name
  let kwargs := fn.kwargs.map LocatedKeywordCollector.name
  return (⟨positional.map Prod.fst, keywordOnly.map Prod.fst, varargs, kwargs⟩,
    (positional ++ keywordOnly).flatMap Prod.snd)

open Modules.Resolve in
/-- Lower the RHS recursively and keep subscript leaf operands on the
ordinary expression path. Both forms use the checked mixed-pattern resolver. -/
def lowerMixedAssignment (target rhs : CallOperand) :
    Except Diagnostic (Functions.Lowering.Resolve.SourceExpr × CompExpr × List ApplicationSpans) := do
  let value ← lowerPlacement rhs
  let pattern ← lowerOperand target
  return (pattern.expression, placedExpr value, value.2 ++ pattern.applications)

def lowerBodyStmt (span : Span) (source : FunctionStmt) : Except Diagnostic LoweredBody := do
  match source with
  | .scalar stmt => return { statement := ← lowerStmt span stmt }
  | .returnCall value =>
    lowerBodyValue (fun expr => .ret (some expr)) .retCompExpr value
  | .assignCall target value =>
    lowerBodyValue (.assign target) (.assignCompExpr target) value
  | .evalCall value =>
    lowerBodyValue .eval .evalCompExpr value
  | .branch test yes no =>
    let (test, calls) ← lowerPlacement test
    let yes ← yes.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    let no ← no.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    let yesCode := LoweredBody.sequence yes
    let noCode := LoweredBody.sequence no
    return ⟨test.elim (fun expr => .branch expr yesCode noCode) (fun expr => .branchCompExpr expr yesCode noCode),
      calls ++ yes.flatMap LoweredBody.applications ++ no.flatMap LoweredBody.applications⟩
  | .forIn target iterable body =>
    let (iterable, calls) ← lowerPlacement iterable
    let body ← body.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    let pattern := lowerTarget target
    let code := LoweredBody.sequence body
    return ⟨iterable.elim (fun expr => .forInTarget pattern expr code) (fun expr => .forInTargetCompExpr pattern expr code),
      calls ++ body.flatMap LoweredBody.applications⟩
  | .breakLoop => return ⟨.breakLoop, []⟩
  | .continueLoop => return ⟨.continueLoop, []⟩
  | .assignTarget target value =>
    lowerBodyValue (.assignTarget (lowerTarget target)) (.assignTargetCompExpr (lowerTarget target)) value
  | .assignMixedTarget target value =>
    let (pattern, rhs, calls) ← lowerMixedAssignment target value
    return ⟨.assignTargetCompExpr pattern rhs, calls⟩
  | .setIndex receiver subscript value =>
    let (statement, calls) ← lowerIndexedAssignment .setIndex .setIndexCompExpr receiver subscript value
    return ⟨statement, calls⟩
  | .augmentIndex op receiver subscript value =>
    let (statement, calls) ← lowerIndexedAugmentation (.augmentIndex op) (.augmentIndexCompExpr op)
      receiver subscript value
    return ⟨statement, calls⟩
  | .augmentName op name value =>
    lowerBodyValue (.augmentName op name) (.augmentNameCompExpr op name) value
  | .forInMixed target iterable body =>
    let operand ← lowerPlacement iterable
    let pattern ← lowerOperand target
    let suite ← body.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      lowerBodyStmt stmt.span stmt.stmt
    return ⟨.forInMixed pattern.expression (operand.1.elim .plain id) (LoweredBody.sequence suite),
      operand.2 ++ pattern.applications ++ suite.flatMap LoweredBody.applications⟩
  | .define fn =>
    let (signature, applications) ← lowerFunctionHeader fn
    let suite ← fn.body.attach.mapM fun ⟨stmt, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      have : sizeOf stmt.stmt ≤ sizeOf stmt := by cases stmt; simp
      have : sizeOf fn.body < sizeOf (FunctionStmt.define fn) := by cases fn; simp; omega
      lowerBodyStmt stmt.span stmt.stmt
    return ⟨.define fn.name signature (LoweredBody.sequence suite),
      applications ++ suite.flatMap LoweredBody.applications⟩
  | .setField target rhs => do
    let (assignment, calls) ← lowerFieldAssignment span target rhs
    return ⟨.setField assignment, calls⟩
termination_by sizeOf source
decreasing_by all_goals (simp_all <;> omega)

theorem lowerBodyStmt_branch_eq (span : Span) (test : CallOperand) (yes no : List (LocatedStmt FunctionStmt)) :
    lowerBodyStmt span (.branch test yes no) = (do
      let (operand, calls) ← lowerPlacement test
      let yes ← yes.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
      let no ← no.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
      let y := LoweredBody.sequence yes
      let n := LoweredBody.sequence no
      return ⟨operand.elim (fun expr => .branch expr y n) (fun expr => .branchCompExpr expr y n),
        calls ++ yes.flatMap LoweredBody.applications ++ no.flatMap LoweredBody.applications⟩) := by
  rw [lowerBodyStmt.eq_5]
  rw [List.mapM_subtype (g := fun stmt => lowerBodyStmt stmt.span stmt.stmt) (fun _ _ => rfl),
    List.unattach_attach,
    List.mapM_subtype (g := fun stmt => lowerBodyStmt stmt.span stmt.stmt) (fun _ _ => rfl), List.unattach_attach]

/-- Layout-independent normalization. Lower the test, then the true and
false statement lists. This static order does not execute either list. -/
inductive NormalizesBranch (test : CallOperand) (yes no : List (LocatedStmt FunctionStmt)) :
    Except Diagnostic LoweredBody → Prop where
  | testError {error} : lowerPlacement test = .error error → NormalizesBranch test yes no (.error error)
  | trueError {operand calls error} : lowerPlacement test = .ok (operand, calls) →
      (yes.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .error error →
      NormalizesBranch test yes no (.error error)
  | falseError {operand calls trueSuite error} : lowerPlacement test = .ok (operand, calls) →
      (yes.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .ok trueSuite →
      (no.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .error error →
      NormalizesBranch test yes no (.error error)
  | emit {operand calls trueSuite falseSuite} : lowerPlacement test = .ok (operand, calls) →
      (yes.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .ok trueSuite →
      (no.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .ok falseSuite →
      NormalizesBranch test yes no (.ok (let y := LoweredBody.sequence trueSuite
        let n := LoweredBody.sequence falseSuite
        ⟨operand.elim (fun expr => .branch expr y n) (fun expr => .branchCompExpr expr y n),
          calls ++ trueSuite.flatMap LoweredBody.applications ++ falseSuite.flatMap LoweredBody.applications⟩))

theorem lowerBodyStmt_define_eq (span : Span) (fn : LocatedFunction FunctionStmt) :
    lowerBodyStmt span (.define fn) = (do
      let (signature, applications) ← lowerFunctionHeader fn
      let suite ← fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
      return ⟨.define fn.name signature (LoweredBody.sequence suite),
        applications ++ suite.flatMap LoweredBody.applications⟩) := by
  rw [lowerBodyStmt.eq_15]
  rw [List.mapM_subtype (g := fun stmt => lowerBodyStmt stmt.span stmt.stmt) (fun _ _ => rfl),
    List.unattach_attach]

/-- The ingress judgment separates header rejection, suite rejection, and
emission of one normalized lexical definition. The child suite is not executed. -/
inductive NormalizesNestedDefinition (fn : LocatedFunction FunctionStmt) : Except Diagnostic LoweredBody → Prop where
  | headerError {error} : lowerFunctionHeader fn = .error error → NormalizesNestedDefinition fn (.error error)
  | suiteError {signature calls error} : lowerFunctionHeader fn = .ok (signature, calls) →
      (fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .error error →
      NormalizesNestedDefinition fn (.error error)
  | emit {signature calls suite} : lowerFunctionHeader fn = .ok (signature, calls) →
      (fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .ok suite →
      NormalizesNestedDefinition fn
        (.ok ⟨.define fn.name signature (LoweredBody.sequence suite), calls ++ suite.flatMap LoweredBody.applications⟩)

/-- A local assignment consumes recursive expression placement. -/
theorem lowerBodyStmt_assignPlacement (span : Span) (value : CallOperand) (name : String)
    (rhs : Modules.Resolve.CompExpr) (applications : List ApplicationSpans)
    (lowered : lowerPlacement value = .ok (.inr rhs, applications)) :
    lowerBodyStmt span (.assignCall name value) = .ok ⟨.assignCompExpr name rhs, applications⟩ := by
  rw [lowerBodyStmt.eq_3, lowerBodyValue, lowered]
  rfl

/-- A return consumes the same recursive expression placement. -/
theorem lowerBodyStmt_returnPlacement (span : Span) (value : CallOperand)
    (rhs : Modules.Resolve.CompExpr) (applications : List ApplicationSpans)
    (lowered : lowerPlacement value = .ok (.inr rhs, applications)) :
    lowerBodyStmt span (.returnCall value) = .ok ⟨.retCompExpr rhs, applications⟩ := by
  rw [lowerBodyStmt.eq_2, lowerBodyValue, lowered]
  rfl

/-- Normalize augmented indexed assignment with one copy of each operand. -/
theorem lowerBodyStmt_augmentIndex (span : Span) (op : AugmentedOp) (receiver subscript value : CallOperand) :
    lowerBodyStmt span (.augmentIndex op receiver subscript value) = (do
      let (statement, calls) ← lowerIndexedAugmentation (.augmentIndex op) (.augmentIndexCompExpr op)
        receiver subscript value
      return ⟨statement, calls⟩) := by
  rw [lowerBodyStmt.eq_12]

abbrev lowerBodyStmt_addIndex (span : Span) := lowerBodyStmt_augmentIndex span .add

theorem lowerBodyStmt_augmentName (span : Span) (op : AugmentedOp) (name : String) (value : CallOperand) :
    lowerBodyStmt span (.augmentName op name value) = (do
      let (rhs, calls) ← lowerPlacement value
      return ⟨rhs.elim (.augmentName op name) (.augmentNameCompExpr op name), calls⟩) := by
  rw [lowerBodyStmt.eq_13, lowerBodyValue]

/-- Preserve source-order locations and normalize the three store operands. -/
theorem lowerBodyStmt_setIndex (span : Span) (receiver subscript value : CallOperand) :
    lowerBodyStmt span (.setIndex receiver subscript value) = (do
      let (statement, calls) ← lowerIndexedAssignment .setIndex .setIndexCompExpr receiver subscript value
      return ⟨statement, calls⟩) := by
  rw [lowerBodyStmt.eq_11]

/-- Pattern assignment lowers its single RHS and retains its applications. -/
theorem lowerBodyStmt_assignTarget (span : Span) (target : TargetPattern) (value : CallOperand) :
    lowerBodyStmt span (.assignTarget target value) = (do
      let (rhs, calls) ← lowerPlacement value
      return ⟨rhs.elim (.assignTarget (lowerTarget target)) (.assignTargetCompExpr (lowerTarget target)), calls⟩) := by
  rw [lowerBodyStmt.eq_9, lowerBodyValue]

theorem lowerBodyStmt_eval (span : Span) (value : CallOperand) :
    lowerBodyStmt span (.evalCall value) = (do
      let (expression, calls) ← lowerPlacement value
      return ⟨expression.elim .eval .evalCompExpr, calls⟩) := by
  rw [lowerBodyStmt.eq_4, lowerBodyValue]

/-- Lower the iterable before the suite and retain the order of their applications. -/
theorem lowerBodyStmt_forIn (span : Span) (target : TargetPattern) (iterable : CallOperand)
    (body : List (LocatedStmt FunctionStmt)) :
    lowerBodyStmt span (.forIn target iterable body) = (do
      let (operand, calls) ← lowerPlacement iterable
      let suite ← body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
      let pattern := lowerTarget target
      let code := LoweredBody.sequence suite
      return ⟨operand.elim (fun expr => .forInTarget pattern expr code) (fun expr => .forInTargetCompExpr pattern expr code),
        calls ++ suite.flatMap LoweredBody.applications⟩) := by
  rw [lowerBodyStmt.eq_6]
  rw [List.mapM_subtype (g := fun stmt => lowerBodyStmt stmt.span stmt.stmt) (fun _ _ => rfl),
    List.unattach_attach]

/-- The mixed loop target uses ordinary receiver and index operands. The
iterable and the suite retain their recursive expression placement. -/
theorem lowerBodyStmt_forInMixed (span : Span) (target iterable : CallOperand)
    (body : List (LocatedStmt FunctionStmt)) :
    lowerBodyStmt span (.forInMixed target iterable body) = (do
      let operand ← lowerPlacement iterable
      let pattern ← lowerOperand target
      let suite ← body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
      return ⟨.forInMixed pattern.expression (operand.1.elim .plain id) (LoweredBody.sequence suite),
        operand.2 ++ pattern.applications ++ suite.flatMap LoweredBody.applications⟩) := by
  rw [lowerBodyStmt.eq_14]
  rw [List.mapM_subtype (g := fun stmt => lowerBodyStmt stmt.span stmt.stmt) (fun _ _ => rfl),
    List.unattach_attach]

private def lowerFunction (fn : LocatedFunction FunctionStmt) :
    Except Diagnostic (Modules.Resolve.Command × List ApplicationSpans) := do
  let (signature, applications) ← lowerFunctionHeader fn
  let body ← fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt
  return (.define fn.name signature (LoweredBody.sequence body), applications ++ body.flatMap LoweredBody.applications)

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
    let (expression, applications) ← lowerPlacement value
    return some ⟨source.span, expression.elim (.assign target) (.assignCompExpr target), applications⟩
  | .evalCall value =>
    let (expression, calls) ← lowerPlacement value
    return some ⟨source.span, expression.elim .eval .evalCompExpr, calls⟩
  | .load label imports =>
    return located (.load label.text (imports.map fun item => ⟨item.exported.text, item.localName.text⟩))
  | .assignTarget target value =>
    let (rhs, calls) ← lowerPlacement value
    return some ⟨source.span,
      rhs.elim (.assignTarget (lowerTarget target)) (.assignTargetCompExpr (lowerTarget target)), calls⟩
  | .assignMixedTarget target value =>
    let (pattern, rhs, calls) ← lowerMixedAssignment target value
    return some ⟨source.span, .assignTargetCompExpr pattern rhs, calls⟩
  | .setField target rhs => do
    let (assignment, calls) ← lowerFieldAssignment source.span target rhs
    return some ⟨source.span, .setField assignment, calls⟩
  | .setIndex receiver subscript value =>
    let (command, calls) ← lowerIndexedAssignment .setIndex .setIndexCompExpr receiver subscript value
    return some ⟨source.span, command, calls⟩
  | .augmentIndex op receiver subscript value =>
    let (command, calls) ← lowerIndexedAugmentation (.augmentIndex op) (.augmentIndexCompExpr op)
      receiver subscript value
    return some ⟨source.span, command, calls⟩

/-- Header applications precede body applications. Each default uses the
placement result associated with its source formal. -/
theorem lowerCommand_define (span : Span) (fn : LocatedFunction FunctionStmt)
    (positional keywordOnly : List (Modules.Resolve.SourceParameter × List ApplicationSpans))
    (body : List LoweredBody)
    (positionalLowered : fn.parameters.mapM lowerParameter = .ok positional)
    (keywordLowered : (fn.keywordOnly.map LocatedKeywordOnly.parameters |>.getD []).mapM lowerParameter =
      .ok keywordOnly)
    (bodyLowered : (fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) = .ok body) :
    let signature : Modules.Resolve.SourceSignature :=
      { positional := positional.map Prod.fst, keywordOnly := keywordOnly.map Prod.fst
        varargs := (fn.keywordOnly.bind LocatedKeywordOnly.collector).map LocatedPositionalCollector.name
        kwargs := fn.kwargs.map LocatedKeywordCollector.name }
    lowerCommand ⟨span, .define fn⟩ = .ok (some ⟨span, .define fn.name signature (LoweredBody.sequence body),
      (positional ++ keywordOnly).flatMap Prod.snd ++ body.flatMap LoweredBody.applications⟩) := by
  simp [lowerCommand, lowerFunction, lowerFunctionHeader, positionalLowered, keywordLowered, bodyLowered,
    bind, Except.bind, pure, Except.pure]

/-- A name assignment with a placed expression selects the checked comprehension command. -/
theorem lowerCommand_assignPlacement (span : Span) (name : String) (value : CallOperand)
    (rhs : Modules.Resolve.CompExpr) (applications : List ApplicationSpans)
    (lowered : lowerPlacement value = .ok (.inr rhs, applications)) :
    lowerCommand ⟨span, .assignCall name value⟩ = .ok (some ⟨span, .assignCompExpr name rhs, applications⟩) := by
  simp [lowerCommand, lowered, bind, Except.bind, pure, Except.pure]

/-- Module pattern assignment keeps the RHS applications in order. -/
theorem lowerCommand_assignTarget (span : Span) (target : TargetPattern) (value : CallOperand) :
    lowerCommand ⟨span, .assignTarget target value⟩ = (do
      let (rhs, calls) ← lowerPlacement value
      return some ⟨span, rhs.elim (.assignTarget (lowerTarget target)) (.assignTargetCompExpr (lowerTarget target)), calls⟩) := by
  rw [lowerCommand]

/-- Both source contexts emit the existing normalized pattern command,
with applications from the RHS before the reached target operands. -/
theorem lowerMixedAssignment_commands (span : Span) (target rhs : CallOperand)
    (pattern : Functions.Lowering.Resolve.SourceExpr) (value : Modules.Resolve.CompExpr)
    (calls : List ApplicationSpans)
    (lowered : lowerMixedAssignment target rhs = .ok (pattern, value, calls)) :
    lowerCommand ⟨span, .assignMixedTarget target rhs⟩ =
        .ok (some ⟨span, .assignTargetCompExpr pattern value, calls⟩) ∧
      lowerBodyStmt span (.assignMixedTarget target rhs) = .ok ⟨.assignTargetCompExpr pattern value, calls⟩ := by
  constructor
  · simp [lowerCommand, lowered, bind, Except.bind, pure, Except.pure]
  · simp [lowerBodyStmt.eq_10, lowered, bind, Except.bind, pure, Except.pure]

theorem lowerCommand_setIndex (span : Span) (receiver subscript value : CallOperand) :
    lowerCommand ⟨span, .setIndex receiver subscript value⟩ = (do
      let (command, calls) ← lowerIndexedAssignment .setIndex .setIndexCompExpr receiver subscript value
      return some ⟨span, command, calls⟩) := by
  rw [lowerCommand]

theorem lowerCommand_eval (span : Span) (value : CallOperand) :
    lowerCommand ⟨span, .evalCall value⟩ = (do
      let (expression, calls) ← lowerPlacement value
      return some ⟨span, expression.elim .eval .evalCompExpr, calls⟩) := by
  rw [lowerCommand]

theorem lowerCommand_augmentIndex (span : Span) (op : AugmentedOp) (receiver subscript value : CallOperand) :
    lowerCommand ⟨span, .augmentIndex op receiver subscript value⟩ = (do
      let (command, calls) ← lowerIndexedAugmentation (.augmentIndex op) (.augmentIndexCompExpr op)
        receiver subscript value
      return some ⟨span, command, calls⟩) := by
  rw [lowerCommand]

private def lowerCommands (source : List LocatedFileCommand) : Except Diagnostic ParsedModule := do
  return ⟨(← source.mapM lowerCommand).filterMap id⟩

/-- Parse a file and produce the normalized module commands with their source spans. -/
def parseWith (identifiers : IdentifierProfile) (source : String) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileWith identifiers source)

def parse (source : String) : Except Diagnostic ParsedModule := parseWith .legacy source

/-- Parse and normalize original UTF-8 file bytes. -/
def parseUtf8With (identifiers : IdentifierProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8With identifiers source)

@[expose] def parseUtf8 (source : ByteArray) : Except Diagnostic ParsedModule := parseUtf8With .legacy source

/-- Normalize the opt-in postfix grammar using the same module lowering. -/
def parseUtf8WithFields (identifiers : IdentifierProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8WithFields identifiers source)

/-- Normalize complete-file source with explicit lexical and postfix options. -/
def parseUtf8WithProfile (profile : FileProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8WithProfile profile source)

/-- Normalize opt-in plain field stores into two-operand statements. The
resolver checks both operands but cannot emit executable field-store code. -/
def parseUtf8WithFieldStores (profile : FileProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8WithFieldStores profile source)

/-- Placement of previously accepted syntax remains identical on the new intake path. -/
theorem parseUtf8WithFieldStores_retains {profile : FileProfile} {source : ByteArray}
    {commands : List LocatedFileCommand} (accepted : parseFileUtf8WithProfile profile source = .ok commands) :
    parseUtf8WithFieldStores profile source = parseUtf8WithProfile profile source := by
  simp [parseUtf8WithFieldStores, parseUtf8WithProfile, parseFileUtf8WithFieldStores_retains accepted, accepted]

theorem lowerCommand_setField (span : Span) (target : FieldStoreTarget) (value : CallOperand) :
    lowerCommand ⟨span, .setField target value⟩ = (do
      let (assignment, calls) ← lowerFieldAssignment span target value
      return some ⟨span, .setField assignment, calls⟩) := by
  simp only [lowerCommand]

theorem lowerBodyStmt_setField (span : Span) (target : FieldStoreTarget) (value : CallOperand) :
    lowerBodyStmt span (.setField target value) = (do
      let (assignment, calls) ← lowerFieldAssignment span target value
      return ⟨.setField assignment, calls⟩) := by
  rw [lowerBodyStmt.eq_16]

/-- Normalize with the directly quoted named-definition default opt-in. -/
def parseUtf8WithQuotedDefaults (profile : FileProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8WithQuotedDefaults profile source)

/-- Normalize list-display defaults through the existing named definition and
argument lowering. Does not change default evaluation. -/
def parseUtf8WithListDefaults (profile : FileProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8WithListDefaults profile source)

/-- Previously accepted normalized commands and their locations are unchanged. -/
theorem parseUtf8WithListDefaults_retains {profile : FileProfile} {source : ByteArray} {parsed : ParsedModule}
    (accepted : parseUtf8WithQuotedDefaults profile source = .ok parsed) :
    parseUtf8WithListDefaults profile source = .ok parsed := by
  cases ran : parseFileUtf8WithQuotedDefaults profile source with
  | error err => simp [parseUtf8WithQuotedDefaults, bind, Except.bind, ran] at accepted
  | ok cmds => simpa [parseUtf8WithListDefaults, parseFileUtf8WithListDefaults_retains ran,
      parseUtf8WithQuotedDefaults, ran, bind, Except.bind] using accepted

/-- Lower bare tuples in value positions through the existing tuple operand. -/
def parseUtf8WithBareTupleValues (profile : FileProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  lowerCommands (← parseFileUtf8WithBareTupleValues profile source)

theorem parseUtf8WithBareTupleValues_retains {profile : FileProfile} {source : ByteArray} {parsed : ParsedModule}
    (accepted : parseUtf8WithListDefaults profile source = .ok parsed) :
    parseUtf8WithBareTupleValues profile source = .ok parsed := by
  cases ran : parseFileUtf8WithListDefaults profile source with
  | error err => simp [parseUtf8WithListDefaults, bind, Except.bind, ran] at accepted
  | ok cmds => simpa [parseUtf8WithBareTupleValues, parseFileUtf8WithBareTupleValues_retains ran,
      parseUtf8WithListDefaults, ran, bind, Except.bind] using accepted

theorem parseUtf8_of_commands {bytes : ByteArray} {source : List LocatedFileCommand}
    {lowered : List (Option LocatedCommand)} (parsed : parseFileUtf8 bytes = .ok source)
    (normalized : source.mapM lowerCommand = .ok lowered) :
    parseUtf8 bytes = .ok ⟨lowered.filterMap id⟩ := by
  have accepted : parseFileUtf8With .legacy bytes = .ok source := parsed
  simp [parseUtf8, parseUtf8With, lowerCommands, accepted, normalized, bind, Except.bind, pure, Except.pure]

/-- Initialize a module with an empty import catalog. Use the finite loader for load graphs. -/
@[expose] def ParsedModule.run (parsed : ParsedModule)
    (profile : Functions.Lowering.Resolve.Profile := {}) :
    Modules.Resolve.Result :=
  Modules.Resolve.runModule parsed.toCommands (fun _ => none) {} (profile := profile)

inductive IntakeError where
  | frontend (diagnostic : Diagnostic)
  | validation (error : Modules.Resolve.Error)
  deriving DecidableEq, Repr

/-- Frontend and validation failures precede the runtime result. Runtime failure
carries the existing residual state and no publication. -/
@[expose] def runUtf8With (identifiers : IdentifierProfile) (source : ByteArray)
    (profile : Functions.Lowering.Resolve.Profile := {}) :
    Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8With identifiers source).mapError .frontend
  (parsed.run profile).mapError .validation

@[expose] def runUtf8 (source : ByteArray) (profile : Functions.Lowering.Resolve.Profile := {}) :
    Except IntakeError (Modules.Result Published) := runUtf8With .legacy source profile

/-- Evaluate the opt-in postfix grammar with the ordinary resolver and empty catalog. -/
@[expose] def runUtf8WithFields (identifiers : IdentifierProfile) (source : ByteArray)
    (profile : Functions.Lowering.Resolve.Profile := {}) :
    Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithFields identifiers source).mapError .frontend
  (parsed.run profile).mapError .validation

/-- Run an explicitly configured file with the unchanged resolver and empty catalog. -/
@[expose] def runUtf8WithProfile (profile : FileProfile) (source : ByteArray)
    (resolve : Functions.Lowering.Resolve.Profile := {}) :
    Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithProfile profile source).mapError .frontend
  (parsed.run resolve).mapError .validation

/-- Run with directly quoted named-definition defaults and no implicit catalog. -/
@[expose] def runUtf8WithQuotedDefaults (profile : FileProfile) (source : ByteArray)
    (resolve : Functions.Lowering.Resolve.Profile := {}) :
    Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithQuotedDefaults profile source).mapError .frontend
  (parsed.run resolve).mapError .validation

end Silmaril.Languages.Starlark.Frontend.Module

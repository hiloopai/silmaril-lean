module

public import Silmaril.Languages.Starlark.Functions.Comprehensions.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Comprehensions

/-- Comprehensions in checked returns, assignments and parameter defaults.
The existing expression grammar supplies ordinary leaves. -/
inductive Expression where
  | plain (value : Lowering.Expr)
  | list (comp : ListComp)
  | dict (comp : DictComp)
  /-- Clause operands can contain comprehensions. The element stays in the ordinary grammar. -/
  | listClauses (locals : List Binding) (target : Lists.Iteration.LoopTarget)
      (iterable : Expression) (rest : Tail Lowering.Expr Expression)
  /-- Clause operands can contain comprehensions. The key and value stay ordinary. -/
  | dictClauses (locals : List Binding) (target : Lists.Iteration.LoopTarget)
      (iterable : Expression) (rest : Tail (Lowering.Expr × Lowering.Expr) Expression)
  | listComprehension (locals : List Binding) (target : Lists.Iteration.LoopTarget)
      (iterable : Expression) (rest : Tail Expression Expression)
  | dictComprehension (locals : List Binding) (target : Lists.Iteration.LoopTarget)
      (iterable : Expression) (rest : Tail (Expression × Expression) Expression)
  | listDisplay (elements : List Expression)
  | tupleDisplay (elements : List Expression)
  | dictDisplay (entries : List (Expression × Expression))
  | index (receiver subscript : Expression)
  /-- Omitted source bounds resolve to a plain `None` operand. -/
  | slice (receiver start stop stride : Expression)
  | callPos (callee : Lowering.Expr) (arguments : List Expression)
  /-- Positional operands, then named operands, then at most one of each spread. -/
  | call (callee : Expression) (positional : List Expression)
      (keywords : List (String × Expression)) (star starStar : Option Expression)
  | branch (test yes no : Expression)
  | logical (op : LogicalOp) (left right : Expression)
  | scalarOp (op : Lists.ScalarOp) (operands : List Expression)
  | compare (op : Lists.ComparisonOp) (left right : Expression)
  | negate (operand : Expression)
  /-- Allocate a linked declaration in the defining frame at this expression site. -/
  | closure (id : DeclarationId)
  | closureWithDefaults (id : DeclarationId) (defaults : List (Binding × Expression))

/-- A visit owns its accumulator and cursor, but writes an existing slot. -/
def reusedGeneratorVisit (inner : Binding) (iterable : Lowering.Expr)
    (tail : Tail Expression Expression) : Expression :=
  .listComprehension [] (.name inner) (.plain iterable) tail

/-- Allocate both lexical slots once in the outer scope. Every visit to the
inner site writes the same owned slot. -/
def reusedGenerator (outer inner : Binding) (first second : Lowering.Expr)
    (tail : Tail Expression Expression) : Expression :=
  .listComprehension [outer, inner] (.name outer) (.plain first)
    (.yield (reusedGeneratorVisit inner second tail))

theorem sliceOperandSize {receiver start stop stride operand : Expression}
    (member : operand ∈ [receiver, start, stop, stride]) :
    sizeOf operand < sizeOf (Expression.slice receiver start stop stride) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem callOperandSize (callee : Expression) (positional : List Expression)
    (keywords : List (String × Expression)) (star starStar : Option Expression) {part : Expression}
    (member : part ∈ Lowering.argumentExprs positional keywords star starStar) :
    sizeOf part < sizeOf (.call callee positional keywords star starStar : Expression) := by
  simp only [Lowering.argumentExprs, List.mem_append] at member
  rcases member with ((pos | named) | spread) | mapping
  · have := List.sizeOf_lt_of_mem pos
    simp
    omega
  · obtain ⟨⟨name, value⟩, inKeywords, rfl⟩ := List.mem_map.mp named
    have := List.sizeOf_lt_of_mem inKeywords
    simp at this ⊢
    omega
  · obtain rfl := Option.mem_toList.mp spread
    simp
    omega
  · obtain rfl := Option.mem_toList.mp mapping
    simp
    omega

def expressionSlot : Binding := ⟨.global, "$comp-expression"⟩

def returnSaved (name : Binding) : Body := .returnExpr (.atom (readSaved name))

/-- The declaration's optional parameter reads its staged value from this binding. -/
def defaultSlot (parameter : Binding) : Binding :=
  ⟨.global, "$comp-default:" ++ parameter.name⟩

/-- The staged named definition and expression-site closure both create the
closure only after every default has reached a saved value. -/
def closureWithStages {α : Type} (target : Binding) (id : DeclarationId)
    (defaults : List α) (stage : α → Body) : Body :=
  .assignScoped target [] (defaults.foldr (fun parameter rest => .seq (stage parameter) rest)
    (.seq (.define expressionSlot id) (returnSaved expressionSlot)))

/-- Evaluate each operand into its own saved binding before the final operation.
The containing expression scope restores these bindings on both exits. -/
def stageArguments (index : Nat) (arguments : List (Binding → Body))
    (dispatch : List Lists.Expr → Body) : Body :=
  match arguments with
  | [] => dispatch []
  | argument :: rest =>
    .seq (argument (argumentSlot index))
      (stageArguments (index + 1) rest fun saved => dispatch (readSaved (argumentSlot index) :: saved))

/-- Stage the operands, then evaluate the final operation over the saved values. -/
def compileSequence (target : Binding) (finish : List Lists.Expr → Lists.Expr)
    (elements : List (Binding → Body)) : Body :=
  .assignScoped target [] (stageArguments 0 elements fun saved => .returnExpr (.atom (finish saved)))

/-- Stage the key and then the value before inserting one pair. -/
def stageDisplayEntry (key value : Binding → Body) (rest : Body) : Body :=
  .seq (key (argumentSlot 0)) (.seq (value (argumentSlot 1))
    (.seq (.insertDictEntry expressionSlot (argumentSlot 0) (argumentSlot 1)) rest))

/-- Allocate before the first pair, then validate each pair before starting the next. -/
def compileDictDisplay (target : Binding) (entries : List ((Binding → Body) × (Binding → Body))) : Body :=
  .assignScoped target [] (.seq (.assignExpr expressionSlot (.atom (.dict .noEntries)))
    (entries.foldr (fun (key, value) rest => stageDisplayEntry key value rest) (returnSaved expressionSlot)))

/-- Apply a two-operand primitive after evaluating both operands in the same scope. -/
def compilePair (target : Binding) (operation : Lists.Expr → Lists.Expr → Lists.Expr)
    (left right : Binding → Body) : Body :=
  .assignScoped target [] (.seq (left (argumentSlot 0)) (.seq (right (argumentSlot 1))
    (.returnExpr (.atom (operation (readSaved (argumentSlot 0)) (readSaved (argumentSlot 1)))))))

def compileIndex (target : Binding) (receiver subscript : Binding → Body) : Body :=
  compilePair target .index receiver subscript

/-- Negation uses the same truth test and intrinsic Booleans as the ordinary expression. -/
def compileNegate (target : Binding) (operand : Binding → Body) : Body :=
  .assignScoped target [] (.seq (operand expressionSlot)
    (.branch (readSaved expressionSlot) (.returnExpr (.atom (.scalar (.bool false))))
      (.returnExpr (.atom (.scalar (.bool true))))))

/-- Only the final body operation expands arguments or prepares a call.
Its operands read the saved values using the regular argument shape. -/
def compileCall (target : Binding) (callee : Body) (shape : ArgumentShape)
    (operands : List (Binding → Body)) : Body :=
  .assignScoped target [] (.seq callee
    (stageArguments 1 operands fun saved =>
      .seq (.call (some expressionSlot) (readSaved (argumentSlot 0)) (Lowering.fillArguments shape saved))
        (returnSaved expressionSlot)))

/-- Choose direct operands or reuse the existing scratch lowerers, without
changing the expression site at which any operand runs. -/
structure ExpressionStages where
  plain : Stage
  list : ListComp → Binding → Body
  dict : DictComp → Binding → Body

def directStages : ExpressionStages :=
  ⟨Body.assignExpr, ListComp.body, DictComp.body⟩

def loweredStages (start : Nat) : ExpressionStages :=
  ⟨stageLowered start, fun comp target => comp.lower target start, fun comp target => comp.lower target start⟩

def Expression.compile (stages : ExpressionStages) (expr : Expression) (target : Binding) : Body :=
  match expr with
  | .plain value => stages.plain target value
  | .list comp => stages.list comp target
  | .dict comp => stages.dict comp target
  | .listClauses locals first iterable rest =>
    compileScopedWith target [] locals first (stages.plain resultSlot (.atom (.list .empty)))
      (iterable.compile stages operandSlot)
      (rest.compileClauses (listYield stages.plain rest.headValue) fun operand member =>
        have := rest.clauseOperandSize member
        operand.compile stages operandSlot)
  | .dictClauses locals first iterable rest =>
    compileScopedWith target [keySlot] locals first (stages.plain resultSlot (.atom (.dict .noEntries)))
      (iterable.compile stages operandSlot)
      (rest.compileClauses (dictYield stages.plain rest.headValue) fun operand member =>
        have := rest.clauseOperandSize member
        operand.compile stages operandSlot)
  | .listComprehension locals first iterable rest =>
    have headSize := rest.headValueSize
    let head := appendYield (rest.headValue.compile stages operandSlot)
    compileScopedWith target [] locals first (stages.plain resultSlot (.atom (.list .empty)))
      (iterable.compile stages operandSlot)
      (rest.compileClauses head fun operand member =>
        have := rest.clauseOperandSize member
        operand.compile stages operandSlot)
  | .dictComprehension locals first iterable rest =>
    have headSize := rest.headValueSize
    have pairSize : sizeOf rest.headValue = 1 + sizeOf rest.headValue.1 + sizeOf rest.headValue.2 := by
      cases rest.headValue <;> rfl
    let head := putYield (rest.headValue.1.compile stages keySlot) (rest.headValue.2.compile stages operandSlot)
    compileScopedWith target [keySlot] locals first (stages.plain resultSlot (.atom (.dict .noEntries)))
      (iterable.compile stages operandSlot)
      (rest.compileClauses head fun operand member =>
        have := rest.clauseOperandSize member
        operand.compile stages operandSlot)
  | .listDisplay elements =>
    compileSequence target (.list ∘ operandList) (elements.attach.map fun element =>
      have := List.sizeOf_lt_of_mem element.property
      element.val.compile stages)
  | .tupleDisplay elements =>
    compileSequence target (.tuple ∘ operandList) (elements.attach.map fun element =>
      have := List.sizeOf_lt_of_mem element.property
      element.val.compile stages)
  | .dictDisplay entries =>
    compileDictDisplay target (entries.attach.map fun ⟨(key, value), member⟩ =>
      have := (Lowering.entrySize member).1
      have := (Lowering.entrySize member).2
      (key.compile stages, value.compile stages))
  | .index receiver subscript =>
    compileIndex target (receiver.compile stages) (subscript.compile stages)
  | .slice receiver start stop stride =>
    compileSequence target (.slice ∘ operandList) ([receiver, start, stop, stride].attach.map fun operand =>
      have := sliceOperandSize operand.property
      operand.val.compile stages)
  | .callPos callee arguments =>
    let operands := arguments.attach.map fun arg =>
      have := List.sizeOf_lt_of_mem arg.property
      arg.val.compile stages
    compileCall target (stages.plain (argumentSlot 0) callee) ⟨arguments.length, [], false, false⟩ operands
  | .call callee positional keywords star starStar =>
    let operands := (Lowering.argumentExprs positional keywords star starStar).attach.map fun arg =>
      have := callOperandSize callee positional keywords star starStar arg.property
      arg.val.compile stages
    compileCall target (callee.compile stages (argumentSlot 0))
      (Lowering.argumentShape positional keywords star starStar) operands
  | .branch test yes no =>
    .assignScoped target [] (.seq (test.compile stages expressionSlot)
      (.branch (readSaved expressionSlot)
        (.seq (yes.compile stages expressionSlot) (returnSaved expressionSlot))
        (.seq (no.compile stages expressionSlot) (returnSaved expressionSlot))))
  | .logical op left right =>
    let takeRight := Body.seq (right.compile stages expressionSlot) (returnSaved expressionSlot)
    let keepLeft := returnSaved expressionSlot
    let next := match op with
      | .and => Body.branch (readSaved expressionSlot) takeRight keepLeft
      | .or => Body.branch (readSaved expressionSlot) keepLeft takeRight
    .assignScoped target [] (.seq (left.compile stages expressionSlot) next)
  | .scalarOp op operands =>
    compileSequence target (.scalarOp op ∘ operandList) (operands.attach.map fun operand =>
      have := List.sizeOf_lt_of_mem operand.property
      operand.val.compile stages)
  | .compare op left right =>
    compilePair target (.compare op) (left.compile stages) (right.compile stages)
  | .negate operand =>
    compileNegate target (operand.compile stages)
  | .closure id =>
    .assignScoped target [] (.seq (.createClosureInto expressionSlot id) (returnSaved expressionSlot))
  | .closureWithDefaults id defaults =>
    closureWithStages target id defaults.attach fun ⟨(parameter, value), member⟩ =>
      have := List.sizeOf_lt_of_mem member
      have : sizeOf value < sizeOf (parameter, value) := by simp; omega
      value.compile stages (defaultSlot parameter)
termination_by sizeOf expr
decreasing_by all_goals first | assumption | (simp_wf <;> omega)

def Expression.body (expr : Expression) (target : Binding) : Body :=
  expr.compile directStages target

/-- Stage a control operand once. Restore just its private binding so the
selected suite keeps its local writes and propagates its original flow. -/
def compileControl (operand : Binding → Body) (consume : Lists.Expr → Body) : Body :=
  .withTemporaryBindings [expressionSlot] (.seq (operand expressionSlot) (consume (readSaved expressionSlot)))

def Expression.lower (expr : Expression) (target : Binding) (start : Nat := 0) : Body :=
  expr.compile (loweredStages start) target

/-- Evaluate a placed expression for its effects, discarding the result. -/
def Expression.evalCode (expr : Expression) (stages : ExpressionStages) : Body :=
  .evalScoped (expr.compile stages expressionSlot)

/-- Pass the staged value to the ordinary return transition. The enclosing
call restores its caller frame, including any private return binding. -/
def Expression.returnCode (expr : Expression) (stages : ExpressionStages) : Body :=
  .seq (expr.compile stages expressionSlot) (returnSaved expressionSlot)

/-- Evaluate the RHS once, then apply the existing pattern binder in the
restored frame. Partial target writes survive a later binder error. -/
def Expression.assignTargetCode (expr : Expression) (target : Lists.Iteration.LoopTarget)
    (stages : ExpressionStages) : Body :=
  .assignTargetScoped target (expr.returnCode stages)

/-- Stage the RHS and target operands, then use the ordinary indexed store. -/
def setIndexCode (receiver subscript rhs : Expression) (stages : ExpressionStages) : Body :=
  stageIndexedWrite (receiver.compile stages) (subscript.compile stages) (rhs.compile stages)

/-- Stage the two source operands into private slots. The scoped body drops
those slots on either completion, retaining any reached heap and effects. -/
def setFieldCode (site : Modules.Resolve.FieldAssignmentSite) (receiver rhs : Expression)
    (stages : ExpressionStages) : Body :=
  let rhsSlot : Binding := ⟨.global, "$field-store:rhs"⟩
  let receiverSlot : Binding := ⟨.global, "$field-store:receiver"⟩
  .evalScoped (.seq (rhs.compile stages rhsSlot) (.seq (receiver.compile stages receiverSlot)
    (.setFieldExpr site (.atom (readSaved receiverSlot)) (.atom (readSaved rhsSlot)))))

/-- The iterable runs once. The ordinary cursor saves each item for the
mixed bind while preserving the suite's lexical slots across iterations. -/
def forInPatternCode (target : AssignmentPattern) (iterable : Expression) (body : Body) : Body :=
  compileControl iterable.body fun saved =>
    .withTemporaryBindings [generatorItem] (.forIn (.name generatorItem) saved (bindGeneratorItem target body))

/-- Evaluate the comprehension-bearing RHS once, then visit the full
pattern. Temporary bindings are removed without rolling back leaf writes. -/
def assignPatternCode (pattern : AssignmentPattern) (rhs : Expression) (stages : ExpressionStages) : Body :=
  let saved := patternSlot 0 0
  .withTemporaryBindings [saved] (.seq (rhs.compile stages saved) (pattern.code stages.plain saved 1))

/-- The saved receiver and raw index determine the old-value read before the RHS. -/
def readIndexForAugment : Body :=
  .assignExpr (argumentSlot 2) (.atom (.index (readSaved (argumentSlot 0)) (readSaved (argumentSlot 1))))

abbrev readIndexForAdd := readIndexForAugment

/-- Store through the originally evaluated receiver and raw subscript. -/
def writeSavedIndex : Body :=
  let saved := fun index => readSaved (argumentSlot index)
  .total (.atomic (.setIndex (saved 0) (saved 1) (saved 2)))

/-- Add the saved old value and RHS, then run the ordinary store on the sum. -/
def writeIndexSum : Body :=
  .seq (.assignIntegerAdd (argumentSlot 2) (argumentSlot 2) (argumentSlot 3)) writeSavedIndex

/-- Apply the ordinary checked augmentation to the saved old value. -/
def augmentSaved (op : AugmentedOp) (previous rhs : Binding) (named : Bool := true) : Body :=
  .augmentNameExpr op previous (.atom (readSaved rhs)) named

/-- Read the old value before starting the RHS and keep the original
receiver and raw subscript for the continuation. -/
def stageIndexAugment (receiver subscript rhs : Expression) (stages : ExpressionStages) (finish : Body) : Body :=
  .evalScoped (.seq (receiver.compile stages (argumentSlot 0))
    (.seq (subscript.compile stages (argumentSlot 1))
      (.seq readIndexForAugment
        (.seq (rhs.compile stages (argumentSlot 3)) finish))))

def finishStagedIndex (op : AugmentedOp) : Body :=
  .augmentSavedIndex op (argumentSlot 0) (argumentSlot 1) (argumentSlot 2) (argumentSlot 3)

def augmentIndexCode (op : AugmentedOp) (receiver subscript rhs : Expression) (stages : ExpressionStages) : Body :=
  stageIndexAugment receiver subscript rhs stages (finishStagedIndex op)

def addIndexCode (receiver subscript rhs : Expression) (stages : ExpressionStages) : Body :=
  stageIndexAugment receiver subscript rhs stages writeIndexSum

/-- Read the lexical target before the RHS and commit only after augmentation succeeds. -/
def stageNameAugment (target : Binding) (rhs : Expression) (stages : ExpressionStages) (apply : Body) : Body :=
  .assignScoped target [] (.seq (.assignExpr (argumentSlot 0) (.atom (readSaved target)))
    (.seq (rhs.compile stages (argumentSlot 1))
      (.seq apply (returnSaved (argumentSlot 0)))))

def augmentNameCode (op : AugmentedOp) (target : Binding) (rhs : Expression) (stages : ExpressionStages) : Body :=
  stageNameAugment target rhs stages (augmentSaved op (argumentSlot 0) (argumentSlot 1))

def addNameCode (target : Binding) (rhs : Expression) (stages : ExpressionStages) : Body :=
  stageNameAugment target rhs stages (.assignIntegerAdd (argumentSlot 0) (argumentSlot 0) (argumentSlot 1))

/-- Stage defaults in declaration order in the defining frame. The declaration
reads the saved values via `defaultSlot` when installing the closure. The outer
scope drops the staging bindings on either exit and commits only the closure. -/
def definitionWithDefaults (stages : ExpressionStages) (target : Binding) (id : DeclarationId)
    (defaults : List (Binding × Expression)) : Body :=
  closureWithStages target id defaults fun (parameter, expr) => expr.compile stages (defaultSlot parameter)

end Silmaril.Languages.Starlark.Functions.Comprehensions

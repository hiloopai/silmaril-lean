module

public import Silmaril.Languages.Python.Compile.Closure.Thms
public import Silmaril.Languages.Python.Core.Closure.Try.Defs
public import Silmaril.Languages.Python.Core.Closure.Class.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs

/-! # Source closure bodies awaiting code linking

The fixed positional profile lowers nested declarations, name reads and
writes, integer addition, integer multiplication and calls. A child declaration retains its
analyzed path, distinct parameter destinations and ordered capture
operands so a code linker can choose the numeric key.
-/

namespace Silmaril.Languages.Python.Compile.Closure.Body

open Source (BlockPath Name Scope ScopeTree)
open Core.Closure

@[expose] public section

inductive GlobalRead (scope : Scope) (name : Name) : Prop where
  | implicit (access : scope.access name = some .implicitGlobal)
  | declared (access : scope.access name = some .declaredGlobal)

inductive Expr (layout : Core.Closure.Layout) where
  /-- Synthesized at the end of an ordinary function body. -/
  | none
  | integer (value : Int)
  | text (value : Core.Text)
  /-- A literal Boolean test in a message-free body assertion. -/
  | boolean (value : Bool)
  | read (slot : Slot layout)
  | globalName (name : Name)
  | readStockClass (receiver : Expr layout)
  | instanceDictionary (receiver : Expr layout)
  | readAttribute (receiver : Expr layout) (field : Name)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry)
  | stockObjectNe (left right : Expr layout)
  /-- Equality against an integer literal in a message-free assertion. -/
  | eqInt (left : Expr layout) (right : Int)
  | add (left right : Expr layout)
  | mul (left right : Expr layout)
  | tuple (items : List (TupleItem layout))
  | call (callee : Expr layout) (arguments : List (Expr layout))
  deriving Repr

inductive Error where
  | scope (diagnostic : Source.Diagnostic)
  | moduleShape
  | bodyShape
  | unsupportedGenerator (path : BlockPath)
  | expressionShape
  | argumentProfile
  | unresolvedName (name : Name)
  | parameterProfile
  | parameterLayout (path : BlockPath)
  | scopeTree (path : BlockPath)
  | captureLayout (path : BlockPath)
  deriving Repr

inductive TupleItemTranslation (scope : Scope) : Source.Expr → TupleItem (frameLayout scope) → Prop where
  | integer (value : Int) : TupleItemTranslation scope (.integer value) (.literal (.int value))
  | boolean (value : Bool) : TupleItemTranslation scope (.boolean value) (.literal (.bool value))
  | none_ : TupleItemTranslation scope .none_ (.literal .none)
  | read {name slot} (translated : SlotTranslation scope name slot) :
      TupleItemTranslation scope (.name name) (.read slot)
  | global {name} (access : GlobalRead scope name) :
      TupleItemTranslation scope (.name name) (.global name)

inductive TupleItemsTranslation (scope : Scope) :
    List Source.Expr → List (TupleItem (frameLayout scope)) → Prop where
  | nil : TupleItemsTranslation scope [] []
  | cons {item items operand operands}
      (head : TupleItemTranslation scope item operand) (tail : TupleItemsTranslation scope items operands) :
      TupleItemsTranslation scope (item :: items) (operand :: operands)

mutual
  inductive ExprTranslation (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
    | integer (value : Int) : ExprTranslation scope (.integer value) (.integer value)
    | dictionaryDisplay {entries values}
        (checked : entries.mapM Compile.ModuleEntry.Functions.Dictionary.entry? = some values) :
        ExprTranslation scope (.dictionary entries) (.dictionaryDisplay values)
    | text {points value} (checked : Core.Text.ofPoints? points = some value) :
        ExprTranslation scope (.text points) (.text value)
    | read {name : Name} {slot : Slot (frameLayout scope)}
        (translated : SlotTranslation scope name slot) : ExprTranslation scope (.name name) (.read slot)
    | globalName {name : Name} (access : GlobalRead scope name) :
        ExprTranslation scope (.name name) (.globalName name)
    | readStockClass {name receiver} (read : ExprTranslation scope (.name name) receiver) :
        ExprTranslation scope (.attribute (.name name) "__class__") (.readStockClass receiver)
    | instanceDictionary {name receiver} (read : ExprTranslation scope (.name name) receiver) :
        ExprTranslation scope (.attribute (.name name) "__dict__") (.instanceDictionary receiver)
    | readAttribute {name receiver field} (read : ExprTranslation scope (.name name) receiver)
        (ordinary : Class.readable field = true) :
        ExprTranslation scope (.attribute (.name name) field) (.readAttribute receiver field)
    | stockObjectNe {left right lhs rhs} (first : ExprTranslation scope (.name left) lhs)
        (second : ExprTranslation scope (.name right) rhs) :
        ExprTranslation scope (.comparison (.name left) [(.ne, .name right)]) (.stockObjectNe lhs rhs)
    | add {left right lhs rhs} (leftTranslation : ExprTranslation scope left lhs)
        (rightTranslation : ExprTranslation scope right rhs) :
        ExprTranslation scope (.binary .add left right) (.add lhs rhs)
    | tuple {items operands} (checked : TupleItemsTranslation scope items operands) :
        ExprTranslation scope (.tuple items) (.tuple operands)
    | mul {left right lhs rhs} (leftTranslation : ExprTranslation scope left lhs)
        (rightTranslation : ExprTranslation scope right rhs) :
        ExprTranslation scope (.binary .mul left right) (.mul lhs rhs)
    | call {callee arguments targetCallee targetArguments}
        (function : ExprTranslation scope callee targetCallee)
        (positional : ArgumentsTranslation scope arguments targetArguments) :
        ExprTranslation scope (.call callee arguments) (.call targetCallee targetArguments)
    | callWith {callee arguments targetCallee targetArguments}
        (function : ExprTranslation scope callee targetCallee)
        (positional : TaggedArgumentsTranslation scope arguments targetArguments) :
        ExprTranslation scope (.callWith callee arguments) (.call targetCallee targetArguments)

  inductive ArgumentsTranslation (scope : Scope) :
      List Source.Expr → List (Expr (frameLayout scope)) → Prop where
    | nil : ArgumentsTranslation scope [] []
    | cons {source sources target targets} (first : ExprTranslation scope source target)
        (rest : ArgumentsTranslation scope sources targets) :
        ArgumentsTranslation scope (source :: sources) (target :: targets)

  inductive TaggedArgumentsTranslation (scope : Scope) :
      List (Source.ArgumentKind × Source.Expr) → List (Expr (frameLayout scope)) → Prop where
    | nil : TaggedArgumentsTranslation scope [] []
    | cons {source sources target targets} (first : ExprTranslation scope source target)
        (rest : TaggedArgumentsTranslation scope sources targets) :
        TaggedArgumentsTranslation scope ((.positional, source) :: sources) (target :: targets)
end

def lowerSlot (scope : Scope) (name : Name) :
    Except Error {slot // SlotTranslation scope name slot} := do
  let some result := slot? scope name | throw (.unresolvedName name)
  return result

def lowerNameRead (scope : Scope) (allowGlobals : Bool) (name : Name) :
    Except Error {operand // TupleItemTranslation scope (.name name) operand} :=
  if implicit : allowGlobals = true ∧ scope.access name = some .implicitGlobal then
    .ok ⟨.global name, .global (.implicit implicit.2)⟩
  else if declared : allowGlobals = true ∧ scope.access name = some .declaredGlobal then
    .ok ⟨.global name, .global (.declared declared.2)⟩
  else (lowerSlot scope name).map fun slot => ⟨.read slot.val, .read slot.property⟩

def lowerDictionaryArgument (scope : Scope) (entries : List (Option Source.Expr × Source.Expr)) :
    Except Error {target // ExprTranslation scope (.dictionary entries) target} :=
  match checked : entries.mapM Compile.ModuleEntry.Functions.Dictionary.entry? with
  | some values => .ok ⟨.dictionaryDisplay values, .dictionaryDisplay checked⟩
  | none => .error .expressionShape

mutual
  def lowerExprWith (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
      Except Error {target // ExprTranslation scope source target}
    | .integer value => .ok ⟨.integer value, .integer value⟩
    | .text points =>
      match checked : Core.Text.ofPoints? points with
      | some value => .ok ⟨.text value, .text checked⟩
      | none => .error .expressionShape
    | .name name => do
      let read ← lowerNameRead scope allowGlobals name
      match read with
      | ⟨.global global, evidence⟩ =>
        return ⟨.globalName global, by cases evidence with | global access => exact .globalName access⟩
      | ⟨.read slot, evidence⟩ =>
        return ⟨.read slot, by cases evidence with | read translated => exact .read translated⟩
      | ⟨.literal _, evidence⟩ => nomatch evidence
    | .attribute (.name name) "__class__" => do
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      return ⟨.readStockClass receiver.val, .readStockClass receiver.property⟩
    | .attribute (.name name) "__dict__" => do
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      return ⟨.instanceDictionary receiver.val, .instanceDictionary receiver.property⟩
    | .attribute (.name name) field => do
      if ordinary : Class.readable field = true then
        let receiver ← lowerExprWith scope allowGlobals (.name name)
        return ⟨.readAttribute receiver.val field, .readAttribute receiver.property ordinary⟩
      else throw .expressionShape
    | .comparison (.name left) [(.ne, .name right)] => do
      let lhs ← lowerExprWith scope allowGlobals (.name left)
      let rhs ← lowerExprWith scope allowGlobals (.name right)
      return ⟨.stockObjectNe lhs.val rhs.val, .stockObjectNe lhs.property rhs.property⟩
    | .binary .add left right => do
      let lhs ← lowerExprWith scope allowGlobals left
      let rhs ← lowerExprWith scope allowGlobals right
      return ⟨.add lhs.val rhs.val, .add lhs.property rhs.property⟩
    | .binary .mul left right => do
      let lhs ← lowerExprWith scope allowGlobals left
      let rhs ← lowerExprWith scope allowGlobals right
      return ⟨.mul lhs.val rhs.val, .mul lhs.property rhs.property⟩
    | .call callee arguments => do
      let function ← lowerExprWith scope allowGlobals callee
      let positional ← lowerArgumentsWith scope allowGlobals arguments
      return ⟨.call function.val positional.val, .call function.property positional.property⟩
    | .callWith callee arguments => do
      let function ← lowerExprWith scope allowGlobals callee
      let positional ← lowerTaggedArgumentsWith scope allowGlobals arguments
      return ⟨.call function.val positional.val, .callWith function.property positional.property⟩
    | _ => .error .expressionShape
  termination_by source => sizeOf source

  def lowerArgumentsWith (scope : Scope) (allowGlobals : Bool) : (sources : List Source.Expr) →
      Except Error {targets // ArgumentsTranslation scope sources targets}
    | [] => .ok ⟨[], .nil⟩
    | .dictionary entries :: rest => do
      let first ← lowerDictionaryArgument scope entries
      let tail ← lowerArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
    | source :: rest => do
      let first ← lowerExprWith scope allowGlobals source
      let tail ← lowerArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
  termination_by sources => sizeOf sources

  def lowerTaggedArgumentsWith (scope : Scope) (allowGlobals : Bool) : (sources : List (Source.ArgumentKind × Source.Expr)) →
      Except Error {targets // TaggedArgumentsTranslation scope sources targets}
    | [] => .ok ⟨[], .nil⟩
    | (.positional, .dictionary entries) :: rest => do
      let first ← lowerDictionaryArgument scope entries
      let tail ← lowerTaggedArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
    | (.positional, source) :: rest => do
      let first ← lowerExprWith scope allowGlobals source
      let tail ← lowerTaggedArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
    | _ => .error .argumentProfile
  termination_by sources => sizeOf sources
end

def lowerTupleItem (scope : Scope) (allowGlobals : Bool) : (item : Source.Expr) →
    Except Error {operand // TupleItemTranslation scope item operand}
  | .integer value => .ok ⟨.literal (.int value), .integer value⟩
  | .boolean value => .ok ⟨.literal (.bool value), .boolean value⟩
  | .none_ => .ok ⟨.literal .none, .none_⟩
  | .name name => lowerNameRead scope allowGlobals name
  | _ => .error .expressionShape

def lowerTupleItems (scope : Scope) (allowGlobals : Bool) : (items : List Source.Expr) →
    Except Error {operands // TupleItemsTranslation scope items operands}
  | [] => .ok ⟨[], .nil⟩
  | head :: tail => do
    let first ← lowerTupleItem scope allowGlobals head
    let remaining ← lowerTupleItems scope allowGlobals tail
    return ⟨first.val :: remaining.val, .cons first.property remaining.property⟩

/-- Tuple syntax is admitted at return sites. The ordinary operand checker
continues to govern assignments and call arguments. -/
def lowerReturnExpr (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {target // ExprTranslation scope source target}
  | .tuple items => (lowerTupleItems scope allowGlobals items).map fun checked =>
      ⟨.tuple checked.val, .tuple checked.property⟩
  | source => lowerExprWith scope allowGlobals source

def lowerExpr (scope : Scope) := lowerExprWith scope false

def lowerArguments (scope : Scope) := lowerArgumentsWith scope false

def lowerTaggedArguments (scope : Scope) := lowerTaggedArgumentsWith scope false

abbrev TryAction (layout : Core.Closure.Layout) := Core.Closure.Try.Action layout (Expr layout)
abbrev TryPlan (layout : Core.Closure.Layout) := Core.Closure.Try.Plan layout (Expr layout) (Expr layout)

/-- Path references are resolved by a later code linker. Both the call
arguments and the capture operands retain their source order. -/
inductive Code : Core.Closure.Layout → Type where
  | ret {layout} (value : Expr layout) : Code layout
  | assert {layout} (test : Expr layout) (next : Code layout) : Code layout
  | assertFreeVars {layout} (receiver : Expr layout) (needle : List UInt32) (expected : Bool)
      (next : Code layout) : Code layout
  | assertCellVars {layout} (receiver : Expr layout) (needle : List UInt32) (next : Code layout) : Code layout
  | assertCodeNames {layout} (receiver : Expr layout) (needle : List UInt32) (next : Code layout) : Code layout
  | discardCall {layout} (callee : Expr layout) (arguments : List (Expr layout)) (next : Code layout) : Code layout
  | defineClass {layout} (destination : Slot layout) (plan : Class.Plan layout (Expr layout))
      (next : Code layout) : Code layout
  | defineClassMethod {layout} (destination : Slot layout) (plan : Class.Plan layout (Expr layout))
      (after : Class.Assignments layout) (name : Name) (path : BlockPath) (methodLayout : Core.Closure.Layout)
      (parameters : Parameters methodLayout) (captures : Fin methodLayout.captures → CaptureSlot layout)
      (body : Code methodLayout) (next : Code layout) : Code layout
  | mutate {layout} (mutation : Class.Mutation (Expr layout)) (next : Code layout) : Code layout
  | tryExcept {layout} (plan : TryPlan layout) (next : Code layout) : Code layout
  | assignGlobal {layout} (name : Name) (value : Expr layout) (next : Code layout) : Code layout
  | assign {layout} (destination : Slot layout) (value : Expr layout) (next : Code layout) : Code layout
  | closure {layout} (destination : Slot layout) (path : BlockPath) (childLayout : Core.Closure.Layout)
      (parameters : Parameters childLayout) (captures : Fin childLayout.captures → CaptureSlot layout)
      (child : Code childLayout) (next : Code layout) : Code layout

  /-- Return the child closure itself, or the result of invoking it with the supplied operands. -/
  | returnClosure {layout} (path : BlockPath) (childLayout : Core.Closure.Layout)
      (parameters : Parameters childLayout) (captures : Fin childLayout.captures → CaptureSlot layout)
      (child : Code childLayout) (arguments : Option (List (Expr layout))) : Code layout

/-- Child code paths in lexical preorder. -/
def Code.childPaths {layout : Core.Closure.Layout} : Code layout → List BlockPath
  | .ret _ => []
  | .assign _ _ next | .assignGlobal _ _ next | .assert _ next | .assertFreeVars _ _ _ next
  | .assertCellVars _ _ next | .assertCodeNames _ _ next | .discardCall _ _ next
  | .tryExcept _ next | .defineClass _ _ next | .mutate _ next => next.childPaths
  | .closure _ path _ _ _ child next | .defineClassMethod _ _ _ _ path _ _ _ child next =>
    path :: (child.childPaths ++ next.childPaths)
  | .returnClosure path _ _ _ child _ => path :: child.childPaths

def fixed (parameter : Source.Parameter) : Bool :=
  parameter.defaultValue.isNone && parameter.annotation.isNone &&
    match parameter.kind with
    | .positionalOnly | .positionalOrKeyword => true
    | _ => false

def checkParameters (scope : Scope) (declaration : List Source.Parameter) :
    Except Error {target : Parameters (frameLayout scope) // declaration.all fixed = true ∧
      target.slots.map (parameterName scope) = declaration.map Source.Parameter.name} := do
  if profile : declaration.all fixed = true then
    if names : scope.context.parameters = declaration.map Source.Parameter.name then
      let some checked := Source.Closure.Frame.parameterLayout? scope
        | throw (.parameterLayout scope.context.path)
      return ⟨parameters checked, profile, (parameters_order checked).trans names⟩
    else throw (.scopeTree scope.context.path)
  else throw .parameterProfile

inductive Assignment : Source.Stmt → Name → Source.Expr → Prop where
  | simple (name : Name) (value : Source.Expr) : Assignment (.assign name value) name value
  | singleTarget (name : Name) (value : Source.Expr) : Assignment (.assignTargets [.name name] value) name value

def assignment? : (source : Source.Stmt) →
    Option {binding : Name × Source.Expr // Assignment source binding.1 binding.2}
  | .assign name value => some ⟨(name, value), .simple name value⟩
  | .assignTargets [.name name] value => some ⟨(name, value), .singleTarget name value⟩
  | _ => none

def isNamedCall : Source.Expr → Bool
  | .call (.name _) _ | .callWith (.name _) _ => true
  | _ => false

inductive FreeVarsTest : Source.Expr → Name → List UInt32 → Bool → Prop where
  | contains (function : Name) (name : List UInt32) :
      FreeVarsTest
        (.comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_freevars")])
        function name true
  | excludes (function : Name) (name : List UInt32) :
      FreeVarsTest
        (.comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_freevars")])
        function name false

def freeVarsTest? : (source : Source.Expr) →
    Option {test : Name × List UInt32 × Bool // FreeVarsTest source test.1 test.2.1 test.2.2}
  | .comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_freevars")] =>
    some ⟨(function, name, true), .contains function name⟩
  | .comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_freevars")] =>
    some ⟨(function, name, false), .excludes function name⟩
  | _ => none

inductive CellVarsTest : Source.Expr → Name → List UInt32 → Prop where
  | excludes (function : Name) (name : List UInt32) :
      CellVarsTest
        (.comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_cellvars")])
        function name

def cellVarsTest? : (source : Source.Expr) →
    Option {test : Name × List UInt32 // CellVarsTest source test.1 test.2}
  | .comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_cellvars")] =>
    some ⟨(function, name), .excludes function name⟩
  | _ => none

inductive CodeNamesTest : Source.Expr → Name → List UInt32 → Prop where
  | contains (function : Name) (name : List UInt32) :
      CodeNamesTest
        (.comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_names")])
        function name

def codeNamesTest? : (source : Source.Expr) →
    Option {test : Name × List UInt32 // CodeNamesTest source test.1 test.2}
  | .comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_names")] =>
    some ⟨(function, name), .contains function name⟩
  | _ => none

/-- A terminal lambda either returns its descriptor or is called immediately
with positional operands evaluated in the surrounding frame. -/
inductive TerminalLambda (scope : Scope) :
    Source.Expr → List Source.Parameter → Source.Expr → Option (List (Expr (frameLayout scope))) → Prop where
  | value (declaration : List Source.Parameter) (body : Source.Expr) :
      TerminalLambda scope (.lambda declaration body) declaration body none
  | call {declaration body arguments operands} (positional : ArgumentsTranslation scope arguments operands) :
      TerminalLambda scope (.call (.lambda declaration body) arguments) declaration body (some operands)
  | callWith {declaration body arguments operands}
      (positional : TaggedArgumentsTranslation scope arguments operands) :
      TerminalLambda scope (.callWith (.lambda declaration body) arguments) declaration body (some operands)

private theorem TerminalLambda.body_lt {scope : Scope} {source declaration body arguments}
    (shape : TerminalLambda scope source declaration body arguments) : sizeOf body < sizeOf source := by
  cases shape <;> simp <;> omega

private def terminalLambda? (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Option (Except Error {result : List Source.Parameter × Source.Expr × Option (List (Expr (frameLayout scope))) //
      TerminalLambda scope source result.1 result.2.1 result.2.2})
  | .lambda declaration body => some (.ok ⟨(declaration, body, none), .value declaration body⟩)
  | .call (.lambda declaration body) arguments => some do
    let positional ← lowerArgumentsWith scope allowGlobals arguments
    return ⟨(declaration, body, some positional.val), .call positional.property⟩
  | .callWith (.lambda declaration body) arguments => some do
    let positional ← lowerTaggedArgumentsWith scope allowGlobals arguments
    return ⟨(declaration, body, some positional.val), .callWith positional.property⟩
  | _ => none

inductive TryTest (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
  | operand {source test} (translated : ExprTranslation scope source test) : TryTest scope source test
  | boolean (value : Bool) : TryTest scope (.boolean value) (.boolean value)
  | eqInt {name left} (translated : ExprTranslation scope (.name name) left) (right : Int) :
      TryTest scope (.comparison (.name name) [(.eq, .integer right)]) (.eqInt left right)

def tryTest (scope : Scope) (allowGlobals : Bool) :
    (source : Source.Expr) → Except Error {test // TryTest scope source test}
  | .boolean value => .ok ⟨.boolean value, .boolean value⟩
  | .comparison (.name name) [(.eq, .integer right)] =>
    (lowerExprWith scope allowGlobals (.name name)).map fun left =>
      ⟨.eqInt left.val right, .eqInt left.property right⟩
  | source => (lowerExprWith scope allowGlobals source).map fun test => ⟨test.val, .operand test.property⟩

/-- Bounded suites commit same-frame writes and assertions. A bare raise
uses the active exception supplied by the selected handler. -/
inductive TrySuite (scope : Scope) : List Source.Stmt → List (TryAction (frameLayout scope)) → Prop where
  | nil : TrySuite scope [] []
  | pass {rest actions} (tail : TrySuite scope rest actions) : TrySuite scope (.pass :: rest) actions
  | store {statement name source rest slot value actions} (assignment : Assignment statement name source)
      (destination : SlotTranslation scope name slot) (translated : ExprTranslation scope source value)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (statement :: rest) (.store slot value :: actions)
  | storeAttribute {name field source receiver value rest actions}
      (rhs : ExprTranslation scope source value) (target : ExprTranslation scope (.name name) receiver)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (.assignTargets [.attribute (.name name) field] source :: rest)
        (.storeAttribute receiver field value :: actions)
  | assert {source test rest actions} (translated : TryTest scope source test)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (.assert_ source none :: rest) (.assert test :: actions)
  | assertMessage {source test message text rest actions} (translated : TryTest scope source test)
      (payload : ExprTranslation scope message text) (tail : TrySuite scope rest actions) :
      TrySuite scope (.assert_ source (some message) :: rest) (.assert test (some text) :: actions)
  | reraise {rest actions} (tail : TrySuite scope rest actions) :
      TrySuite scope (.raise_ none none :: rest) (.reraise :: actions)

def trySuite (scope : Scope) (allowGlobals : Bool) :
    (source : List Source.Stmt) → Except Error {actions // TrySuite scope source actions}
  | [] => .ok ⟨[], .nil⟩
  | .pass :: rest => do
    let tail ← trySuite scope allowGlobals rest
    return ⟨tail.val, .pass tail.property⟩
  | .assignTargets [.attribute (.name name) field] source :: rest => do
    let value ← lowerExprWith scope allowGlobals source
    let receiver ← lowerExprWith scope allowGlobals (.name name)
    let tail ← trySuite scope allowGlobals rest
    return ⟨.storeAttribute receiver.val field value.val :: tail.val,
      .storeAttribute value.property receiver.property tail.property⟩
  | .assert_ source none :: rest => do
    let test ← tryTest scope allowGlobals source
    let tail ← trySuite scope allowGlobals rest
    return ⟨.assert test.val :: tail.val, .assert test.property tail.property⟩
  | .assert_ source (some message) :: rest => do
    let test ← tryTest scope allowGlobals source
    let payload ← lowerExprWith scope allowGlobals message
    let tail ← trySuite scope allowGlobals rest
    return ⟨.assert test.val (some payload.val) :: tail.val, .assertMessage test.property payload.property tail.property⟩
  | .raise_ none none :: rest => do
    let tail ← trySuite scope allowGlobals rest
    return ⟨.reraise :: tail.val, .reraise tail.property⟩
  | statement :: rest => do
    let some ⟨(name, source), assignment⟩ := assignment? statement | throw .bodyShape
    let destination ← lowerSlot scope name
    let value ← lowerExprWith scope allowGlobals source
    let tail ← trySuite scope allowGlobals rest
    return ⟨.store destination.val value.val :: tail.val,
      .store assignment destination.property value.property tail.property⟩

open Core.Closure.Try (Filter Handler)

inductive TryNames (scope : Scope) : List Source.Expr → List (Expr (frameLayout scope)) → Prop where
  | nil : TryNames scope [] []
  | cons {name rest first names} (read : ExprTranslation scope (.name name) first)
      (tail : TryNames scope rest names) :
      TryNames scope (.name name :: rest) (first :: names)

def tryNames (scope : Scope) (allowGlobals : Bool) :
    (source : List Source.Expr) → Except Error {names // TryNames scope source names}
  | [] => .ok ⟨[], .nil⟩
  | .name name :: rest => do
    let first ← lowerExprWith scope allowGlobals (.name name)
    let tail ← tryNames scope allowGlobals rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩
  | _ => .error .bodyShape

inductive TryFilter (scope : Scope) : Source.Expr → Filter (Expr (frameLayout scope)) → Prop where
  | named {name value} (read : ExprTranslation scope (.name name) value) :
      TryFilter scope (.name name) (.named value)
  | tuple {names values} (reads : TryNames scope names values) :
      TryFilter scope (.tuple names) (.tuple values)

def tryFilter (scope : Scope) (allowGlobals : Bool) :
    (source : Source.Expr) → Except Error {filter // TryFilter scope source filter}
  | .name name => (lowerExprWith scope allowGlobals (.name name)).map fun value =>
    ⟨.named value.val, .named value.property⟩
  | .tuple names => (tryNames scope allowGlobals names).map fun values =>
    ⟨.tuple values.val, .tuple values.property⟩
  | _ => .error .bodyShape

abbrev TryHandler (layout : Core.Closure.Layout) := Handler layout (Expr layout) (Expr layout)

inductive TryHandlers (scope : Scope) : List Source.ExceptHandler →
    List (TryHandler (frameLayout scope)) → Prop where
  | nil : TryHandlers scope [] []
  | bare {body actions} (suite : TrySuite scope body actions) :
      TryHandlers scope [⟨none, none, body⟩] [⟨none, actions⟩]
  | filtered {test body actions filter rest handlers} (expression : TryFilter scope test filter)
      (suite : TrySuite scope body actions) (tail : TryHandlers scope rest handlers) :
      TryHandlers scope (⟨some test, none, body⟩ :: rest) (⟨some filter, actions⟩ :: handlers)

def tryHandlers (scope : Scope) (allowGlobals : Bool) :
    (source : List Source.ExceptHandler) → Except Error {handlers // TryHandlers scope source handlers}
  | [] => .ok ⟨[], .nil⟩
  | [⟨none, none, body⟩] => (trySuite scope allowGlobals body).map fun suite =>
    ⟨[⟨none, suite.val⟩], .bare suite.property⟩
  | ⟨some test, none, body⟩ :: rest => do
    let filter ← tryFilter scope allowGlobals test
    let suite ← trySuite scope allowGlobals body
    let tail ← tryHandlers scope allowGlobals rest
    return ⟨⟨some filter.val, suite.val⟩ :: tail.val, .filtered filter.property suite.property tail.property⟩
  | _ => .error .bodyShape

def classRead? (parent child : Scope) :
    Source.Expr → Option (Class.Read (frameLayout parent))
  | .name name => do
    if Class.reserved name then none else
      match child.access name with
      | some .className => some (.namespaceName name)
      | some (.classFree origin) =>
        match Source.Closure.Slot.find? parent ⟨name, origin⟩ with
        | some (.owned index _ _) => some (.capture name (.owned index))
        | some (.forwarded index _ _) => some (.capture name (.forwarded index))
        | none => none
      | _ => none
  | source => (Compile.ModuleEntry.Functions.Dictionary.atom? source).map .literal

def classAssignments? (parent child : Scope) :
    List Source.Stmt → Option (List (String × Class.Read (frameLayout parent)))
  | [] => some []
  | .pass :: rest => classAssignments? parent child rest
  | .assign name value :: rest | .assignTargets [.name name] value :: rest => do
    if Class.reserved name || child.access name != some .className then none else
      let read ← classRead? parent child value
      let tail ← classAssignments? parent child rest
      return (name, read) :: tail
  | _ => none

def classBase? (scope : Scope) (allowGlobals : Bool) :
    List Source.Expr → Option (Option (Expr (frameLayout scope)))
  | [] => some none
  | [.none_] => some (some .none)
  | [.boolean value] => some (some (.boolean value))
  | [.name name] =>
    (lowerExprWith scope allowGlobals (.name name)).toOption.map (some ∘ Subtype.val)
  | [.integer value] => some (some (.integer value))
  | [.call (.name name) []] =>
    (lowerExprWith scope allowGlobals (.call (.name name) [])).toOption.map (some ∘ Subtype.val)
  | [.callWith (.name name) []] =>
    (lowerExprWith scope allowGlobals (.callWith (.name name) [])).toOption.map (some ∘ Subtype.val)
  | _ => none

def classPlan? (parent child : Scope) (allowGlobals : Bool) (name : Name)
    (bases : List Source.Expr) (body : List Source.Stmt) : Option (Class.Plan (frameLayout parent) (Expr (frameLayout parent))) := do
  if child.context.kind != .class_ || Class.reserved name then none else
    let base ← classBase? parent allowGlobals bases
    let assignments ← classAssignments? parent child body
    return ⟨name, base.toList, assignments, none⟩

structure ClassMethodSource (source : List Source.Stmt) where
  before : List Source.Stmt
  name : Name
  parameters : List Source.Parameter
  body : List Source.Stmt
  after : List Source.Stmt
  shape : source = before ++ .functionDef name parameters body [] none :: after

theorem ClassMethodSource.body_lt {source : List Source.Stmt} (method : ClassMethodSource source) :
    sizeOf method.body < sizeOf source := by
  obtain ⟨before, name, parameters, body, after, rfl⟩ := method
  have member : Source.Stmt.functionDef name parameters body [] none ∈
      before ++ .functionDef name parameters body [] none :: after := by simp
  have smaller := List.sizeOf_lt_of_mem member
  simp at smaller ⊢
  omega

def classMethod? : (source : List Source.Stmt) → Option (ClassMethodSource source)
  | [] => none
  | .functionDef name parameters body [] none :: rest => some ⟨[], name, parameters, body, rest, rfl⟩
  | statement :: rest => (classMethod? rest).map fun method =>
      ⟨statement :: method.before, method.name, method.parameters, method.body, method.after,
        congrArg (List.cons statement) method.shape⟩

def methodPlan? (parent child : Scope) (allowGlobals : Bool) (name : Name) (bases : List Source.Expr)
    {source : List Source.Stmt} (method : ClassMethodSource source) :
    Option (Class.Plan (frameLayout parent) (Expr (frameLayout parent)) × Class.Assignments (frameLayout parent)) := do
  if (Class.reserved method.name && method.name != "__init__" && method.name != "__call__") ||
      child.access method.name != some .className then none
  else
    let plan ← classPlan? parent child allowGlobals name bases method.before
    let after ← classAssignments? parent child method.after
    return (plan, after)

def mutationOperand? (scope : Scope) (allowGlobals : Bool) :
    Source.Expr → Option (Expr (frameLayout scope))
  | .none_ => some .none
  | .boolean value => some (.boolean value)
  | value =>
    match value with
    | .integer _ | .text _ | .name _ | .attribute (.name _) _
    | .call (.name _) [] | .callWith (.name _) [] =>
      (lowerExprWith scope allowGlobals value).toOption.map Subtype.val
    | _ => none

def mutation? (scope : Scope) (allowGlobals : Bool) :
    Source.Stmt → Option (Class.Mutation (Expr (frameLayout scope)))
  | .assignTargets [.attribute target "__dict__"] source => do
    let value ← match source with
      | .dictionary entries => (lowerDictionaryArgument scope entries).toOption.map Subtype.val
      | _ => mutationOperand? scope allowGlobals source
    let receiver ← mutationOperand? scope allowGlobals target
    return .replaceDictionary receiver value
  | .deleteTargets [.attribute target "__dict__"] => do
    let receiver ← mutationOperand? scope allowGlobals target
    return .deleteDictionary receiver
  | .assignTargets [.attribute (.name name) field] source => do
    if Class.reserved field then none else
      let value ← mutationOperand? scope allowGlobals source
      let receiver ← mutationOperand? scope allowGlobals (.name name)
      return .storeAttribute receiver field value
  | .assignTargets [.subscript target index] source => do
    let value ← mutationOperand? scope allowGlobals source
    let receiver ← mutationOperand? scope allowGlobals target
    let key ← mutationOperand? scope allowGlobals index
    return .storeItem receiver key value
  | .deleteTargets [.subscript target index] => do
    let receiver ← mutationOperand? scope allowGlobals target
    let key ← mutationOperand? scope allowGlobals index
    return .deleteItem receiver key
  | _ => none

inductive Translation : (tree : ScopeTree) → Nat → List Source.Stmt →
    Code (frameLayout tree.scope) → Prop where
  | ret {tree index source target} (ordinary : tree.scope.context.containsYield = false)
      (complete : index = tree.children.length)
      (value : ExprTranslation tree.scope source target) :
      Translation tree index [.return_ (some source)] (.ret target)
  | fallthrough {tree index} (ordinary : tree.scope.context.containsYield = false)
      (complete : index = tree.children.length) :
      Translation tree index [] (.ret .none)
  | assignGlobal {tree index statement name source rest target next}
      (assignment : Assignment statement name source)
      (destination : tree.scope.access name = some .declaredGlobal)
      (value : ExprTranslation tree.scope source target) (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.assignGlobal name target next)
  | assign {tree index statement name source rest slot target next}
      (assignment : Assignment statement name source) (destination : SlotTranslation tree.scope name slot)
      (value : ExprTranslation tree.scope source target) (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.assign slot target next)
  | assert {tree index source target rest next}
      (test : ExprTranslation tree.scope source target) (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assert target next)
  | assertBoolean {tree index value rest next} (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.boolean value) none :: rest) (.assert (.boolean value) next)
  | assertEqInt {tree index name left right rest next}
      (read : ExprTranslation tree.scope (.name name) left)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.comparison (.name name) [(.eq, .integer right)]) none :: rest)
        (.assert (.eqInt left right) next)
  | assertFreeVars {tree index source name function member expected rest next}
      (shape : FreeVarsTest source name member expected)
      (read : ExprTranslation tree.scope (.name name) function)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest)
        (.assertFreeVars function member expected next)
  | assertCellVars {tree index source name function member rest next}
      (shape : CellVarsTest source name member)
      (read : ExprTranslation tree.scope (.name name) function)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assertCellVars function member next)
  | assertCodeNames {tree index source name function member rest next}
      (shape : CodeNamesTest source name member)
      (read : ExprTranslation tree.scope (.name name) function)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assertCodeNames function member next)
  | discardCall {tree index source callee arguments rest next}
      (shape : isNamedCall source = true)
      (prepared : ExprTranslation tree.scope source (.call callee arguments))
      (tail : Translation tree index rest next) :
      Translation tree index (.expression source :: rest) (.discardCall callee arguments next)
  | tryExcept {tree index body handlers otherwise first arms normal rest next}
      (hasHandlers : handlers.isEmpty = false)
      (protectedSuite : TrySuite tree.scope body first) (checkedHandlers : TryHandlers tree.scope handlers arms)
      (normalSuite : TrySuite tree.scope otherwise normal) (tail : Translation tree index rest next) :
      Translation tree index (.try_ body handlers otherwise [] :: rest) (.tryExcept ⟨first, arms, normal⟩ next)
  | pass {tree index rest next} (tail : Translation tree index rest next) :
      Translation tree index (.pass :: rest) next
  | nonlocal {tree index names rest next} (tail : Translation tree index rest next) :
      Translation tree index (.nonlocalDecl names :: rest) next
  | global {tree index names rest next} (tail : Translation tree index rest next) :
      Translation tree index (.globalDecl names :: rest) next
  | closure {tree index name declaration body rest slot child parameters code next}
      (found : tree.children[index]? = some child)
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (kind : child.scope.context.kind = .function)
      (destination : SlotTranslation tree.scope name slot)
      (fixedPosition : declaration.all fixed = true)
      (parameterOrder : parameters.slots.map (parameterName child.scope) = declaration.map Source.Parameter.name)
      (captures : Source.Closure.Layout tree.scope child.scope.captures)
      (translated : Translation child 0 body code) (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.closure slot (tree.scope.context.path ++ [index]) (frameLayout child.scope) parameters
          (captureOperands captures) code next)

  | mutate {tree index statement rest mutation next allowGlobals}
      (checked : mutation? tree.scope allowGlobals statement = some mutation)
      (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.mutate mutation next)
  | defineClassMethod {tree index name bases body rest child method slot plan after parameters code next allowGlobals}
      (found : tree.children[index]? = some child)
      (methodChild : child.children = [method])
      (definition : ClassMethodSource body)
      (methodPath : method.scope.context.path = tree.scope.context.path ++ [index, 0])
      (methodKind : method.scope.context.kind = .function)
      (destination : SlotTranslation tree.scope name slot)
      (checked : methodPlan? tree.scope child.scope allowGlobals name bases definition = some (plan, after))
      (profile : definition.parameters.all fixed = true)
      (order : parameters.slots.map (parameterName method.scope) = definition.parameters.map Source.Parameter.name)
      (captures : Source.Closure.Layout tree.scope method.scope.captures)
      (inner : Translation method 0 definition.body code) (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.classDef name bases body [] [] :: rest)
        (.defineClassMethod slot plan after definition.name method.scope.context.path (frameLayout method.scope)
          parameters (captureOperands captures) code next)
  | defineClass {tree index name bases body rest child slot plan next allowGlobals}
      (found : tree.children[index]? = some child) (emptyChildren : child.children = [])
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (destination : SlotTranslation tree.scope name slot)
      (checked : classPlan? tree.scope child.scope allowGlobals name bases body = some plan)
      (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.classDef name bases body [] [] :: rest) (.defineClass slot plan next)

  | returnLambda {tree index source declaration body child parameters code arguments}
      (shape : TerminalLambda tree.scope source declaration body arguments)
      (ordinary : tree.scope.context.containsYield = false) (complete : index + 1 = tree.children.length)
      (found : tree.children[index]? = some child)
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (kind : child.scope.context.kind = .function)
      (fixedPosition : declaration.all fixed = true)
      (parameterOrder : parameters.slots.map (parameterName child.scope) = declaration.map Source.Parameter.name)
      (captures : Source.Closure.Layout tree.scope child.scope.captures)
      (translated : Translation child 0 [.return_ (some body)] code) :
      Translation tree index [.return_ (some source)]
        (.returnClosure (tree.scope.context.path ++ [index]) (frameLayout child.scope)
          parameters (captureOperands captures) code arguments)

private def lowerOrdinaryBody (tree : ScopeTree) (allowGlobals : Bool)
    (ordinary : tree.scope.context.containsYield = false) (childIndex : Nat) :
    (body : List Source.Stmt) →
    Except Error {target // Translation tree childIndex body target}
  | [.return_ (some value)] => do
    if let some terminal := terminalLambda? tree.scope allowGlobals value then
      let ⟨(declaration, body, arguments), shape⟩ ← terminal
      unless declaration.all fixed do throw .parameterProfile
      let path := tree.scope.context.path ++ [childIndex]
      match found : tree.children[childIndex]? with
      | none => throw (.scopeTree path)
      | some child =>
        if scopeMatches : child.scope.context.path = path ∧ child.scope.context.kind = .function then
          if complete : childIndex + 1 = tree.children.length then
            let childOrdinary ← if clear : child.scope.context.containsYield = false then
              pure (PLift.up clear)
            else throw (.unsupportedGenerator path)
            let slots ← checkParameters child.scope declaration
            let some captures := Source.Closure.layout? tree.scope child.scope.captures
              | throw (.captureLayout path)
            let code ← lowerOrdinaryBody child allowGlobals childOrdinary.down 0 [.return_ (some body)]
            return ⟨.returnClosure path (frameLayout child.scope) slots.val (captureOperands captures) code.val arguments,
              .returnLambda shape ordinary complete found scopeMatches.1 scopeMatches.2
                slots.property.1 slots.property.2 captures code.property⟩
          else throw (.scopeTree path)
        else throw (.scopeTree path)
    else if complete : childIndex = tree.children.length then
      let target ← lowerReturnExpr tree.scope allowGlobals value
      return ⟨.ret target.val, .ret ordinary complete target.property⟩
    else throw (.scopeTree tree.scope.context.path)
  | .assert_ (.boolean value) none :: rest => do
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.assert (.boolean value) tail.val, .assertBoolean tail.property⟩
  | .assert_ (.comparison (.name name) [(.eq, .integer right)]) none :: rest => do
    let left ← lowerExprWith tree.scope allowGlobals (.name name)
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.assert (.eqInt left.val right) tail.val, .assertEqInt left.property tail.property⟩
  | .assert_ test none :: rest => do
    if let some ⟨(function, name, expected), shape⟩ := freeVarsTest? test then
      let read ← lowerExprWith tree.scope allowGlobals (.name function)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assertFreeVars read.val name expected tail.val,
        .assertFreeVars shape read.property tail.property⟩
    else if let some ⟨(function, name), shape⟩ := cellVarsTest? test then
      let read ← lowerExprWith tree.scope allowGlobals (.name function)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assertCellVars read.val name tail.val, .assertCellVars shape read.property tail.property⟩
    else if let some ⟨(function, name), shape⟩ := codeNamesTest? test then
      let read ← lowerExprWith tree.scope allowGlobals (.name function)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assertCodeNames read.val name tail.val, .assertCodeNames shape read.property tail.property⟩
    else
      let target ← lowerExprWith tree.scope allowGlobals test
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assert target.val tail.val, .assert target.property tail.property⟩
  | .expression source :: rest => do
    if named : isNamedCall source = true then
      let ⟨.call callee arguments, prepared⟩ ← lowerExprWith tree.scope allowGlobals source
        | throw .bodyShape
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.discardCall callee arguments tail.val, .discardCall named prepared tail.property⟩
    else throw .bodyShape
  | .try_ body handlers otherwise [] :: rest => do
    if hasHandlers : handlers.isEmpty = false then
      let first ← trySuite tree.scope allowGlobals body
      let arms ← tryHandlers tree.scope allowGlobals handlers
      let normal ← trySuite tree.scope allowGlobals otherwise
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.tryExcept ⟨first.val, arms.val, normal.val⟩ tail.val,
        .tryExcept hasHandlers first.property arms.property normal.property tail.property⟩
    else throw .bodyShape
  | .pass :: rest => do
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨tail.val, .pass tail.property⟩
  | .nonlocalDecl _ :: rest => do
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨tail.val, .nonlocal tail.property⟩
  | .globalDecl _ :: rest => do
    unless allowGlobals do throw .bodyShape
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨tail.val, .global tail.property⟩
  | .classDef name bases body [] [] :: rest => do
    let path := tree.scope.context.path ++ [childIndex]
    match found : tree.children[childIndex]? with
    | none => throw (.scopeTree path)
    | some child =>
      match children : child.children with
      | [] =>
        if located : child.scope.context.path = path then
          let destination ← lowerSlot tree.scope name
          match checked : classPlan? tree.scope child.scope allowGlobals name bases body with
          | none => throw .bodyShape
          | some plan =>
            let tail ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
            return ⟨.defineClass destination.val plan tail.val,
              .defineClass found children located destination.property checked tail.property⟩
        else throw .bodyShape
      | [method] =>
        let some definition := classMethod? body | throw .bodyShape
        if located : method.scope.context.path = tree.scope.context.path ++ [childIndex, 0] ∧
            method.scope.context.kind = .function then
          let clear ← if checked : method.scope.context.containsYield = false then pure (PLift.up checked)
            else throw (.unsupportedGenerator method.scope.context.path)
          let destination ← lowerSlot tree.scope name
          let parameters ← checkParameters method.scope definition.parameters
          let some captures := Source.Closure.layout? tree.scope method.scope.captures
            | throw (.captureLayout method.scope.context.path)
          match checked : methodPlan? tree.scope child.scope allowGlobals name bases definition with
          | none => throw .bodyShape
          | some (plan, after) =>
            let code ← lowerOrdinaryBody method allowGlobals clear.down 0 definition.body
            let tail ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
            return ⟨.defineClassMethod destination.val plan after definition.name method.scope.context.path
              (frameLayout method.scope) parameters.val (captureOperands captures) code.val tail.val,
              .defineClassMethod found children definition located.1 located.2 destination.property checked
                parameters.property.1 parameters.property.2 captures code.property tail.property⟩
        else throw .bodyShape
      | _ => throw .bodyShape
  | .functionDef name declaration body [] none :: rest => do
    let path := tree.scope.context.path ++ [childIndex]
    match found : tree.children[childIndex]? with
    | none => throw (.scopeTree path)
    | some child =>
      if scopeMatches : child.scope.context.path = path ∧ child.scope.context.kind = .function then
        let childOrdinary ← if clear : child.scope.context.containsYield = false then
          pure (PLift.up clear)
        else throw (.unsupportedGenerator path)
        let destination ← lowerSlot tree.scope name
        let parameterSlots ← checkParameters child.scope declaration
        let some captures := Source.Closure.layout? tree.scope child.scope.captures | throw (.captureLayout path)
        let code ← lowerOrdinaryBody child allowGlobals childOrdinary.down 0 body
        let next ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
        return ⟨.closure destination.val path (frameLayout child.scope) parameterSlots.val
          (captureOperands captures) code.val next.val,
          .closure found scopeMatches.1 scopeMatches.2 destination.property parameterSlots.property.1
            parameterSlots.property.2 captures code.property next.property⟩
      else throw (.scopeTree path)
  | statement :: rest => do
    match found : mutation? tree.scope allowGlobals statement with
    | some mutation =>
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.mutate mutation tail.val, .mutate found tail.property⟩
    | none =>
      let some ⟨(name, value), assignment⟩ := assignment? statement | throw .bodyShape
      if declared : allowGlobals = true ∧ tree.scope.access name = some .declaredGlobal then
        let target ← lowerExprWith tree.scope allowGlobals value
        let next ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.assignGlobal name target.val next.val,
          .assignGlobal assignment declared.2 target.property next.property⟩
      else
        let destination ← lowerSlot tree.scope name
        let target ← lowerExprWith tree.scope allowGlobals value
        let next ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.assign destination.val target.val next.val,
          .assign assignment destination.property target.property next.property⟩
  | [] =>
    if complete : childIndex = tree.children.length then
      .ok ⟨.ret .none, .fallthrough ordinary complete⟩
    else .error (.scopeTree tree.scope.context.path)
termination_by body => sizeOf body
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have smaller := shape.body_lt; omega | have smaller := definition.body_lt; omega

end

public def lowerBodyWith (tree : ScopeTree) (allowGlobals : Bool) (childIndex : Nat)
    (body : List Source.Stmt) : Except Error {target // Translation tree childIndex body target} :=
  if ordinary : tree.scope.context.containsYield = false then
    lowerOrdinaryBody tree allowGlobals ordinary childIndex body
  else .error (.unsupportedGenerator tree.scope.context.path)

@[expose] public section

def lowerBody (tree : ScopeTree) := lowerBodyWith tree false

structure Compiled (source : Source.Module) where
  name : Name
  declaration : List Source.Parameter
  body : List Source.Stmt
  shape : source.body = [.functionDef name declaration body [] none]
  tree : ScopeTree
  moduleTree : ScopeTree
  analyzed : Source.analyze source = .ok moduleTree
  located : moduleTree.children = [tree]
  parameters : Parameters (frameLayout tree.scope)
  fixedPosition : declaration.all fixed = true
  parameterOrder : parameters.slots.map (parameterName tree.scope) = declaration.map Source.Parameter.name
  code : Code (frameLayout tree.scope)
  translated : Translation tree 0 body code

def Compiled.paths {source : Source.Module} (compiled : Compiled source) : List BlockPath :=
  compiled.tree.scope.context.path :: compiled.code.childPaths

def compile (source : Source.Module) : Except Error (Compiled source) :=
  match analyzed : Source.analyze source with
  | .error diagnostic => .error (.scope diagnostic)
  | .ok tree =>
    match shape : source.body, located : tree.children with
    | [.functionDef name declaration body [] none], [entry] => do
      let parameters ← checkParameters entry.scope declaration
      let code ← lowerBody entry 0 body
      return ⟨name, declaration, body, shape, entry, tree, analyzed, located, parameters.val,
        parameters.property.1, parameters.property.2, code.val, code.property⟩
    | _, _ => .error .moduleShape

end

end Silmaril.Languages.Python.Compile.Closure.Body

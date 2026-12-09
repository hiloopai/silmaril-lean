module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClosedGuard.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecimalLiteral.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListDisplay.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordTuple.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.KeywordCollector.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ImmediateLambda.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FixedKeywordCollector.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Generator.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LocalModules.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassSuiteInstance.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FunctionAttributeStore.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.InlineFunctionActual.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LiteralDoc.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NormalTry.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NumericArgument.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.StarredResidual.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextAssertion.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextSlice.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleChain.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleIdentity.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Unpack.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.Defs
public import Silmaril.Languages.Python.Core.Closure.ClassMethod.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TruthRaise.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.FunctionModule.Defs

/-! # Lower module function bindings and positional call sites

The module plan preserves ordering between definitions, assignments and
calls. Reads from a function's module scope retain the resolved name for
runtime lookup in the module's current namespace.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions

open Source (BlockPath Name Scope ScopeTree)
open Compile.Closure (frameLayout)
open Compile.Closure.Body (Code)
open Silmaril.Numeric.Ieee754 (F64)

inductive CallExpression : Source.Expr → Name → List (Source.ArgumentKind × Source.Expr) → Prop where
  | plain (name : Name) (arguments : List Source.Expr) :
      CallExpression (.call (.name name) arguments) name (arguments.map (.positional, ·))
  | tagged (name : Name) (arguments : List (Source.ArgumentKind × Source.Expr)) :
      CallExpression (.callWith (.name name) arguments) name arguments

def callExpression? : (source : Source.Expr) →
    Option {result : Name × List (Source.ArgumentKind × Source.Expr) // CallExpression source result.1 result.2}
  | .call (.name name) arguments => some ⟨(name, arguments.map (.positional, ·)), .plain name arguments⟩
  | .callWith (.name name) arguments => some ⟨(name, arguments), .tagged name arguments⟩
  | _ => none

inductive Placement where
  | discard
  | store (name : Name)
  | assertion

inductive CallSite : Source.Stmt → Placement → Name → List (Source.ArgumentKind × Source.Expr) → Prop where
  | discard {value callee arguments} (call : CallExpression value callee arguments) :
      CallSite (.expression value) .discard callee arguments
  | assign {source name value callee arguments} (binding : Binding source name value)
      (call : CallExpression value callee arguments) : CallSite source (.store name) callee arguments
  | assertion {condition callee arguments} (call : CallExpression condition callee arguments) :
      CallSite (.assert_ condition none) .assertion callee arguments

def callSite? : (source : Source.Stmt) →
    Option {result : Placement × Name × List (Source.ArgumentKind × Source.Expr) //
      CallSite source result.1 result.2.1 result.2.2}
  | .expression value =>
    (callExpression? value).map fun ⟨(name, arguments), call⟩ => ⟨(.discard, name, arguments), .discard call⟩
  | .assert_ condition none =>
    (callExpression? condition).map fun ⟨(name, arguments), call⟩ => ⟨(.assertion, name, arguments), .assertion call⟩
  | source => do
    let ⟨(target, value), binding⟩ ← binding? source
    let ⟨(name, arguments), call⟩ ← callExpression? value
    return ⟨(.store target, name, arguments), .assign binding call⟩

inductive Destination (scope : Scope) where
  | discard
  | store (name : Name) (reference : GlobalReference scope name)
  | assertion

def Destination.placement {scope : Scope} : Destination scope → Placement
  | .discard => .discard
  | .store name _ => .store name
  | .assertion => .assertion

inductive Error where
  | scope (diagnostic : Source.Diagnostic)
  | moduleScope
  | moduleClassProfile (name : Name)
  | scalar (error : ModuleEntry.Error)
  | functionBody (error : Compile.Closure.Body.Error)
  | functionScope (path : BlockPath)
  | argumentProfile
  | unresolvedGlobal (name : Name)
  deriving Repr

structure DictionaryBinding (scope : Scope) (statement : Source.Stmt) where
  name : Name
  source : Source.Expr
  test : Core.Module.Dictionary.Get
  binding : Binding statement name source
  checked : Dictionary.checkedGet? scope source = some test

def dictionaryBinding? (scope : Scope) (statement : Source.Stmt) : Option (DictionaryBinding scope statement) := do
  let ⟨(name, source), binding⟩ ← binding? statement
  match checked : Dictionary.checkedGet? scope source with
  | some test => some ⟨name, source, test, binding, checked⟩
  | none => none

inductive DictionaryClearSite (scope : Scope) : Source.Stmt → Option Name → Core.Module.Dictionary.Clear → Prop where
  | discard {source call} (checked : Dictionary.checkedClear? scope source = some call) :
      DictionaryClearSite scope (.expression source) none call
  | store {statement name source call} (binding : Binding statement name source)
      (reference : GlobalReference scope name) (checked : Dictionary.checkedClear? scope source = some call) :
      DictionaryClearSite scope statement (some name) call

def dictionaryClearSite? (scope : Scope) (statement : Source.Stmt) :
    Option {site : Option Name × Core.Module.Dictionary.Clear // DictionaryClearSite scope statement site.1 site.2} :=
  match statement with
  | .expression source =>
    match checked : Dictionary.checkedClear? scope source with
    | some call => some ⟨(none, call), .discard checked⟩
    | none => none
  | statement => do
    let ⟨(name, source), binding⟩ ← binding? statement
    let reference ← globalReference? scope name
    match checked : Dictionary.checkedClear? scope source with
    | some call => some ⟨(some name, call), .store binding reference checked⟩
    | none => none

def lowerDestination (scope : Scope) : (source : Placement) →
    Except Error {target : Destination scope // target.placement = source}
  | .discard => .ok ⟨.discard, rfl⟩
  | .assertion => .ok ⟨.assertion, rfl⟩
  | .store name => do
    let some reference := globalReference? scope name | throw (.unresolvedGlobal name)
    return ⟨.store name reference, rfl⟩

inductive ArgumentOperandTranslation (scope : Scope) : Source.Expr → Operand scope → Prop where
  | scalar {source operand} (translated : OperandTranslation scope source operand) :
      ArgumentOperandTranslation scope source operand
  | numeric {source result} (checked : NumericArgument.check source = some result) :
      ArgumentOperandTranslation scope source (result.operand scope)

def lowerArgumentOperand (scope : Scope) (source : Source.Expr) :
    Except ModuleEntry.Error {operand // ArgumentOperandTranslation scope source operand} :=
  match checked : NumericArgument.check source with
  | some result => .ok ⟨result.operand scope, .numeric checked⟩
  | none => (lowerOperand scope source).map fun operand => ⟨operand.val, .scalar operand.property⟩

inductive Positional (scope : Scope) :
    List (Source.ArgumentKind × Source.Expr) → List (Operand scope) → Prop where
  | nil : Positional scope [] []
  | cons {source operand rest targets} (first : ArgumentOperandTranslation scope source operand)
      (tail : Positional scope rest targets) :
      Positional scope ((.positional, source) :: rest) (operand :: targets)

def lowerArguments (scope : Scope) : (source : List (Source.ArgumentKind × Source.Expr)) →
    Except Error {target // Positional scope source target}
  | [] => .ok ⟨[], .nil⟩
  | (.positional, expression) :: rest => do
    let operand ← (lowerArgumentOperand scope expression).mapError .scalar
    let tail ← lowerArguments scope rest
    return ⟨operand.val :: tail.val, .cons operand.property tail.property⟩
  | _ => .error .argumentProfile

def flatTupleElementLiteral? : Source.Expr → Option Core.Module.TupleDispatch.Element
  | .text points => (Core.Text.ofPoints? points).map .text
  | source => (tupleScalar? source).map .scalar

inductive FlatTupleItem (scope : Scope) : Source.Expr → Core.Closure.GlobalTupleItem → Prop where
  | literal {source value} (checked : flatTupleElementLiteral? source = some value) :
      FlatTupleItem scope source (.literal value)
  | read (name : Name) (reference : GlobalReference scope name) :
      FlatTupleItem scope (.name name) (.global name)

def lowerFlatTupleItem (scope : Scope) : (source : Source.Expr) →
    Except Error {item // FlatTupleItem scope source item}
  | .name name => do
    let some reference := globalReference? scope name | throw (.unresolvedGlobal name)
    return ⟨.global name, .read name reference⟩
  | source =>
    match checked : flatTupleElementLiteral? source with
    | some value => .ok ⟨.literal value, .literal checked⟩
    | none => .error (.scalar .expressionProfile)

inductive FlatTupleItems (scope : Scope) :
    List Source.Expr → List Core.Closure.GlobalTupleItem → Prop where
  | nil : FlatTupleItems scope [] []
  | cons {source item rest items} (first : FlatTupleItem scope source item)
      (tail : FlatTupleItems scope rest items) :
      FlatTupleItems scope (source :: rest) (item :: items)

def lowerFlatTupleItems (scope : Scope) : (elements : List Source.Expr) →
    Except Error {items // FlatTupleItems scope elements items}
  | [] => .ok ⟨[], .nil⟩
  | element :: rest => do
    let head ← lowerFlatTupleItem scope element
    let tail ← lowerFlatTupleItems scope rest
    return ⟨head.val :: tail.val, .cons head.property tail.property⟩

inductive UpdateItemTranslation (scope : Scope) :
    Source.Expr → Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem → Prop where
  | element {source value} (checked : FlatTupleItem scope source value) :
      UpdateItemTranslation scope source (.element value)
  | list {source items} (checked : FlatTupleItems scope source items) :
      UpdateItemTranslation scope (.list_ source) (.sequence .list items)
  | tuple {source items} (checked : FlatTupleItems scope source items) :
      UpdateItemTranslation scope (.tuple source) (.sequence .tuple items)

def lowerUpdateItem (scope : Scope) : (source : Source.Expr) →
    Except Error {value // UpdateItemTranslation scope source value}
  | .list_ source => do
    let items ← lowerFlatTupleItems scope source
    return ⟨.sequence .list items.val, .list items.property⟩
  | .tuple source => do
    let items ← lowerFlatTupleItems scope source
    return ⟨.sequence .tuple items.val, .tuple items.property⟩
  | source => do
    let item ← lowerFlatTupleItem scope source
    return ⟨.element item.val, .element item.property⟩

inductive UpdateItemsTranslation (scope : Scope) :
    List Source.Expr → List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem) → Prop where
  | nil : UpdateItemsTranslation scope [] []
  | cons {source value sources items}
      (first : UpdateItemTranslation scope source value) (rest : UpdateItemsTranslation scope sources items) :
      UpdateItemsTranslation scope (source :: sources) (value :: items)

def lowerUpdateItems (scope : Scope) : (source : List Source.Expr) →
    Except Error {items // UpdateItemsTranslation scope source items}
  | [] => .ok ⟨[], .nil⟩
  | item :: rest => do
    let first ← lowerUpdateItem scope item
    let tail ← lowerUpdateItems scope rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩

def isSequenceDisplay : Source.Expr → Bool
  | .list_ _ | .tuple _ => true
  | _ => false

inductive CallValue (scope : Scope) where
  | scalar (operand : Operand scope)
  | intDivMod (op : Core.Closure.IntDivModOp) (numerator divisor : Int)
  | intTrueDiv (numerator divisor : Int)
  | floatDiv (operands : Core.Binary64.FloatOperands)
  | floatDivMod (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands)
  | mixedAdd (integer : Int) (floating : F64.Finite)
  | floatAdd (left right : F64.Finite)
  | floatSub (operands : Core.Binary64.FloatOperands)
  | floatMul (operands : Core.Binary64.FloatOperands)
  | float64 (value : F64.Finite)
  | reciprocalDyadic (value : F64.Finite)
  | tuple (items : List Core.Closure.GlobalTupleItem)
  | text (value : Core.Text)
  | textSlice (receiver : Core.Text) (bounds : Core.SliceBounds)

inductive FloatOperandsTranslation : Source.Expr → Source.Expr → Core.Binary64.FloatOperands → Prop where
  | intFloat {left right integer floating}
      (lhs : NumericArgument.integer? left = some integer) (rhs : DecimalCallLiteral right floating) :
      FloatOperandsTranslation left right (.intFloat integer floating)
  | floatInt {left right integer floating}
      (lhs : DecimalCallLiteral left floating) (rhs : NumericArgument.integer? right = some integer) :
      FloatOperandsTranslation left right (.floatInt floating integer)
  | floatFloat {left right first second}
      (lhs : DecimalCallLiteral left first) (rhs : DecimalCallLiteral right second) :
      FloatOperandsTranslation left right (.floatFloat first second)

def lowerFloatOperands? (left right : Source.Expr) :
    Option {operands // FloatOperandsTranslation left right operands} :=
  match lhs : NumericArgument.integer? left, lowerDecimalCallLiteral? right with
  | some integer, some floating =>
    some ⟨.intFloat integer floating.val, .intFloat lhs floating.property⟩
  | _, rightFloat =>
    match lowerDecimalCallLiteral? left, rightFloat, rhs : NumericArgument.integer? right with
    | some first, some second, _ =>
      some ⟨.floatFloat first.val second.val, .floatFloat first.property second.property⟩
    | some floating, none, some integer =>
      some ⟨.floatInt floating.val integer, .floatInt floating.property rhs⟩
    | _, _, _ => none

def intDivModSourceOp : Core.Closure.IntDivModOp → Source.BinaryOperator
  | .floorDiv => .floorDiv
  | .modulo => .modulo

def floatDivModOp : Core.Closure.IntDivModOp → Core.Binary64.FloatDivModOp
  | .floorDiv => .floorDiv
  | .modulo => .modulo

inductive CallValueTranslation (scope : Scope) : Source.Expr → CallValue scope → Prop where
  | scalar {source operand} (checked : ArgumentOperandTranslation scope source operand) :
      CallValueTranslation scope source (.scalar operand)
  | intDivMod {op left right numerator divisor}
      (lhs : NumericArgument.integer? left = some numerator) (rhs : NumericArgument.integer? right = some divisor) :
      CallValueTranslation scope (.binary (intDivModSourceOp op) left right) (.intDivMod op numerator divisor)
  | floatDivMod {op left right operands} (checked : FloatOperandsTranslation left right operands) :
      CallValueTranslation scope (.binary (intDivModSourceOp op) left right) (.floatDivMod (floatDivModOp op) operands)
  | intTrueDiv {left right numerator divisor}
      (lhs : NumericArgument.integer? left = some numerator) (rhs : NumericArgument.integer? right = some divisor) :
      CallValueTranslation scope (.binary .trueDiv left right) (.intTrueDiv numerator divisor)
  | floatDiv {left right operands} (checked : FloatOperandsTranslation left right operands) :
      CallValueTranslation scope (.binary .trueDiv left right) (.floatDiv operands)
  | intFloatAdd {left right integer floating}
      (lhs : NumericArgument.integer? left = some integer) (rhs : DecimalCallLiteral right floating) :
      CallValueTranslation scope (.binary .add left right) (.mixedAdd integer floating)
  | floatIntAdd {left right integer floating}
      (lhs : DecimalCallLiteral left floating) (rhs : NumericArgument.integer? right = some integer) :
      CallValueTranslation scope (.binary .add left right) (.mixedAdd integer floating)
  | floatAdd {left right first second}
      (lhs : DecimalCallLiteral left first) (rhs : DecimalCallLiteral right second) :
      CallValueTranslation scope (.binary .add left right) (.floatAdd first second)
  | floatSub {left right operands} (checked : FloatOperandsTranslation left right operands) :
      CallValueTranslation scope (.binary .sub left right) (.floatSub operands)
  | floatMul {left right operands} (checked : FloatOperandsTranslation left right operands) :
      CallValueTranslation scope (.binary .mul left right) (.floatMul operands)
  | float64 {source value} (literal : DecimalCallLiteral source value) :
      CallValueTranslation scope source (.float64 value)
  | reciprocalDyadic {left right base exponent value}
      (lhs : NumericArgument.integer? left = some base) (rhs : NumericArgument.integer? right = some exponent)
      (checked : Core.Binary64.reciprocalDyadic? base exponent = some value) :
      CallValueTranslation scope (.binary .pow left right) (.reciprocalDyadic value)
  | tuple {elements items} (checked : FlatTupleItems scope elements items) :
      CallValueTranslation scope (.tuple elements) (.tuple items)
  | text {points value} (checked : Core.Text.ofPoints? points = some value) :
      CallValueTranslation scope (.text points) (.text value)
  | textSlice {points start stop step receiver bounds}
      (text : Core.Text.ofPoints? points = some receiver)
      (bounded : TextSlice.bounds? start stop step = some bounds) :
      CallValueTranslation scope (.slice (.text points) start stop step) (.textSlice receiver bounds)

def lowerScalarCallValue (scope : Scope) (source : Source.Expr) :
    Except Error {value // CallValueTranslation scope source value} :=
  ((lowerArgumentOperand scope source).mapError .scalar).map fun operand =>
    ⟨.scalar operand.val, .scalar operand.property⟩

def lowerDivMod (scope : Scope) (op : Core.Closure.IntDivModOp) (left right : Source.Expr) :
    Except Error {value // CallValueTranslation scope (.binary (intDivModSourceOp op) left right) value} :=
  match lhs : NumericArgument.integer? left, rhs : NumericArgument.integer? right with
  | some numerator, some divisor => .ok ⟨.intDivMod op numerator divisor, .intDivMod lhs rhs⟩
  | _, _ =>
    match lowerFloatOperands? left right with
    | some operands => .ok ⟨.floatDivMod (floatDivModOp op) operands.val, .floatDivMod operands.property⟩
    | none => lowerScalarCallValue scope (.binary (intDivModSourceOp op) left right)

def lowerCallValue (scope : Scope) : (source : Source.Expr) →
    Except Error {value // CallValueTranslation scope source value}
  | .tuple elements =>
    (lowerFlatTupleItems scope elements).map fun items => ⟨.tuple items.val, .tuple items.property⟩
  | .binary .floorDiv left right => lowerDivMod scope .floorDiv left right
  | .binary .modulo left right => lowerDivMod scope .modulo left right
  | .binary .pow left right =>
    match lhs : NumericArgument.integer? left, rhs : NumericArgument.integer? right with
    | some base, some exponent =>
      match checked : Core.Binary64.reciprocalDyadic? base exponent with
      | some value => .ok ⟨.reciprocalDyadic value, .reciprocalDyadic lhs rhs checked⟩
      | none => lowerScalarCallValue scope (.binary .pow left right)
    | _, _ => lowerScalarCallValue scope (.binary .pow left right)
  | .binary .trueDiv left right =>
    match lhs : NumericArgument.integer? left, rhs : NumericArgument.integer? right with
    | some numerator, some divisor => .ok ⟨.intTrueDiv numerator divisor, .intTrueDiv lhs rhs⟩
    | _, _ =>
      match lowerFloatOperands? left right with
      | some operands => .ok ⟨.floatDiv operands.val, .floatDiv operands.property⟩
      | none => .error (.scalar .expressionProfile)
  | .binary .add left right =>
    match lhs : NumericArgument.integer? left, lowerDecimalCallLiteral? right with
    | some integer, some floating => .ok ⟨.mixedAdd integer floating.val, .intFloatAdd lhs floating.property⟩
    | _, rightFloat =>
      match lowerDecimalCallLiteral? left, rightFloat, rhs : NumericArgument.integer? right with
      | some first, some second, _ => .ok ⟨.floatAdd first.val second.val, .floatAdd first.property second.property⟩
      | some floating, none, some integer => .ok ⟨.mixedAdd integer floating.val, .floatIntAdd floating.property rhs⟩
      | _, _, _ => lowerScalarCallValue scope (.binary .add left right)
  | .binary .sub left right =>
    match lowerFloatOperands? left right with
    | some operands => .ok ⟨.floatSub operands.val, .floatSub operands.property⟩
    | none => lowerScalarCallValue scope (.binary .sub left right)
  | .binary .mul left right =>
    match lowerFloatOperands? left right with
    | some operands => .ok ⟨.floatMul operands.val, .floatMul operands.property⟩
    | none => lowerScalarCallValue scope (.binary .mul left right)
  | .text points =>
    match checked : Core.Text.ofPoints? points with
    | some value => .ok ⟨.text value, .text checked⟩
    | none => .error (.scalar .expressionProfile)
  | .slice (.text points) start stop step =>
    match text : Core.Text.ofPoints? points with
    | none => .error (.scalar .expressionProfile)
    | some receiver =>
      match bounded : TextSlice.bounds? start stop step with
      | some bounds => .ok ⟨.textSlice receiver bounds, .textSlice text bounded⟩
      | none => .error (.scalar .expressionProfile)
  | source =>
    match lowerDecimalCallLiteral? source with
    | some literal => .ok ⟨.float64 literal.val, .float64 literal.property⟩
    | none => lowerScalarCallValue scope source

inductive PositionalValues (scope : Scope) :
    List (Source.ArgumentKind × Source.Expr) → List (CallValue scope) → Prop where
  | nil : PositionalValues scope [] []
  | cons {source value rest values} (first : CallValueTranslation scope source value)
      (tail : PositionalValues scope rest values) :
      PositionalValues scope ((.positional, source) :: rest) (value :: values)

def lowerCallValues (scope : Scope) : (source : List (Source.ArgumentKind × Source.Expr)) →
    Except Error {values // PositionalValues scope source values}
  | [] => .ok ⟨[], .nil⟩
  | (.positional, source) :: rest => do
    let value ← lowerCallValue scope source
    let tail ← lowerCallValues scope rest
    return ⟨value.val :: tail.val, .cons value.property tail.property⟩
  | _ => .error .argumentProfile

structure ImmediateLambdaPlan (scope : Scope) where
  definition : ImmediateLambda.Definition
  arguments : List (CallValue scope)
  expected : CallValue scope

def immediateLambda? (tree : ScopeTree) (index : Nat) (statement : Source.Stmt) :
    Option (ImmediateLambdaPlan tree.scope) := do
  let site ← ImmediateLambda.site? statement
  let definition ← ImmediateLambda.definition? tree index site
  let arguments ← (lowerCallValues tree.scope site.inputs).toOption
  let expected ← (lowerCallValue tree.scope site.expected).toOption
  return ⟨definition, arguments.val, expected.val⟩

def exactIntActual? : Source.ArgumentKind × Source.Expr → Option Int
  | (.positional, expression) => integerLiteral? expression
  | _ => none

/-- A named nested call can expand one final closed tuple of exact integers.
Keep the original operand expressions in order. No dynamic iterable,
keyword, or observable tuple construction is admitted. -/
def literalTupleExpansion? (arguments : List (Source.ArgumentKind × Source.Expr)) :
    Option (List (Source.ArgumentKind × Source.Expr)) := do
  let some (.unpackIterable, .tuple items) := arguments.getLast? | none
  let flat := arguments.dropLast ++ items.map (.positional, ·)
  if flat.length ≤ 4 && flat.all (fun argument => (exactIntActual? argument).isSome) then some flat else none

inductive CallTargetExpression : Source.Expr → Source.Expr → List (Source.ArgumentKind × Source.Expr) → Prop where
  | plain (callee : Source.Expr) (arguments : List Source.Expr) :
      CallTargetExpression (.call callee arguments) callee (arguments.map (.positional, ·))
  | tagged (callee : Source.Expr) (arguments : List (Source.ArgumentKind × Source.Expr)) :
      CallTargetExpression (.callWith callee arguments) callee arguments

def callTargetExpression? : (source : Source.Expr) →
    Option {parts : Source.Expr × List (Source.ArgumentKind × Source.Expr) //
      CallTargetExpression source parts.1 parts.2}
  | .call callee arguments => some ⟨(callee, arguments.map (.positional, ·)), .plain callee arguments⟩
  | .callWith callee arguments => some ⟨(callee, arguments), .tagged callee arguments⟩
  | _ => none

inductive CallTargetSite : Source.Stmt → Placement → Source.Expr → List (Source.ArgumentKind × Source.Expr) → Prop where
  | discard {value callee arguments} (call : CallTargetExpression value callee arguments) :
      CallTargetSite (.expression value) .discard callee arguments
  | assign {statement name value callee arguments} (binding : Binding statement name value)
      (call : CallTargetExpression value callee arguments) : CallTargetSite statement (.store name) callee arguments
  | assertion {value callee arguments} (call : CallTargetExpression value callee arguments) :
      CallTargetSite (.assert_ value none) .assertion callee arguments

def callTargetSite? : (statement : Source.Stmt) →
    Option {parts : Placement × Source.Expr × List (Source.ArgumentKind × Source.Expr) //
      CallTargetSite statement parts.1 parts.2.1 parts.2.2}
  | .expression value =>
    (callTargetExpression? value).map fun ⟨(callee, arguments), call⟩ => ⟨(.discard, callee, arguments), .discard call⟩
  | .assert_ value none =>
    (callTargetExpression? value).map fun ⟨(callee, arguments), call⟩ => ⟨(.assertion, callee, arguments), .assertion call⟩
  | statement => do
    let ⟨(name, value), binding⟩ ← binding? statement
    let ⟨(callee, arguments), call⟩ ← callTargetExpression? value
    return ⟨(.store name, callee, arguments), .assign binding call⟩

def CallTargetSite.discardNullary? {statement callee} :
    (target : Placement) → (arguments : List (Source.ArgumentKind × Source.Expr)) →
    CallTargetSite statement target callee arguments → Option (PLift (CallTargetSite statement .discard callee []))
  | .discard, [], site => some ⟨site⟩
  | _, _, _ => none

inductive ClosureReceiverForm where
  | name | call | callWith
  deriving DecidableEq

/-- A standalone closure observation reads a name or calls it with no arguments.
Both source call encodings lower to the same invocation. -/
structure ClosureReceiver (scope : Scope) where
  name : Name
  reference : GlobalReference scope name
  form : ClosureReceiverForm

def ClosureReceiver.source {scope : Scope} (receiver : ClosureReceiver scope) : Source.Expr :=
  let name := Source.Expr.name receiver.name
  .attribute (match receiver.form with | .name => name | .call => .call name [] | .callWith => .callWith name [])
    "__closure__"

def closureReceiver? (scope : Scope) : (source : Source.Expr) →
    Option {receiver : ClosureReceiver scope // receiver.source = source}
  | .attribute (.name name) "__closure__" => do
    let reference ← globalReference? scope name
    return ⟨⟨name, reference, .name⟩, rfl⟩
  | .attribute (.call (.name name) []) "__closure__" => do
    let reference ← globalReference? scope name
    return ⟨⟨name, reference, .call⟩, rfl⟩
  | .attribute (.callWith (.name name) []) "__closure__" => do
    let reference ← globalReference? scope name
    return ⟨⟨name, reference, .callWith⟩, rfl⟩
  | _ => none

/-- The source certificate retains the actual index expression. The class
projection, if requested, runs only after subscription has returned a cell. -/
inductive ClosureObservation (scope : Scope) where
  | tuple (receiver : ClosureReceiver scope)
  | indexed (receiver : ClosureReceiver scope) (input : Source.Expr) (key : CallValue scope)
      (checked : CallValueTranslation scope input key) (exactClass : Bool)

def ClosureObservation.source {scope : Scope} : ClosureObservation scope → Source.Expr
  | .tuple receiver => receiver.source
  | .indexed receiver input _ _ exactClass =>
    let element := Source.Expr.subscript receiver.source input
    if exactClass then .attribute element "__class__" else element

def closureObservation? (scope : Scope) : (source : Source.Expr) →
    Option {read : ClosureObservation scope // read.source = source}
  | .attribute (.subscript tuple input) "__class__" => do
    let ⟨receiver, same⟩ ← closureReceiver? scope tuple
    let key ← (lowerCallValue scope input).toOption
    return ⟨.indexed receiver input key.val key.property true, by simp [ClosureObservation.source, same]⟩
  | .subscript tuple input => do
    let ⟨receiver, same⟩ ← closureReceiver? scope tuple
    let key ← (lowerCallValue scope input).toOption
    return ⟨.indexed receiver input key.val key.property false, by simp [ClosureObservation.source, same]⟩
  | source => do
    let ⟨receiver, same⟩ ← closureReceiver? scope source
    return ⟨.tuple receiver, same⟩

structure ClosureBinding (scope : Scope) (statement : Source.Stmt) where
  name : Name
  read : ClosureObservation scope
  binding : Binding statement name read.source

def closureBinding? (scope : Scope) (statement : Source.Stmt) : Option (ClosureBinding scope statement) := do
  let ⟨(name, source), binding⟩ ← binding? statement
  let ⟨read, same⟩ ← closureObservation? scope source
  return ⟨name, read, same.symm ▸ binding⟩

inductive AttributeReceiver (scope : Scope) where
  | global (name : Name) (reference : GlobalReference scope name)
  | display (source : List (Option Source.Expr × Source.Expr)) (entries : List Core.Module.Dictionary.Entry)
      (checked : source.mapM Dictionary.entry? = some entries)

def AttributeReceiver.source {scope : Scope} : AttributeReceiver scope → Source.Expr
  | .global name _ => .name name
  | .display source _ _ => .dictionary source

def dictionaryViewMethod (field : Name) : Bool :=
  match Core.Module.Dictionary.method? field with
  | some .keys | some .values | some .items => true
  | _ => false

structure AttributeRead (scope : Scope) where
  receiver : AttributeReceiver scope
  field : Name
  readable : match receiver with
    | .global .. => field = Core.Closure.Iterator.nextAttribute ∨
        (Core.Module.Dictionary.method? field).isSome = true ∨ Core.Closure.Class.readable field = true ∨
        field = Core.Closure.ClassMethod.getAttribute
    | .display .. => dictionaryViewMethod field = true

def AttributeRead.source {scope : Scope} (read : AttributeRead scope) : Source.Expr :=
  .attribute read.receiver.source read.field

def attributeReadIn? (scope : Scope) (receivers : List Name) (explicitClassMethod : Bool) :
    (source : Source.Expr) →
    Option {read : AttributeRead scope // read.source = source}
  | .attribute (.name receiver) field => do
    let reference ← globalReference? scope receiver
    if exact : field = Core.Closure.Iterator.nextAttribute then
      some ⟨⟨.global receiver reference, field, .inl exact⟩, rfl⟩
    else if method : (Core.Module.Dictionary.method? field).isSome = true then
      some ⟨⟨.global receiver reference, field, .inr (.inl method)⟩, rfl⟩
    else if exact : explicitClassMethod = true ∧ field = Core.Closure.ClassMethod.getAttribute then
      some ⟨⟨.global receiver reference, field, .inr (.inr (.inr exact.2))⟩, rfl⟩
    else
      guard (receivers.contains receiver)
      if readable : Core.Closure.Class.readable field = true then
        some ⟨⟨.global receiver reference, field, .inr (.inr (.inl readable))⟩, rfl⟩
      else none
  | .attribute (.dictionary source) field =>
    if method : dictionaryViewMethod field = true then
      match checked : source.mapM Dictionary.entry? with
      | some entries => some ⟨⟨.display source entries checked, field, method⟩, rfl⟩
      | none => none
    else none
  | _ => none

def attributeRead? (scope : Scope) (receivers : List Name) (source : Source.Expr) :
    Option {read : AttributeRead scope // read.source = source} :=
  attributeReadIn? scope receivers false source

def classMethodChainSite? (scope : Scope) {statement : Source.Stmt} {source : Source.Expr}
    {target : Placement} {outer : List (Source.ArgumentKind × Source.Expr)}
    (site : CallTargetSite statement target source outer) :
    Option {parts : AttributeRead scope × List (Source.ArgumentKind × Source.Expr) //
      CallTargetSite statement .discard source [] ∧ CallTargetExpression source parts.1.source parts.2 ∧
      parts.1.field = Core.Closure.ClassMethod.getAttribute} := do
  let checked ← CallTargetSite.discardNullary? target outer site
  let ⟨(accessor, arguments), call⟩ ← callTargetExpression? source
  let ⟨read, same⟩ ← attributeReadIn? scope [] true accessor
  if exact : read.field = Core.Closure.ClassMethod.getAttribute then
    some ⟨(read, arguments), checked.down, same.symm ▸ call, exact⟩
  else none

inductive DictionaryInput where
  | global (name : Name)
  | display (entries : List Core.Module.Dictionary.Entry)

def listDisplayItem? :
    Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem →
      Option (Core.Closure.ListDisplayItem Core.Closure.GlobalTupleItem)
  | .element item => some (.item item)
  | .sequence .list items => some (.child items)
  | .sequence .tuple _ => none

inductive SequenceReceiver (scope : Scope) where
  | global (name : Name) (reference : GlobalReference scope name)
  | list (items : List Core.Closure.GlobalTupleItem)
  | nestedList (items : List (Core.Closure.ListDisplayItem Core.Closure.GlobalTupleItem))
  | tuple (items : List Core.Closure.GlobalTupleItem)

inductive SequenceReceiverTranslation (scope : Scope) : Source.Expr → SequenceReceiver scope → Prop where
  | global {name} (reference : GlobalReference scope name) :
      SequenceReceiverTranslation scope (.name name) (.global name reference)
  | list {elements items} (checked : FlatTupleItems scope elements items) :
      SequenceReceiverTranslation scope (.list_ elements) (.list items)
  | nestedList {elements encoded items} (checked : UpdateItemsTranslation scope elements encoded)
      (listItems : encoded.mapM listDisplayItem? = some items) :
      SequenceReceiverTranslation scope (.list_ elements) (.nestedList items)
  | tuple {elements items} (checked : FlatTupleItems scope elements items) :
      SequenceReceiverTranslation scope (.tuple elements) (.tuple items)

def lowerSequenceReceiver (scope : Scope) : (source : Source.Expr) →
    Except Error {receiver // SequenceReceiverTranslation scope source receiver}
  | .name name => do
    let some reference := globalReference? scope name | throw (.unresolvedGlobal name)
    return ⟨.global name reference, .global reference⟩
  | .list_ elements => do
    if elements.any isSequenceDisplay then
      let encoded ← lowerUpdateItems scope elements
      match checked : encoded.val.mapM listDisplayItem? with
      | some items => return ⟨.nestedList items, .nestedList encoded.property checked⟩
      | none => throw (.scalar .expressionProfile)
    else
      let items ← lowerFlatTupleItems scope elements
      return ⟨.list items.val, .list items.property⟩
  | .tuple elements => do
    let items ← lowerFlatTupleItems scope elements
    return ⟨.tuple items.val, .tuple items.property⟩
  | _ => .error (.scalar .expressionProfile)

structure SequenceRead (scope : Scope) where
  receiver : SequenceReceiver scope
  index : CallValue scope

inductive SequenceReadTranslation (scope : Scope) : Source.Expr → SequenceRead scope → Prop where
  | index {source input receiver index}
      (target : SequenceReceiverTranslation scope source receiver)
      (key : CallValueTranslation scope input index) :
      SequenceReadTranslation scope (.subscript source input) ⟨receiver, index⟩

def lowerSequenceRead (scope : Scope) : (source : Source.Expr) →
    Except Error {read // SequenceReadTranslation scope source read}
  | .subscript receiver index => do
    let target ← lowerSequenceReceiver scope receiver
    let key ← lowerCallValue scope index
    return ⟨⟨target.val, key.val⟩, .index target.property key.property⟩
  | _ => .error (.scalar .expressionProfile)

inductive SequenceReadStatement (scope : Scope) : Source.Stmt → Destination scope → SequenceRead scope → Prop where
  | discard {source read} (checked : SequenceReadTranslation scope source read) :
      SequenceReadStatement scope (.expression source) .discard read
  | store {statement name source read} (binding : Binding statement name source)
      (reference : GlobalReference scope name) (checked : SequenceReadTranslation scope source read) :
      SequenceReadStatement scope statement (.store name reference) read

def sequenceReadStatement? (scope : Scope) (statement : Source.Stmt) :
    Option {checked : Destination scope × SequenceRead scope //
      SequenceReadStatement scope statement checked.1 checked.2} := do
  if let some ⟨(name, source), binding⟩ := binding? statement then
    -- Keep the existing checked paths for a folded read and a dictionary read.
    let read ← (lowerSequenceRead scope source).toOption
    guard (!(lowerOperand scope source).isOk)
    let reference ← globalReference? scope name
    return ⟨(.store name reference, read.val), .store binding reference read.property⟩
  else
    match form : statement with
    | .expression source =>
      let read ← (lowerSequenceRead scope source).toOption
      return ⟨(.discard, read.val), form.symm ▸ .discard read.property⟩
    | _ => none

abbrev FlatListMethod := Core.Closure.FlatListMethod

def flatListMethod? : Name → Option FlatListMethod
  | "append" => some .append
  | "extend" => some .extend
  | _ => none

def isListDisplay : Source.Expr → Bool
  | .list_ _ => true
  | _ => false

inductive ListCallInput (scope : Scope) where
  | value (operand : CallValue scope)
  | display (operand : SequenceReceiver scope)

inductive ListCallInputTranslation (scope : Scope) : Source.Expr → ListCallInput scope → Prop where
  | value {source operand} (checked : CallValueTranslation scope source operand) :
      ListCallInputTranslation scope source (.value operand)
  | display {elements operand} (checked : SequenceReceiverTranslation scope (.list_ elements) operand) :
      ListCallInputTranslation scope (.list_ elements) (.display operand)

def lowerListCallInput (scope : Scope) : (source : Source.Expr) →
    Except Error {input // ListCallInputTranslation scope source input}
  | .list_ elements => do
    let operand ← lowerSequenceReceiver scope (.list_ elements)
    return ⟨.display operand.val, .display operand.property⟩
  | source => do
    let operand ← lowerCallValue scope source
    return ⟨.value operand.val, .value operand.property⟩

inductive FlatListAction (scope : Scope) where
  | bind (name : Name) (reference : GlobalReference scope name) (display : SequenceReceiver scope)
  | bindRange (name : Name) (reference : GlobalReference scope name) (inputs : List Int)
  | equal (left right : SequenceReceiver scope)
  | call (destination : Destination scope) (method : FlatListMethod) (receiver : Name)
      (reference : GlobalReference scope receiver) (argument : ListCallInput scope)

inductive FlatListTranslation (scope : Scope) : Source.Stmt → FlatListAction scope → Prop where
  | bind {statement name source reference display}
      (binding : Binding statement name (.list_ source))
      (checked : SequenceReceiverTranslation scope (.list_ source) display) :
      FlatListTranslation scope statement (.bind name reference display)
  | bindRange {statement source inner name reference arguments inputs}
      (binding : Binding statement name source)
      (outer : CallExpression source "list" [(.positional, inner)])
      (range : CallExpression inner "range" arguments)
      (listRead : GlobalReference scope "list") (rangeRead : GlobalReference scope "range")
      (checked : arguments.mapM exactIntActual? = some inputs) (bounded : inputs.length ≤ 3) :
      FlatListTranslation scope statement (.bindRange name reference inputs)
  | equal {left right lhs rhs}
      (first : SequenceReceiverTranslation scope left lhs) (second : SequenceReceiverTranslation scope right rhs)
      (display : (isListDisplay left || isListDisplay right) = true) :
      FlatListTranslation scope (.assert_ (.comparison left [(.eq, right)]) none) (.equal lhs rhs)
  | call {statement target receiver field input destination method reference argument}
      (site : CallTargetSite statement target (.attribute (.name receiver) field) [(.positional, input)])
      (placed : destination.placement = target) (stock : flatListMethod? field = some method)
      (checked : ListCallInputTranslation scope input argument) :
      FlatListTranslation scope statement (.call destination method receiver reference argument)

def flatRangeListBinding? (scope : Scope) (statement : Source.Stmt) :
    Option {action // FlatListTranslation scope statement action} := do
  let ⟨(name, source), binding⟩ ← binding? statement
  let ⟨("list", [(.positional, inner)]), outer⟩ ← callExpression? source | none
  let ⟨("range", arguments), range⟩ ← callExpression? inner | none
  let reference ← globalReference? scope name
  let listRead ← globalReference? scope "list"
  let rangeRead ← globalReference? scope "range"
  match checked : arguments.mapM exactIntActual? with
  | some inputs =>
    if bounded : inputs.length ≤ 3 then
      return ⟨.bindRange name reference inputs,
        .bindRange binding outer range listRead rangeRead checked bounded⟩
    else none
  | none => none

def flatListAction? (scope : Scope) (instances : List Name) (statement : Source.Stmt) :
    Option {action // FlatListTranslation scope statement action} := do
  if let some ⟨(name, .list_ elements), binding⟩ := binding? statement then
    let reference ← globalReference? scope name
    let display ← (lowerSequenceReceiver scope (.list_ elements)).toOption
    return ⟨.bind name reference display.val, .bind binding display.property⟩
  else if let some checked := flatRangeListBinding? scope statement then return checked
  else
    match form : statement with
    | .assert_ (.comparison left [(.eq, right)]) none =>
      if display : (isListDisplay left || isListDisplay right) = true then
        guard (!(lowerStatements scope [statement]).isOk)
        let lhs ← (lowerSequenceReceiver scope left).toOption
        let rhs ← (lowerSequenceReceiver scope right).toOption
        match lhs.val, rhs.val with
        | .tuple _, _ | _, .tuple _ => none
        | _, _ => return ⟨.equal lhs.val rhs.val, form.symm ▸ .equal lhs.property rhs.property display⟩
      else none
    | _ =>
      let ⟨(target, .attribute (.name receiver) field, [(.positional, input)]), site⟩ ←
        callTargetSite? statement | none
      guard (!instances.contains receiver)
      let reference ← globalReference? scope receiver
      let destination ← (lowerDestination scope target).toOption
      let argument ← (lowerListCallInput scope input).toOption
      match stock : flatListMethod? field with
      | some method => return ⟨.call destination.val method receiver reference argument.val,
          .call site destination.property stock argument.property⟩
      | none => none

abbrev SetOperator := Core.Module.StockSet.Algebra

def setOperator? : Source.BinaryOperator → Option SetOperator
  | .sub => some .difference
  | .bitAnd => some .intersection
  | .bitOr => some .union
  | .bitXor => some .symmetricDifference
  | _ => none

/-- Keep closed scalar subtraction with a literal None in the scalar profile.
Live set and view operands still reach the set-algebra fallback. -/
def scalarNoneSubtraction : Source.BinaryOperator → Source.Expr → Source.Expr → Bool
  | .sub, .none_, other | .sub, other, .none_ =>
    (exactScalarLiteral? other).isSome || (decimalCallLiteral? other).isSome
  | _, _, _ => false

inductive SetOperand (scope : Scope) where
  | display (items : List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem))
  | value (operand : CallValue scope)
  | call (name : Name) (reference : GlobalReference scope name) (arguments : List (CallValue scope))
  | attributeCall (read : AttributeRead scope) (arguments : List (CallValue scope))

inductive SetOperandTranslation (scope : Scope) : Source.Expr → SetOperand scope → Prop where
  | display {elements items} (checked : UpdateItemsTranslation scope elements items) :
      SetOperandTranslation scope (.set_ elements) (.display items)
  | value {source operand} (checked : CallValueTranslation scope source operand) :
      SetOperandTranslation scope source (.value operand)
  | call {source name arguments reference operands}
      (shape : CallExpression source name arguments) (checked : PositionalValues scope arguments operands) :
      SetOperandTranslation scope source (.call name reference operands)
  | attributeCall {source arguments read operands}
      (shape : CallTargetExpression source read.source arguments)
      (checked : PositionalValues scope arguments operands) :
      SetOperandTranslation scope source (.attributeCall read operands)

def lowerSetOperand (scope : Scope) (receivers : List Name) : (source : Source.Expr) →
    Except Error {operand // SetOperandTranslation scope source operand}
  | .set_ elements => do
    let items ← lowerUpdateItems scope elements
    return ⟨.display items.val, .display items.property⟩
  | source => do
    if let some ⟨(name, arguments), shape⟩ := callExpression? source then
      let some reference := globalReference? scope name | throw (.unresolvedGlobal name)
      let operands ← lowerCallValues scope arguments
      return ⟨.call name reference operands.val, .call shape operands.property⟩
    else if let some ⟨(callee, arguments), shape⟩ := callTargetExpression? source then
      let some ⟨read, same⟩ := attributeRead? scope receivers callee | throw (.scalar .expressionProfile)
      let operands ← lowerCallValues scope arguments
      return ⟨.attributeCall read operands.val, .attributeCall (same.symm ▸ shape) operands.property⟩
    else
      let operand ← lowerCallValue scope source
      return ⟨.value operand.val, .value operand.property⟩

inductive CallArgument (scope : Scope) where
  | iterRange (inputs : List Int)
  | iterListDisplay (items : List Core.Closure.GlobalTupleItem)
  | iterTuple (items : List Core.Module.TupleDispatch.Element)
  | iterText (value : Core.Text)
  | dictionaryKeysList (receiver : Name)
  | explicitRangeList (inputs : List Int)
  | explicitRangeListStop (stop : Name)
  | callRangeStop (callee stop following : Name)
  | value (operand : CallValue scope)
  | dictionaryGet (test : Core.Module.Dictionary.Get)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry)
  | flatListDisplay (items : List Core.Closure.GlobalTupleItem)
  | listIntIndex (name : Name) (reference : GlobalReference scope name) (index : Int)
  | setAlgebra (operator : SetOperator) (left right : SetOperand scope)
  | setDisplay (items : List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem))
  | updateSequence (value : Core.Module.Dictionary.UpdateSequence Core.Closure.GlobalTupleItem)
  | dictionaryMembership (negated : Bool) (key receiver : CallValue scope)
  | dictionaryNot (operand : DictionaryInput)
  | callDictionary (name : Name) (reference : GlobalReference scope name)
      (entries : List Core.Module.Dictionary.Entry)
  | call (name : Name) (reference : GlobalReference scope name) (arguments : List (CallValue scope))
  | nullaryInteger (plan : NullaryIntegerActual.Plan) (reference : GlobalReference scope plan.callee)
  | chainedNullary (factory : Name) (reference : GlobalReference scope factory)
  | callIndex (name : Name) (reference : GlobalReference scope name) (argument key : CallValue scope)
  | attribute (read : AttributeRead scope)
  | attributeCall (read : AttributeRead scope) (arguments : List (CallValue scope))
  | callAttribute (name : Name) (reference : GlobalReference scope name)
      (read : AttributeRead scope) (arguments : List (CallValue scope))

inductive ArgumentTranslation (scope : Scope) : Source.Expr → CallArgument scope → Prop where
  | iterRange {source inner arguments inputs}
      (outer : CallExpression source "iter" [(.positional, inner)])
      (range : CallExpression inner "range" arguments)
      (iterRead : GlobalReference scope "iter") (rangeRead : GlobalReference scope "range")
      (checked : arguments.mapM exactIntActual? = some inputs) (bounded : inputs.length ≤ 3) :
      ArgumentTranslation scope source (.iterRange inputs)
  | dictionaryKeysList {source inner receiver}
      (outer : CallExpression source "list" [(.positional, inner)])
      (keys : CallTargetExpression inner (.attribute (.name receiver) "keys") [])
      (listRead : GlobalReference scope "list") (receiverRead : GlobalReference scope receiver) :
      ArgumentTranslation scope source (.dictionaryKeysList receiver)
  | iterText {source points value}
      (site : CallExpression source "iter" [(.positional, .text points)])
      (reference : GlobalReference scope "iter") (checked : Core.Text.ofPoints? points = some value) :
      ArgumentTranslation scope source (.iterText value)
  | iterTuple {source elements items}
      (site : CallExpression source "iter" [(.positional, .tuple elements)])
      (reference : GlobalReference scope "iter")
      (checked : elements.mapM Dictionary.atom? = some items) (bounded : items.length ≤ 16) :
      ArgumentTranslation scope source (.iterTuple items)
  | iterListDisplay {source elements items}
      (outer : CallExpression source "iter" [(.positional, .list_ elements)])
      (iterRead : GlobalReference scope "iter") (checked : FlatTupleItems scope elements items) :
      ArgumentTranslation scope source (.iterListDisplay items)
  | listRange {source inner arguments inputs}
      (outer : CallExpression source "list" [(.positional, inner)])
      (range : CallExpression inner "range" arguments)
      (listRead : GlobalReference scope "list") (rangeRead : GlobalReference scope "range")
      (checked : arguments.mapM exactIntActual? = some inputs) (bounded : inputs.length ≤ 3) :
      ArgumentTranslation scope source (.explicitRangeList inputs)
  | listRangeStop {source inner stop}
      (outer : CallExpression source "list" [(.positional, inner)])
      (range : CallExpression inner "range" [(.positional, .name stop)])
      (listRead : GlobalReference scope "list") (rangeRead : GlobalReference scope "range")
      (stopRead : GlobalReference scope stop) :
      ArgumentTranslation scope source (.explicitRangeListStop stop)
  | callRangeStop {source inner callee stop following}
      (outer : CallExpression source callee [(.positional, inner), (.positional, .name following)])
      (range : CallExpression inner "range" [(.positional, .name stop)])
      (calleeRead : GlobalReference scope callee) (rangeRead : GlobalReference scope "range")
      (stopRead : GlobalReference scope stop) (followingRead : GlobalReference scope following) :
      ArgumentTranslation scope source (.callRangeStop callee stop following)
  | dictionaryGet {source test} (checked : Dictionary.checkedGet? scope source = some test) :
      ArgumentTranslation scope source (.dictionaryGet test)
  | dictionaryDisplay {source entries} (checked : source.mapM Dictionary.entry? = some entries) :
      ArgumentTranslation scope (.dictionary source) (.dictionaryDisplay entries)
  | flatListDisplay {source items} (checked : FlatTupleItems scope source items) :
      ArgumentTranslation scope (.list_ source) (.flatListDisplay items)
  | listIntIndex {name source index} (reference : GlobalReference scope name)
      (literal : integerLiteral? source = some index) (bound : index.natAbs ≤ 64) :
      ArgumentTranslation scope (.subscript (.name name) source) (.listIntIndex name reference index)
  | setAlgebra {sourceOp operator left right lhs rhs}
      (op : setOperator? sourceOp = some operator)
      (first : SetOperandTranslation scope left lhs) (second : SetOperandTranslation scope right rhs) :
      ArgumentTranslation scope (.binary sourceOp left right) (.setAlgebra operator lhs rhs)
  | setDisplay {source items} (checked : UpdateItemsTranslation scope source items) :
      ArgumentTranslation scope (.set_ source) (.setDisplay items)
  | updateList {source items} (checked : UpdateItemsTranslation scope source items) :
      ArgumentTranslation scope (.list_ source) (.updateSequence ⟨.list, items⟩)
  | updateTuple {source items} (checked : UpdateItemsTranslation scope source items) :
      ArgumentTranslation scope (.tuple source) (.updateSequence ⟨.tuple, items⟩)
  | notDictionaryDisplay {source entries} (checked : source.mapM Dictionary.entry? = some entries) :
      ArgumentTranslation scope (.unary .not_ (.dictionary source)) (.dictionaryNot (.display entries))
  | notDictionaryName {name} (reference : GlobalReference scope name) :
      ArgumentTranslation scope (.unary .not_ (.name name)) (.dictionaryNot (.global name))
  | callDictionary {source name reference entries display}
      (shape : CallExpression source name [(.positional, .dictionary entries)])
      (checked : entries.mapM Dictionary.entry? = some display) :
      ArgumentTranslation scope source (.callDictionary name reference display)
  | dictionaryMembership {negated key receiver needle object}
      (first : CallValueTranslation scope key needle)
      (second : CallValueTranslation scope (.name receiver) object) :
      ArgumentTranslation scope (.comparison key [(if negated then .notIn else .in_, .name receiver)])
        (.dictionaryMembership negated needle object)
  | value {source operand} (translated : CallValueTranslation scope source operand) :
      ArgumentTranslation scope source (.value operand)
  | nullaryInteger {source plan} (checked : NullaryIntegerActual.check? source = some plan)
      (reference : GlobalReference scope plan.callee) : ArgumentTranslation scope source (.nullaryInteger plan reference)
  | call {source name arguments reference operands}
      (shape : CallExpression source name arguments) (translated : PositionalValues scope arguments operands) :
      ArgumentTranslation scope source (.call name reference operands)
  | literalTupleCall {source name arguments reference flattened operands}
      (shape : CallExpression source name arguments)
      (expanded : literalTupleExpansion? arguments = some flattened)
      (translated : PositionalValues scope flattened operands) :
      ArgumentTranslation scope source (.call name reference operands)
  | attribute (read : AttributeRead scope) :
      ArgumentTranslation scope read.source (.attribute read)
  | attributeCall {source arguments read operands}
      (shape : CallTargetExpression source read.source arguments) (translated : PositionalValues scope arguments operands) :
      ArgumentTranslation scope source (.attributeCall read operands)
  | callAttribute {source inner name reference read arguments operands}
      (outer : CallExpression source name [(.positional, inner)])
      (shape : CallTargetExpression inner read.source arguments)
      (method : (Core.Module.Dictionary.method? read.field).isSome = true)
      (translated : PositionalValues scope arguments operands) :
      ArgumentTranslation scope source (.callAttribute name reference read operands)
  | dictionaryCallIndex {receiver name reference input key argument index}
      (site : CallExpression receiver name [(.positional, input)]) (constructor : name = "dict")
      (first : CallValueTranslation scope input argument) (second : CallValueTranslation scope key index) :
      ArgumentTranslation scope (.subscript receiver key) (.callIndex name reference argument index)
  | dictionaryIndex {read : AttributeRead scope} {key operand}
      (method : read.field = Core.Module.Dictionary.getItemAttribute)
      (index : CallValueTranslation scope key operand) :
      ArgumentTranslation scope (.subscript read.receiver.source key) (.attributeCall read [operand])

inductive CallArguments (scope : Scope) :
    List (Source.ArgumentKind × Source.Expr) → List (CallArgument scope) → Prop where
  | nil : CallArguments scope [] []
  | cons {source argument rest targets} (first : ArgumentTranslation scope source argument)
      (tail : CallArguments scope rest targets) :
      CallArguments scope ((.positional, source) :: rest) (argument :: targets)

/-- Syntactic receiver candidates. Every operation still checks the live
receiver before using its profiled semantics. -/
structure ModuleReceivers where
  instances : List Name := []
  dictionaries : List Name := []
  localModules : List Name := []
  classes : List Name := []
  indexedLists : List Name := []
  mappingCollectors : List Name := []
  mappingTuples : List Name := []
  keywordOnlyCollectors : List Name := []
  assertionCollectors : List Name := []
  functionAttributes : List Name := []
  /-- An earlier checked setter publication site admits the bounded source
  assignment shape. It is not evidence about any reached binding. -/
  hasLinkedSetter : Bool := false
  /-- Source receivers of prior checked instance assignments; always reread live. -/
  setterReceivers : List Name := []
  /-- Results of checked nullary calls to class candidates, and their aliases.
  These are lowering hints, not facts about the object returned by a call. -/
  classInstances : List Name := []
  hasClassFieldStore : Bool := false
  /-- A checked getter publication allows a candidate comparison site, not a
  claim about the live member, receiver or owner. -/
  hasLinkedGetter : Bool := false
  /-- Own suite fields with a checked construction site, tracked through class aliases. -/
  classSuiteConstructs : List (Name × Name) := []

def ModuleReceivers.keep (receivers : ModuleReceivers) (test : Name → Bool) : ModuleReceivers :=
  ⟨receivers.instances.filter test, receivers.dictionaries.filter test, receivers.localModules.filter test,
    receivers.classes.filter test, receivers.indexedLists.filter test, receivers.mappingCollectors.filter test,
    receivers.mappingTuples.filter test, receivers.keywordOnlyCollectors.filter test,
    receivers.assertionCollectors.filter test, receivers.functionAttributes, receivers.hasLinkedSetter,
    receivers.setterReceivers.filter test, receivers.classInstances.filter test, receivers.hasClassFieldStore,
    receivers.hasLinkedGetter, receivers.classSuiteConstructs.filter (fun (owner, _) => test owner)⟩

/-- The pair is a source recognition hint only; neither an equality helper
nor the reached types can be inferred from these names. -/
def ModuleReceivers.liveNamePair? (receivers : ModuleReceivers) :
    (inputs : List (Source.ArgumentKind × Source.Expr)) →
    Option {names : Name × Name // inputs = [(.positional, .name names.1), (.positional, .name names.2)]}
  | [(.positional, .name left), (.positional, .name right)] =>
    if receivers.classInstances.contains left || receivers.classInstances.contains right then
      some ⟨(left, right), rfl⟩ else none
  | _ => none

inductive LiveActualTranslation (scope : Scope) : Source.Expr → LinkedDescriptor.LiveActual → Prop where
  | value {source item} (checked : FlatTupleItem scope source item) :
      LiveActualTranslation scope source (.value item)
  | field (receiver member : Name) (reference : GlobalReference scope receiver) :
      LiveActualTranslation scope (.attribute (.name receiver) member) (.field receiver member)

inductive LiveActuals (scope : Scope) : List (Source.ArgumentKind × Source.Expr) →
    List LinkedDescriptor.LiveActual → Prop where
  | nil : LiveActuals scope [] []
  | cons {source actual rest actuals} (head : LiveActualTranslation scope source actual)
      (tail : LiveActuals scope rest actuals) :
      LiveActuals scope ((.positional, source) :: rest) (actual :: actuals)

def lowerLiveActual (scope : Scope) (receivers : ModuleReceivers) : (source : Source.Expr) →
    Except Error {actual // LiveActualTranslation scope source actual}
  | .attribute (.name receiver) member => do
    unless (receivers.classInstances.contains receiver || receivers.classes.contains receiver) &&
        Core.Closure.Class.ownedScalarName member do throw (.scalar .expressionProfile)
    let some reference := globalReference? scope receiver | throw (.unresolvedGlobal receiver)
    return ⟨.field receiver member, .field receiver member reference⟩
  | source => do
    let checked ← lowerFlatTupleItem scope source
    return ⟨.value checked.val, .value checked.property⟩

def lowerLiveActuals (scope : Scope) (receivers : ModuleReceivers) :
    (sources : List (Source.ArgumentKind × Source.Expr)) → Except Error {actuals // LiveActuals scope sources actuals}
  | [] => .ok ⟨[], .nil⟩
  | (.positional, source) :: rest => do
    let first ← lowerLiveActual scope receivers source
    let tail ← lowerLiveActuals scope receivers rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩
  | _ => .error .argumentProfile

def ModuleReceivers.afterLoop {scope : Scope} (receivers : ModuleReceivers) (code : TupleFor.Code scope) : ModuleReceivers :=
  receivers.keep fun name => !TupleFor.mayWrite name code

def ModuleReceivers.afterResidual (receivers : ModuleReceivers) (names : StarredResidual.TargetNames) : ModuleReceivers :=
  let writes := names.before ++ names.starred :: names.after
  receivers.keep fun name => !writes.contains name

def lowerDictionaryMembership (scope : Scope) (negated : Bool) (key : Source.Expr) (receiver : Name) :
    Except Error {argument // ArgumentTranslation scope
      (.comparison key [(if negated then .notIn else .in_, .name receiver)]) argument} := do
  let first ← lowerCallValue scope key
  let second ← lowerCallValue scope (.name receiver)
  return ⟨.dictionaryMembership negated first.val second.val,
    .dictionaryMembership (negated := negated) first.property second.property⟩

def lowerSetAlgebra (scope : Scope) (receivers : ModuleReceivers)
    (op : Source.BinaryOperator) (left right : Source.Expr) :
    Except Error {argument // ArgumentTranslation scope (.binary op left right) argument} := do
  match checked : setOperator? op with
  | none => throw (.scalar .expressionProfile)
  | some operator =>
    let lhs ← lowerSetOperand scope receivers.instances left
    let rhs ← lowerSetOperand scope receivers.instances right
    return ⟨.setAlgebra operator lhs.val rhs.val, .setAlgebra checked lhs.property rhs.property⟩

def lowerCallArgument (scope : Scope) (receivers : ModuleReceivers) : (source : Source.Expr) →
    Except Error {argument // ArgumentTranslation scope source argument}
  | .binary op left right => do
    match lowerCallValue scope (.binary op left right) with
    | .ok operand => return ⟨.value operand.val, .value operand.property⟩
    | .error error =>
      match checked : NullaryIntegerActual.check? (.binary op left right) with
      | some plan => do
        let some reference := globalReference? scope plan.callee | throw (.unresolvedGlobal plan.callee)
        return ⟨.nullaryInteger plan reference, .nullaryInteger checked reference⟩
      | none =>
        if (setOperator? op).isSome && !scalarNoneSubtraction op left right then
          lowerSetAlgebra scope receivers op left right
        else throw error
  | .list_ elements => do
    if elements.any isSequenceDisplay then
      let items ← lowerUpdateItems scope elements
      return ⟨.updateSequence ⟨.list, items.val⟩, .updateList items.property⟩
    let items ← lowerFlatTupleItems scope elements
    return ⟨.flatListDisplay items.val, .flatListDisplay items.property⟩
  | .set_ elements => do
    let items ← lowerUpdateItems scope elements
    return ⟨.setDisplay items.val, .setDisplay items.property⟩
  | .tuple elements => do
    if elements.any isSequenceDisplay then
      let items ← lowerUpdateItems scope elements
      return ⟨.updateSequence ⟨.tuple, items.val⟩, .updateTuple items.property⟩
    let values ← lowerCallValue scope (.tuple elements)
    return ⟨.value values.val, .value values.property⟩
  | .dictionary entries =>
    match checked : entries.mapM Dictionary.entry? with
    | some display => .ok ⟨.dictionaryDisplay display, .dictionaryDisplay checked⟩
    | none => .error (.scalar .expressionProfile)
  | .unary .not_ (.dictionary entries) =>
    match checked : entries.mapM Dictionary.entry? with
    | some display => .ok ⟨.dictionaryNot (.display display), .notDictionaryDisplay checked⟩
    | none => .error (.scalar .expressionProfile)
  | .unary .not_ (.name name) => do
    if receivers.dictionaries.contains name then
      let some reference := globalReference? scope name | throw (.unresolvedGlobal name)
      return ⟨.dictionaryNot (.global name), .notDictionaryName reference⟩
    let operand ← lowerCallValue scope (.unary .not_ (.name name))
    return ⟨.value operand.val, .value operand.property⟩
  | .comparison key [(.in_, .name receiver)] => do
    unless receivers.dictionaries.contains receiver do throw (.scalar .expressionProfile)
    lowerDictionaryMembership scope false key receiver
  | .comparison key [(.notIn, .name receiver)] => do
    unless receivers.dictionaries.contains receiver do throw (.scalar .expressionProfile)
    lowerDictionaryMembership scope true key receiver
  | .subscript (.name receiver) key => do
    let some reference := globalReference? scope receiver | throw (.unresolvedGlobal receiver)
    if receivers.indexedLists.contains receiver then
      match literal : integerLiteral? key with
      | some index =>
        if bound : index.natAbs ≤ 64 then
          return ⟨.listIntIndex receiver reference index, .listIntIndex reference literal bound⟩
      | none => pure ()
    let checked ← lowerCallValue scope key
    let read : AttributeRead scope :=
      ⟨.global receiver reference, Core.Module.Dictionary.getItemAttribute, .inr (.inl rfl)⟩
    return ⟨.attributeCall read [checked.val], .dictionaryIndex (read := read) rfl checked.property⟩
  | .subscript receiver key => do
    if let some ⟨("dict", [(.positional, input)]), site⟩ := callExpression? receiver then
      let some reference := globalReference? scope "dict" | throw (.unresolvedGlobal "dict")
      let argument ← lowerCallValue scope input
      let index ← lowerCallValue scope key
      return ⟨.callIndex "dict" reference argument.val index.val,
        .dictionaryCallIndex site rfl argument.property index.property⟩
    let operand ← lowerCallValue scope (.subscript receiver key)
    return ⟨.value operand.val, .value operand.property⟩
  | source => do
    if let some ⟨(name, arguments), shape⟩ := callExpression? source then
      let some reference := globalReference? scope name | throw (.unresolvedGlobal name)
      if expanded : (literalTupleExpansion? arguments).isSome then
        let flattened := (literalTupleExpansion? arguments).get expanded
        let operands ← lowerCallValues scope flattened
        return ⟨.call name reference operands.val, .literalTupleCall shape (Option.some_get expanded).symm operands.property⟩
      match shapeArguments : arguments with
      | [(.positional, .dictionary entries)] =>
        match checked : entries.mapM Dictionary.entry? with
        | some display => return ⟨.callDictionary name reference display, .callDictionary (shapeArguments ▸ shape) checked⟩
        | none => throw (.scalar .expressionProfile)
      | [(.positional, inner)] =>
        have unary : CallExpression source name [(.positional, inner)] := shapeArguments ▸ shape
        if isIter : name = "iter" then
          if let some ⟨("range", inputs), range⟩ := callExpression? inner then
            if let some rangeRead := globalReference? scope "range" then
              match checked : inputs.mapM exactIntActual? with
              | some values =>
                if bounded : values.length ≤ 3 then
                  return ⟨.iterRange values, .iterRange (isIter ▸ unary) range (isIter ▸ reference)
                    rangeRead checked bounded⟩
              | none => pure ()
          match display : inner with
          | .list_ elements =>
            if let .ok items := lowerFlatTupleItems scope elements then
              have site : CallExpression source name [(.positional, .list_ elements)] := display ▸ unary
              return ⟨.iterListDisplay items.val, .iterListDisplay (isIter ▸ site) (isIter ▸ reference) items.property⟩
          | .tuple elements =>
            match checked : elements.mapM Dictionary.atom? with
            | some items =>
              if bounded : items.length ≤ 16 then
                have site : CallExpression source name [(.positional, .tuple elements)] := display ▸ unary
                return ⟨.iterTuple items, .iterTuple (isIter ▸ site) (isIter ▸ reference) checked bounded⟩
            | none => pure ()
          | .text points =>
            match checked : Core.Text.ofPoints? points with
            | some value =>
              have site : CallExpression source name [(.positional, .text points)] := display ▸ unary
              return ⟨.iterText value, .iterText (isIter ▸ site) (isIter ▸ reference) checked⟩
            | none => pure ()
          | _ => pure ()
        if isList : name = "list" then
          if let some ⟨(.attribute (.name receiver) "keys", []), keys⟩ := callTargetExpression? inner then
            if let some receiverRead := globalReference? scope receiver then
              return ⟨.dictionaryKeysList receiver,
                .dictionaryKeysList (isList ▸ unary) keys (isList ▸ reference) receiverRead⟩
          if let some ⟨("range", [(.positional, .name stop)]), range⟩ := callExpression? inner then
            if let (some rangeRead, some stopRead) := (globalReference? scope "range", globalReference? scope stop) then
              return ⟨.explicitRangeListStop stop,
                .listRangeStop (isList ▸ unary) range (isList ▸ reference) rangeRead stopRead⟩
          if let some ⟨("range", inputs), range⟩ := callExpression? inner then
            if let some rangeRead := globalReference? scope "range" then
              match checked : inputs.mapM exactIntActual? with
              | some values =>
                if bounded : values.length ≤ 3 then
                  return ⟨.explicitRangeList values,
                    .listRange (isList ▸ unary) range (isList ▸ reference) rangeRead checked bounded⟩
              | none => pure ()
        if let some ⟨(callee, fields), innerShape⟩ := callTargetExpression? inner then
          let some ⟨read, same⟩ := attributeRead? scope receivers.instances callee |
            throw (.scalar .expressionProfile)
          if method : (Core.Module.Dictionary.method? read.field).isSome = true then
            let operands ← lowerCallValues scope fields
            return ⟨.callAttribute name reference read operands.val,
              .callAttribute (shapeArguments ▸ shape) (same.symm ▸ innerShape) method operands.property⟩
          else throw (.scalar .expressionProfile)
        let operands ← lowerCallValues scope arguments
        return ⟨.call name reference operands.val, .call shape operands.property⟩
      | [(.positional, inner), (.positional, .name following)] =>
        if let some ⟨("range", [(.positional, .name stop)]), range⟩ := callExpression? inner then
          if let (some rangeRead, some stopRead, some followingRead) :=
              (globalReference? scope "range", globalReference? scope stop, globalReference? scope following) then
            return ⟨.callRangeStop name stop following,
              .callRangeStop (shapeArguments ▸ shape) range reference rangeRead stopRead followingRead⟩
        let operands ← lowerCallValues scope arguments
        return ⟨.call name reference operands.val, .call shape operands.property⟩
      | _ =>
        let operands ← lowerCallValues scope arguments
        return ⟨.call name reference operands.val, .call shape operands.property⟩
    else if let some ⟨read, same⟩ := attributeRead? scope (receivers.instances ++ receivers.localModules) source then
      return ⟨.attribute read, same ▸ .attribute read⟩
    else
      match checked : Dictionary.checkedGet? scope source with
      | some test => return ⟨.dictionaryGet test, .dictionaryGet checked⟩
      | none =>
        if let some ⟨(callee, arguments), shape⟩ := callTargetExpression? source then
          let some ⟨read, same⟩ := attributeRead? scope receivers.instances callee | throw (.scalar .expressionProfile)
          let operands ← lowerCallValues scope arguments
          return ⟨.attributeCall read operands.val, .attributeCall (same.symm ▸ shape) operands.property⟩
        let operand ← lowerCallValue scope source
        return ⟨.value operand.val, .value operand.property⟩

def lowerCallArguments (scope : Scope) (receivers : ModuleReceivers) : (source : List (Source.ArgumentKind × Source.Expr)) →
    Except Error {target // CallArguments scope source target}
  | [] => .ok ⟨[], .nil⟩
  | (.positional, source) :: rest => do
    let argument ← lowerCallArgument scope receivers source
    let tail ← lowerCallArguments scope receivers rest
    return ⟨argument.val :: tail.val, .cons argument.property tail.property⟩
  | _ => .error .argumentProfile

structure SequenceUnpack (argument : Type) where
  names : List String
  source : argument

inductive SequenceUnpackTranslation (scope : Scope) :
    Source.Stmt → SequenceUnpack (CallArgument scope) → Prop where
  | checked {statement source names argument}
      (site : Unpack.Site scope statement source names)
      (prepared : ArgumentTranslation scope source argument) :
      SequenceUnpackTranslation scope statement ⟨names, argument⟩

def lowerSequenceUnpack (scope : Scope) (receivers : ModuleReceivers) (statement : Source.Stmt) :
    Option {code // SequenceUnpackTranslation scope statement code} := do
  let ⟨(source, names), site⟩ ← Unpack.site? scope statement
  let argument ← (lowerCallArgument scope receivers source).toOption
  return ⟨⟨names, argument.val⟩, .checked site argument.property⟩

namespace CallAssertion

inductive Test (argument operand : Type) where
  | equal (right : operand)
  | classIs (right : Source.Name)
  | dictionaryEqual (right : argument)
  | andBoolean (right : Bool)

structure Plan (argument operand : Type) where
  call : argument
  test : Test argument operand

def isCall {scope : Scope} : CallArgument scope → Bool
  | .call _ _ [] | .attributeCall .. | .callIndex .. => true
  | _ => false

/-- This source candidate list does not replace live callee lookup. -/
def isClassCall {scope : Scope} (receivers : ModuleReceivers) : CallArgument scope → Bool
  | .call name _ arguments => receivers.classes.contains name && arguments.length ≤ 4
  | _ => false

/-- Save the reached positional result before a scalar comparison. -/
def isEqualityCall {scope : Scope} (receivers : ModuleReceivers) (right : Source.Expr)
    (call : CallArgument scope) : Bool :=
  isCall call || match right with
  | .integer _ => isClassCall receivers call
  | _ => false

inductive DictionarySide where
  | candidate
  | global

/-- A display or copy site identifies dictionary equality. A live global
can supply the other operand. Two globals need a known dictionary site. -/
def dictionarySide? {scope : Scope} (receivers : ModuleReceivers) : CallArgument scope → Option DictionarySide
  | .dictionaryDisplay _ | .call "dict" _ [_] | .callDictionary "dict" _ _ => some .candidate
  | .value (.scalar (.read name _)) =>
    some (if receivers.dictionaries.contains name then .candidate else .global)
  | _ => none

def isDictionaryComparison {scope : Scope} (receivers : ModuleReceivers)
    (left right : CallArgument scope) : Bool :=
  match dictionarySide? receivers left, dictionarySide? receivers right with
  | some .candidate, some _ | some _, some .candidate => true
  | _, _ => false

structure ChainedTarget (scope : Scope) (source : Source.Expr) (name : Name) : Prop where
  calls : ∃ inner, CallTargetExpression source inner [] ∧ CallExpression inner name []

def chainedTarget? (scope : Scope) (source : Source.Expr) :
    Option {target : Σ name, GlobalReference scope name // ChainedTarget scope source target.1} := do
  let ⟨(inner, []), outer⟩ ← callTargetExpression? source | none
  let ⟨(name, []), factory⟩ ← callExpression? inner | none
  let reference ← globalReference? scope name
  return ⟨⟨name, reference⟩, ⟨⟨inner, outer, factory⟩⟩⟩

inductive Translation (scope : Scope) :
    Source.Stmt → Plan (CallArgument scope) (CallValue scope) → Prop where
  | dictionaryEqual {left right lhs rhs receivers}
      (first : ArgumentTranslation scope left lhs) (second : ArgumentTranslation scope right rhs)
      (profile : isDictionaryComparison receivers lhs rhs = true) :
      Translation scope (.assert_ (.comparison left [(.eq, right)]) none) ⟨lhs, .dictionaryEqual rhs⟩
  | equal {left right call operand receivers}
      (lhs : ArgumentTranslation scope left call) (called : isEqualityCall receivers right call = true)
      (rhs : CallValueTranslation scope right operand) :
      Translation scope (.assert_ (.comparison left [(.eq, right)]) none) ⟨call, .equal operand⟩
  | chainedEqual {left name right operand} (target : ChainedTarget scope left name)
      (reference : GlobalReference scope name) (numeric : (numericLiteral? right).isSome = true)
      (rhs : CallValueTranslation scope right operand) :
      Translation scope (.assert_ (.comparison left [(.eq, right)]) none)
        ⟨.chainedNullary name reference, .equal operand⟩
  | classIs {left right call receivers}
      (lhs : ArgumentTranslation scope left call) (called : isClassCall receivers call = true)
      (rhs : GlobalReference scope right) :
      Translation scope (.assert_ (.comparison (.attribute left "__class__") [(.is_, .name right)]) none)
        ⟨call, .classIs right⟩
  | andBoolean {left right call}
      (lhs : ArgumentTranslation scope left call) (called : isCall call = true) :
      Translation scope (.assert_ (.booleanOp .and_ [left, .boolean right]) none) ⟨call, .andBoolean right⟩

def check (scope : Scope) (receivers : ModuleReceivers) :
    (statement : Source.Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ (.comparison (.attribute left "__class__") [(.is_, .name right)]) none => do
    if right == "__debug__" then none else
    let call ← (lowerCallArgument scope receivers left).toOption
    let expected ← globalReference? scope right
    if called : isClassCall receivers call.val = true then
      return ⟨⟨call.val, .classIs right⟩, .classIs call.property called expected⟩
    else none
  | .assert_ (.comparison left [(.eq, right)]) none => do
    let call ← (lowerCallArgument scope receivers left).toOption
    if let some rhs := (lowerCallArgument scope receivers right).toOption then
      if profile : isDictionaryComparison receivers call.val rhs.val = true then
        return ⟨⟨call.val, .dictionaryEqual rhs.val⟩, .dictionaryEqual call.property rhs.property profile⟩
    let operand ← (lowerCallValue scope right).toOption
    if called : isEqualityCall receivers right call.val = true then
      return ⟨⟨call.val, .equal operand.val⟩, .equal call.property called operand.property⟩
    else none
  | .assert_ (.booleanOp .and_ [left, .boolean right]) none => do
    let call ← (lowerCallArgument scope receivers left).toOption
    if called : isCall call.val = true then
      return ⟨⟨call.val, .andBoolean right⟩, .andBoolean call.property called⟩
    else none
  | _ => none

/-- At the module boundary, a two-stage nullary call can supply the left
operand of a single numeric equality. -/
def checkChained (scope : Scope) :
    (statement : Source.Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ (.comparison left [(.eq, right)]) none => do
    let target ← chainedTarget? scope left
    if numeric : (numericLiteral? right).isSome = true then
      let operand ← (lowerCallValue scope right).toOption
      return ⟨⟨.chainedNullary target.val.1 target.val.2, .equal operand.val⟩,
        .chainedEqual target.property target.val.2 numeric operand.property⟩
    else none
  | _ => none

inductive MessageTranslation (scope : Scope) :
    Source.Stmt → Plan (CallArgument scope) (CallValue scope) × Name → Prop where
  | checked {test message plan name}
      (testChecked : Translation scope (.assert_ test none) plan)
      (messageChecked : ChainedTarget scope message name) (reference : GlobalReference scope name) :
      MessageTranslation scope (.assert_ test (some message)) (plan, name)

/-- The condition and the separately checked message are both chained nullary
calls. Lowering the message name does not read its runtime binding. -/
def checkChainedMessage (scope : Scope) :
    (source : Source.Stmt) → Option {plan // MessageTranslation scope source plan}
  | .assert_ test (some message) => do
    let condition ← checkChained scope (.assert_ test none)
    let target ← chainedTarget? scope message
    return ⟨(condition.val, target.val.1), .checked condition.property target.property target.val.2⟩
  | _ => none

end CallAssertion

/-- A single named spread in a message-free module assertion. The checker
records the two global reads, not the type or contents of the spread. -/
structure StarredListAssertion (scope : Scope) where
  callee : Name
  spread : Name
  calleeReference : GlobalReference scope callee
  spreadReference : GlobalReference scope spread

inductive StarredListAssertion.Translation (scope : Scope) :
    Source.Stmt → StarredListAssertion scope → Prop where
  | checked {left callee spread} (call : CallExpression left callee [(.unpackIterable, .name spread)])
      (target : GlobalReference scope callee) (argument : GlobalReference scope spread) :
      Translation scope (.assert_ (.comparison left [(.is_, .none_)]) none) ⟨callee, spread, target, argument⟩

def StarredListAssertion.check (scope : Scope) :
    (statement : Source.Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ (.comparison left [(.is_, .none_)]) none => do
    let ⟨(callee, [(.unpackIterable, .name spread)]), shape⟩ ← callExpression? left | none
    let target ← globalReference? scope callee
    let argument ← globalReference? scope spread
    return ⟨⟨callee, spread, target, argument⟩, .checked shape target argument⟩
  | _ => none

/-- The live call target is resolved by the ordinary call path. -/
structure PositionalNoneAssertion (scope : Scope) where
  callee : Name
  actuals : List Int
  reference : GlobalReference scope callee

inductive PositionalNoneAssertion.Translation (scope : Scope) :
    Source.Stmt → PositionalNoneAssertion scope → Prop where
  | checked {left callee arguments actuals} (call : CallExpression left callee arguments)
      (target : GlobalReference scope callee) (bounded : arguments.length ≤ 3)
      (values : arguments.mapM exactIntActual? = some actuals) :
      Translation scope (.assert_ (.comparison left [(.is_, .none_)]) none) ⟨callee, actuals, target⟩

def PositionalNoneAssertion.check (scope : Scope) :
    (statement : Source.Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ (.comparison left [(.is_, .none_)]) none => do
    let ⟨(callee, arguments), shape⟩ ← callExpression? left
    let target ← globalReference? scope callee
    if bounded : arguments.length ≤ 3 then
      match values : arguments.mapM exactIntActual? with
      | some actuals => some ⟨⟨callee, actuals, target⟩, .checked shape target bounded values⟩
      | none => none
    else none
  | _ => none

namespace ComparisonConjunction

inductive Check (scope : Scope) where
  | scalar (operand : Operand scope)
  | call (plan : CallAssertion.Plan (CallArgument scope) (CallValue scope))
  | listEqual (left right : SequenceReceiver scope)

inductive Checked (scope : Scope) : Source.Expr → Check scope → Prop where
  | scalar {left links operand} (checked : TestTranslation scope (.comparison left links) operand) :
      Checked scope (.comparison left links) (.scalar operand)
  | call {left links plan} (checked : CallAssertion.Translation scope (.assert_ (.comparison left links) none) plan) :
      Checked scope (.comparison left links) (.call plan)
  | listEqual {left links lhs rhs}
      (checked : FlatListTranslation scope (.assert_ (.comparison left links) none) (.equal lhs rhs)) :
      Checked scope (.comparison left links) (.listEqual lhs rhs)

def comparison? (scope : Scope) (receivers : ModuleReceivers) :
    (source : Source.Expr) → Option {check // Checked scope source check}
  | .comparison left links =>
    if let some plan := CallAssertion.check scope receivers (.assert_ (.comparison left links) none) then
      some ⟨.call plan.val, .call plan.property⟩
    else if let some operand := (lowerTest scope (.comparison left links)).toOption then
      some ⟨.scalar operand.val, .scalar operand.property⟩
    else do
      let some ⟨.equal lhs rhs, checked⟩ := flatListAction? scope receivers.instances
        (.assert_ (.comparison left links) none) | none
      return ⟨.listEqual lhs rhs, .listEqual checked⟩
  | _ => none

inductive Checks (scope : Scope) : List Source.Expr → List (Check scope) → Prop where
  | nil : Checks scope [] []
  | cons {source rest check checks} (first : Checked scope source check) (tail : Checks scope rest checks) :
      Checks scope (source :: rest) (check :: checks)

def checks? (scope : Scope) (receivers : ModuleReceivers) :
    (source : List Source.Expr) → Option {checks // Checks scope source checks}
  | [] => some ⟨[], .nil⟩
  | first :: rest => do
    let check ← comparison? scope receivers first
    let tail ← checks? scope receivers rest
    return ⟨check.val :: tail.val, .cons check.property tail.property⟩

inductive Translation (scope : Scope) : Source.Stmt → List (Check scope) → Prop where
  | conjunction {first second rest checks} (checked : Checks scope (first :: second :: rest) checks) :
      Translation scope (.assert_ (.booleanOp .and_ (first :: second :: rest)) none) checks

/-- Compare only reached operands. Each comparison already returns a Boolean,
so any false comparison can end this message-free assertion immediately. -/
def check (scope : Scope) (receivers : ModuleReceivers) :
    (statement : Source.Stmt) → Option {checks // Translation scope statement checks}
  | .assert_ (.booleanOp .and_ (first :: second :: rest)) none =>
    (checks? scope receivers (first :: second :: rest)).map fun checked =>
      ⟨checked.val, .conjunction checked.property⟩
  | _ => none

end ComparisonConjunction

def tupleListDisplayScalar? : Source.Expr → Option Core.Module.Value := ListDisplay.literal?

/-- A direct stock-tuple candidate or a first argument converting a
closed flat scalar list display. -/
inductive TupleListDisplayArguments (scope : Scope) :
    Name → List (Source.ArgumentKind × Source.Expr) → List Core.Module.Value →
    Option (List (CallArgument scope)) → Prop where
  | direct {elements contents} (checked : elements.mapM tupleListDisplayScalar? = some contents) :
      TupleListDisplayArguments scope "tuple" [(.positional, .list_ elements)] contents none
  | nested {name source elements contents rest operands}
      (constructor : CallExpression source "tuple" [(.positional, .list_ elements)])
      (checked : elements.mapM tupleListDisplayScalar? = some contents)
      (reference : GlobalReference scope "tuple")
      (tail : CallArguments scope rest operands) :
      TupleListDisplayArguments scope name ((.positional, source) :: rest) contents (some operands)

def tupleListDisplayArguments? (scope : Scope) (name : Name)
    (arguments : List (Source.ArgumentKind × Source.Expr)) :
    Option {result : List Core.Module.Value × Option (List (CallArgument scope)) //
      TupleListDisplayArguments scope name arguments result.1 result.2} :=
  match arguments with
  | [(.positional, .list_ elements)] =>
    if found : name = "tuple" then
      match checked : elements.mapM tupleListDisplayScalar? with
      | some contents => some ⟨(contents, none), found.symm ▸ .direct checked⟩
      | none => none
    else none
  | (.positional, source) :: rest => do
    let ⟨("tuple", [(.positional, .list_ elements)]), constructor⟩ ← callExpression? source | none
    let reference ← globalReference? scope "tuple"
    let operands ← (lowerCallArguments scope {} rest).toOption
    match checked : elements.mapM tupleListDisplayScalar? with
    | some contents => some ⟨(contents, some operands.val), .nested constructor checked reference operands.property⟩
    | none => none
  | _ => none

/-- The call immediately after a definition supplies exactly its one required
positional-or-keyword parameter. A text literal in a mapping keeps its code points. -/
inductive AdjacentKeywordDiscard (name : Name) :
    List Source.Parameter → Source.Stmt → Int → Prop where
  | literal (parameter : Name) (value : Int) :
      AdjacentKeywordDiscard name [⟨parameter, none, .positionalOrKeyword, none⟩]
        (.expression (.callWith (.name name)
          [(.unpackMapping, .dictionary [(some (.text (parameter.toList.map Char.val)), .integer value)])]))
        value

def adjacentKeywordDiscard? (name : Name) :
    (declaration : List Source.Parameter) → (statement : Source.Stmt) →
    Option {value : Int // AdjacentKeywordDiscard name declaration statement value}
  | [⟨parameter, none, .positionalOrKeyword, none⟩],
      .expression (.callWith (.name receiver)
        [(.unpackMapping, .dictionary [(some (.text key), .integer value)])]) =>
    if sameReceiver : receiver = name then
      if sameKey : key = parameter.toList.map Char.val then
        some ⟨value, by
          subst receiver
          subst key
          exact .literal parameter value⟩
      else none
    else none
  | _, _ => none

/-- The initial default profile has one literal keyword-only default and
one message-free equality assertion using that parameter. -/
inductive LiteralKeywordDefault (parameter : Name) (value : Int) :
    List Source.Parameter → List Source.Stmt → Prop where
  | assertion (expected : Int) :
      LiteralKeywordDefault parameter value [⟨parameter, some (.integer value), .keywordOnly, none⟩]
        [.assert_ (.comparison (.name parameter) [(.eq, .integer expected)]) none]

def literalKeywordDefault? : (declaration : List Source.Parameter) → (body : List Source.Stmt) →
    Option {binding : Name × Int // LiteralKeywordDefault binding.1 binding.2 declaration body}
  | [⟨parameter, some (.integer value), .keywordOnly, none⟩],
      [.assert_ (.comparison (.name name) [(.eq, .integer expected)]) none] =>
    if same : name = parameter then
      some ⟨(parameter, value), by
        subst name
        exact .assertion expected⟩
    else none
  | _, _ => none

/-- The returned operand is a read of an own fast-local formal, not a
capture or a read from the defining namespace. -/
def savedLambdaLocal (scope : Scope) (declaration : List Source.Parameter) : Source.Expr → Bool
  | .name formal => declaration.any (fun parameter => parameter.name == formal) &&
    match Compile.Closure.Body.lowerSlot scope formal with
    | .ok ⟨.local _, _⟩ => true
    | _ => false
  | _ => false

/-- Literal-default module lambdas may return an own local formal or a
nonempty display of at most three such reads, in expression order. -/
def savedLambdaReturn (scope : Scope) (declaration : List Source.Parameter) : Source.Expr → Bool
  | .tuple items => !items.isEmpty && decide (items.length ≤ 3) && items.all (savedLambdaLocal scope declaration)
  | item => savedLambdaLocal scope declaration item

/-- The existing definition checker supplies the ordered saved suffix, and
ordinary body lowering checks the return. No default-expression evaluator
or additional call or nested-closure route is introduced here. -/
def savedLambdaDefaults? (scope : Scope) (declaration : List Source.Parameter) (body : Source.Expr) :
    Option (Σ formals : Core.Closure.Parameters (frameLayout scope), Core.Closure.Call.PositionalDefaults formals) :=
  if savedLambdaReturn scope declaration body then Compile.Closure.Body.savedIntDefaults? scope declaration else none

def savedLambdaCollector? (scope : Scope) (declaration : List Source.Parameter) (body : Source.Expr) :
    Option (Σ formals : Core.Closure.Parameters (frameLayout scope), Core.Closure.Call.PositionalDefaults formals) :=
  if savedLambdaReturn scope declaration body then Compile.Closure.Body.savedIntCollector? scope declaration else none

/-- Retain the identity of the fresh return display in this checked lambda
profile. Its items come from the ordinary tuple return translation. -/
def retainSavedLambdaResult {layout : Core.Closure.Layout} : Code layout → Code layout
  | .ret (.tuple items) => .ret (.freshTuple items)
  | body => body

def savedDefinitionReturn? : List Source.Stmt → Option Source.Expr
  | [.return_ (some (.tuple items))] => some (.tuple items)
  | _ => none

/-- The source body of a named mixed signature must be a single tuple
return that passes the same own-local check as a lambda display. -/
def savedDefinitionCollector? (scope : Scope) (declaration : List Source.Parameter) (body : List Source.Stmt) :
    Option (Σ formals : Core.Closure.Parameters (frameLayout scope), Core.Closure.Call.PositionalDefaults formals) :=
  (savedDefinitionReturn? body).bind (savedLambdaCollector? scope declaration)

/-- Share fresh-return lowering for the equivalent checked `def` body.
Other saved-default bodies keep their original lowering. -/
def retainSavedDefinitionResult (scope : Scope) (declaration : List Source.Parameter)
    (body : List Source.Stmt) (code : Code (frameLayout scope)) : Code (frameLayout scope) :=
  if (savedDefinitionReturn? body).any (savedLambdaReturn scope declaration) then retainSavedLambdaResult code else code

/-- The ordinary definition checks used with or without an adjacent call. -/
structure DefinitionTranslation (tree : ScopeTree) (index : Nat) (declaration : List Source.Parameter)
    (body : List Source.Stmt) (child : ScopeTree) (parameters : Core.Closure.Parameters (frameLayout child.scope))
    (code : Code (frameLayout child.scope)) : Prop where
  located : tree.children[index]? = some child
  path : child.scope.context.path = tree.scope.context.path ++ [index]
  kind : child.scope.context.kind = .function
  fixed : declaration.all Compile.Closure.Body.fixed = true
  parameterOrder : parameters.slots.map (Compile.Closure.parameterName child.scope) =
    declaration.map Source.Parameter.name
  functionBody : Compile.Closure.Body.Translation child 0 body code

def integerEquality? : Source.Comparison → Option Bool
  | .eq => some true
  | .ne => some false
  | _ => none

abbrev lengthEquality? := integerEquality?

structure SequenceLengthTest (scope : Scope) where
  reference : GlobalReference scope "len"
  length : Nat
  right : Operand scope
  expectedEqual : Bool

/-- Only the sequence argument is closed. The callee and right operand
still use their live namespace at this assertion. -/
inductive SequenceLengthTranslation (scope : Scope) : Source.Stmt → SequenceLengthTest scope → Prop where
  | assertion {left source right operator sequence reference operand equal}
      (call : CallExpression left "len" [(.positional, source)])
      (argument : ClosedSequence.ValueOf source sequence)
      (comparison : lengthEquality? operator = some equal)
      (expected : OperandTranslation scope right operand) (scalar : operand.comparable = true) :
      SequenceLengthTranslation scope (.assert_ (.comparison left [(operator, right)]) none)
        ⟨reference, sequence.values.length, operand, equal⟩

def sequenceLengthTest? (scope : Scope) : (statement : Source.Stmt) →
    Option {test // SequenceLengthTranslation scope statement test}
  | .assert_ (.comparison left [(operator, right)]) none => do
    let ⟨("len", [(.positional, source)]), call⟩ ← callExpression? left | none
    let ⟨sequence, checked⟩ ← checkClosedSequence source
    let reference ← globalReference? scope "len"
    let operand ← (lowerOperand scope right).toOption
    if scalar : operand.val.comparable = true then
      match comparison : lengthEquality? operator with
      | some equal => some ⟨⟨reference, sequence.values.length, operand.val, equal⟩,
          .assertion call checked comparison operand.property scalar⟩
      | none => none
    else none
  | _ => none

inductive IntegerBuiltinArgument where
  | sequenceLength (length : Nat)
  | ordinal (point : UInt32) (valid : point.toNat < 0x110000)

def IntegerBuiltinArgument.name : IntegerBuiltinArgument → Name
  | .sequenceLength _ => "len"
  | .ordinal .. => "ord"

structure IntegerBuiltinTest (scope : Scope) where
  argument : IntegerBuiltinArgument
  reference : GlobalReference scope argument.name
  right : Operand scope
  expectedEqual : Bool

def SequenceLengthTest.toIntegerBuiltin {scope : Scope} (test : SequenceLengthTest scope) :
    IntegerBuiltinTest scope :=
  ⟨.sequenceLength test.length, test.reference, test.right, test.expectedEqual⟩

inductive IntegerBuiltinTranslation (scope : Scope) : Source.Stmt → IntegerBuiltinTest scope → Prop where
  | sequenceLength {statement test} (checked : SequenceLengthTranslation scope statement test) :
      IntegerBuiltinTranslation scope statement test.toIntegerBuiltin
  | ordinal {left right comparison point operand equal}
      (call : CallExpression left "ord" [(.positional, .text [point])])
      (reference : GlobalReference scope "ord")
      (valid : point.toNat < 0x110000) (identified : integerEquality? comparison = some equal)
      (checked : OperandTranslation scope right operand) (scalar : operand.comparable = true) :
      IntegerBuiltinTranslation scope (.assert_ (.comparison left [(comparison, right)]) none)
        ⟨.ordinal point valid, reference, operand, equal⟩

def ordinalTest? (scope : Scope) : (statement : Source.Stmt) →
    Option {test // IntegerBuiltinTranslation scope statement test}
  | .assert_ (.comparison left [(comparison, right)]) none => do
    let ⟨("ord", [(.positional, .text [point])]), call⟩ ← callExpression? left | none
    let reference ← globalReference? scope "ord"
    let operand ← (lowerOperand scope right).toOption
    if valid : point.toNat < 0x110000 then
      if scalar : operand.val.comparable = true then
        match identified : integerEquality? comparison with
        | some equal => some ⟨⟨.ordinal point valid, reference, operand.val, equal⟩,
            .ordinal call reference valid identified operand.property scalar⟩
        | none => none
      else none
    else none
  | _ => none

def integerBuiltinTest? (scope : Scope) (statement : Source.Stmt) :
    Option {test // IntegerBuiltinTranslation scope statement test} :=
  match sequenceLengthTest? scope statement with
  | some length => some ⟨length.val.toIntegerBuiltin, .sequenceLength length.property⟩
  | none => ordinalTest? scope statement

inductive BoolCallArguments (scope : Scope) :
    List (Source.ArgumentKind × Source.Expr) → Option (Operand scope) → Prop where
  | omitted : BoolCallArguments scope [] none
  | positional {source operand} (checked : OperandTranslation scope source operand)
      (scalar : operand.comparable = true) :
      BoolCallArguments scope [(.positional, source)] (some operand)

def boolCallArgument? (scope : Scope) : (arguments : List (Source.ArgumentKind × Source.Expr)) →
    Option {argument // BoolCallArguments scope arguments argument}
  | [] => some ⟨none, .omitted⟩
  | [(.positional, source)] => do
    let operand ← (lowerOperand scope source).toOption
    if scalar : operand.val.comparable = true then
      some ⟨some operand.val, .positional operand.property scalar⟩
    else none
  | _ => none

structure BoolIdentityTest (scope : Scope) where
  reference : GlobalReference scope "bool"
  argument : Option (Operand scope)
  operator : Core.Module.IdentityOperator
  right : Operand scope

/-- A stock conversion result can feed a checked, single-link singleton test. -/
inductive BoolIdentityTranslation (scope : Scope) : Source.Stmt → BoolIdentityTest scope → Prop where
  | assertion {left arguments comparison right reference argument operator operand}
      (call : CallExpression left "bool" arguments)
      (checkedArgument : BoolCallArguments scope arguments argument)
      (identified : identityOperator? comparison = some operator)
      (checkedRight : OperandTranslation scope right operand) (singleton : operand.singletonResult = true) :
      BoolIdentityTranslation scope (.assert_ (.comparison left [(comparison, right)]) none)
        ⟨reference, argument, operator, operand⟩

def boolIdentityTest? (scope : Scope) : (statement : Source.Stmt) →
    Option {test // BoolIdentityTranslation scope statement test}
  | .assert_ (.comparison left [(comparison, right)]) none => do
    let ⟨("bool", arguments), call⟩ ← callExpression? left | none
    let argument ← boolCallArgument? scope arguments
    let reference ← globalReference? scope "bool"
    let operand ← (lowerOperand scope right).toOption
    if singleton : operand.val.singletonResult = true then
      match identified : identityOperator? comparison with
      | some operator => some ⟨⟨reference, argument.val, operator, operand.val⟩,
          .assertion call argument.property identified operand.property singleton⟩
      | none => none
    else none
  | _ => none

inductive ListConstructorArgument where
  | omitted
  | literal (sequence : ClosedSequence)

inductive ListConstructorArguments : List (Source.ArgumentKind × Source.Expr) → ListConstructorArgument → Prop where
  | omitted : ListConstructorArguments [] .omitted
  | tuple {elements values} (checked : elements.mapM scalarLiteral? = some values) :
      ListConstructorArguments [(.positional, .tuple elements)] (.literal ⟨.tuple, values⟩)
  | list {elements values} (checked : elements.mapM scalarLiteral? = some values) :
      ListConstructorArguments [(.positional, .list_ elements)] (.literal ⟨.list, values⟩)

def listConstructorArguments? : (arguments : List (Source.ArgumentKind × Source.Expr)) →
    Option {argument // ListConstructorArguments arguments argument}
  | [] => some ⟨.omitted, .omitted⟩
  | [(.positional, .tuple elements)] =>
    match checked : elements.mapM scalarLiteral? with
    | some values => some ⟨.literal ⟨.tuple, values⟩, .tuple checked⟩
    | none => none
  | [(.positional, .list_ elements)] =>
    match checked : elements.mapM scalarLiteral? with
    | some values => some ⟨.literal ⟨.list, values⟩, .list checked⟩
    | none => none
  | _ => none

inductive ListTestOrder where
  | constructorFirst
  | literalFirst

structure ListConstructionTest (scope : Scope) where
  reference : GlobalReference scope "list"
  argument : ListConstructorArgument
  literal : List Core.Module.Value
  order : ListTestOrder

/-- Both operands are fully checked. Only the stock constructor is dynamic. -/
inductive ListConstructionTranslation (scope : Scope) : Source.Stmt → ListConstructionTest scope → Prop where
  | constructorFirst {call arguments argument elements literal reference}
      (site : CallExpression call "list" arguments)
      (checked : ListConstructorArguments arguments argument)
      (values : elements.mapM scalarLiteral? = some literal) :
      ListConstructionTranslation scope (.assert_ (.comparison call [(.eq, .list_ elements)]) none)
        ⟨reference, argument, literal, .constructorFirst⟩
  | literalFirst {call arguments argument elements literal reference}
      (site : CallExpression call "list" arguments)
      (checked : ListConstructorArguments arguments argument)
      (values : elements.mapM scalarLiteral? = some literal) :
      ListConstructionTranslation scope (.assert_ (.comparison (.list_ elements) [(.eq, call)]) none)
        ⟨reference, argument, literal, .literalFirst⟩

def listConstructionTest? (scope : Scope) : (statement : Source.Stmt) →
    Option {test // ListConstructionTranslation scope statement test}
  | .assert_ (.comparison left [(.eq, .list_ elements)]) none => do
    let ⟨("list", arguments), site⟩ ← callExpression? left | none
    let argument ← listConstructorArguments? arguments
    let reference ← globalReference? scope "list"
    match values : elements.mapM scalarLiteral? with
    | some literal => some ⟨⟨reference, argument.val, literal, .constructorFirst⟩,
        .constructorFirst site argument.property values⟩
    | none => none
  | .assert_ (.comparison (.list_ elements) [(.eq, right)]) none => do
    let ⟨("list", arguments), site⟩ ← callExpression? right | none
    let argument ← listConstructorArguments? arguments
    let reference ← globalReference? scope "list"
    match values : elements.mapM scalarLiteral? with
    | some literal => some ⟨⟨reference, argument.val, literal, .literalFirst⟩,
        .literalFirst site argument.property values⟩
    | none => none
  | _ => none

inductive TextSliceGuardTranslation (scope : Scope) : Source.Stmt → TextSlice.Guard → Prop where
  | conditional {left right lhs rhs call name points message}
      (first : TextSlice.OperandTranslation scope left lhs) (second : TextSlice.OperandTranslation scope right rhs)
      (sliced : (lhs.bounds.isSome || rhs.bounds.isSome) = true)
      (constructor : CallExpression call name [(.positional, .text points)])
      (reference : GlobalReference scope name) (checked : Core.Text.ofPoints? points = some message) :
      TextSliceGuardTranslation scope
        (.if_ (.unary .not_ (.comparison left [(.eq, right)])) [.raise_ (some call) none] []) ⟨lhs, rhs, name⟩

def textSliceGuard? (scope : Scope) : (statement : Source.Stmt) →
    Option {guard // TextSliceGuardTranslation scope statement guard}
  | .if_ (.unary .not_ (.comparison left [(.eq, right)])) [.raise_ (some call) none] [] => do
    let lhs ← TextSlice.operand? scope left
    let rhs ← TextSlice.operand? scope right
    let ⟨(name, [(.positional, .text points)]), constructor⟩ ← callExpression? call | none
    let reference ← globalReference? scope name
    if sliced : (lhs.val.bounds.isSome || rhs.val.bounds.isSome) = true then
      match checked : Core.Text.ofPoints? points with
      | some _ => some ⟨⟨lhs.val, rhs.val, name⟩,
          .conditional lhs.property rhs.property sliced constructor reference checked⟩
      | none => none
    else none
  | _ => none

/-- The profile of a single indexed module target. Store operands are
prepared in Python evaluation order. -/
inductive ItemMutation (operand : Type) where
  | store (source receiver key : operand)
  | storeAttribute (source receiver : operand) (field : Name)
  | delete (receiver key : operand)
  | augmentListInt (name : Name) (receiver : operand) (index delta : Int)

def ItemMutation.mapM {α β : Type} {m : Type → Type} [Monad m] (prepare : α → m β) :
    ItemMutation α → m (ItemMutation β)
  | .store source receiver key => do
    let value ← prepare source
    let target ← prepare receiver
    let index ← prepare key
    return .store value target index
  | .storeAttribute source receiver field => do
    let value ← prepare source
    let target ← prepare receiver
    return .storeAttribute value target field
  | .delete receiver key => do
    let target ← prepare receiver
    let index ← prepare key
    return .delete target index
  | .augmentListInt name receiver index delta =>
    return .augmentListInt name (← prepare receiver) index delta

def ItemMutation.native {α : Type} : ItemMutation α → Core.Closure.Class.Mutation α
  | .store source receiver key => .storeItem receiver key source
  | .storeAttribute source receiver field => .storeAttribute receiver field source
  | .delete receiver key => .deleteItem receiver key
  | .augmentListInt _ receiver index delta => .augmentListInt receiver index delta

def listAugmentDelta? (operator : Source.BinaryOperator) (value : Source.Expr) : Option Int := do
  let delta ← integerLiteral? value
  match operator with
  | .add => some delta
  | .sub => some (-delta)
  | _ => none

/-- Only literal values or live module reads cross this narrow call site. -/
def returnedStoreValue {scope : Scope} : CallValue scope → Bool
  | .scalar (.read ..) | .scalar (.integer _) | .scalar (.boolean _) | .text _ => true
  | _ => false

def returnedStoreRhs {scope : Scope} : CallArgument scope → Bool
  | .value operand => returnedStoreValue operand
  | .call _ _ [] => true
  | _ => false

inductive ItemMutationTranslation (scope : Scope) :
    Source.Stmt → ItemMutation (CallArgument scope) → Prop where
  | storeAttribute {source receiver field value name reference operand actual}
      (site : CallExpression receiver name [(.positional, actual)])
      (target : CallValueTranslation scope actual operand) (flat : returnedStoreValue operand = true)
      (ordinary : Core.Closure.Class.reserved field = false)
      (rhs : ArgumentTranslation scope source value) (bounded : returnedStoreRhs value = true) :
      ItemMutationTranslation scope (.assignTargets [.attribute receiver field] source)
        (.storeAttribute value (.call name reference [operand]) field)
  | store {source receiver key value target index}
      (rhs : ArgumentTranslation scope source value) (object : ArgumentTranslation scope receiver target)
      (subscript : ArgumentTranslation scope key index) :
      ItemMutationTranslation scope (.assignTargets [.subscript receiver key] source) (.store value target index)
  | delete {receiver key target index}
      (object : ArgumentTranslation scope receiver target) (subscript : ArgumentTranslation scope key index) :
      ItemMutationTranslation scope (.deleteTargets [.subscript receiver key]) (.delete target index)
  | augmentListInt {name key op value receiver index delta}
      (object : ArgumentTranslation scope (.name name) receiver)
      (subscript : integerLiteral? key = some index) (rhs : listAugmentDelta? op value = some delta)
      (bound : index.natAbs ≤ 64) :
      ItemMutationTranslation scope (.augAssignItem name key op value) (.augmentListInt name receiver index delta)

def lowerItemMutation (scope : Scope) (receivers : ModuleReceivers) : (statement : Source.Stmt) →
    Option (Except Error {operation // ItemMutationTranslation scope statement operation})
  | .assignTargets [.subscript receiver key] source => some do
    let value ← lowerCallArgument scope receivers source
    let target ← lowerCallArgument scope receivers receiver
    let index ← lowerCallArgument scope receivers key
    return ⟨.store value.val target.val index.val, .store value.property target.property index.property⟩
  | .deleteTargets [.subscript receiver key] => some do
    let target ← lowerCallArgument scope receivers receiver
    let index ← lowerCallArgument scope receivers key
    return ⟨.delete target.val index.val, .delete target.property index.property⟩
  | .augAssignItem name key op value => some do
    let target ← lowerCallArgument scope receivers (.name name)
    match subscript : integerLiteral? key, rhs : listAugmentDelta? op value with
    | some index, some delta =>
      if bound : index.natAbs ≤ 64 then
        return ⟨.augmentListInt name target.val index delta, .augmentListInt target.property subscript rhs bound⟩
      else throw (.scalar .statementProfile)
    | _, _ => throw (.scalar .statementProfile)
  | _ => none

/-- A separate top-level store profile: reuse the normal mutation transport,
without changing protected-suite acceptance or arbitrary computed receivers. -/
def lowerReturnedAttributeStore (scope : Scope) (receivers : ModuleReceivers) : (statement : Source.Stmt) →
    Option (Except Error {operation // ItemMutationTranslation scope statement operation})
  | .assignTargets [.attribute receiver field] source => do
    let ⟨(name, [(.positional, actual)]), site⟩ ← callExpression? receiver | none
    let reference ← globalReference? scope name
    if ordinary : Core.Closure.Class.reserved field = false then
      some do
        let operand ← lowerCallValue scope actual
        let value ← lowerCallArgument scope receivers source
        if flat : returnedStoreValue operand.val = true then
          if bounded : returnedStoreRhs value.val = true then
            return ⟨.storeAttribute value.val (.call name reference [operand.val]) field,
              .storeAttribute site operand.property flat ordinary value.property bounded⟩
          else throw (.scalar .expressionProfile)
        else throw (.scalar .expressionProfile)
    else none
  | _ => none

namespace ExceptionalTry

structure ContextTest (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  operator : Core.Module.IdentityOperator

inductive ContextTest.Translation (scope : Scope) : Source.Stmt → ContextTest scope → Prop where
  | checked {receiver reference comparison operator}
      (identity : identityOperator? comparison = some operator) :
      Translation scope
        (.assert_ (.comparison (.attribute (.name receiver) Core.Closure.Exception.contextAttribute)
          [(comparison, .none_)]) none) ⟨receiver, reference, operator⟩

def contextTest? (scope : Scope) :
    (source : Source.Stmt) → Option {test // ContextTest.Translation scope source test}
  | .assert_ (.comparison (.attribute (.name receiver) field) [(comparison, .none_)]) none => do
    if same : field = Core.Closure.Exception.contextAttribute then
      let reference ← globalReference? scope receiver
      match checked : identityOperator? comparison with
      | some operator => some ⟨⟨receiver, reference, operator⟩, same ▸ .checked checked⟩
      | none => none
    else none
  | _ => none

/-- A discarded call with exactly one named or exact scalar spread. The
selected function and spread type are determined only at runtime. -/
structure StarredDiscard (scope : Scope) where
  callee : Name
  reference : GlobalReference scope callee
  input : Sum (Σ name, GlobalReference scope name) Core.Module.Value

inductive StarredDiscard.Translation (scope : Scope) : Source.Stmt → StarredDiscard scope → Prop where
  | global {call callee name} (shape : CallExpression call callee [(.unpackIterable, .name name)])
      (target : GlobalReference scope callee) (argument : GlobalReference scope name) :
      Translation scope (.expression call) ⟨callee, target, .inl ⟨name, argument⟩⟩
  | scalar {call callee expression value} (shape : CallExpression call callee [(.unpackIterable, expression)])
      (target : GlobalReference scope callee) (literal : exactScalarLiteral? expression = some value) :
      Translation scope (.expression call) ⟨callee, target, .inr value⟩

def StarredDiscard.check (scope : Scope) :
    (statement : Source.Stmt) → Option {plan // Translation scope statement plan}
  | .expression value => do
    let ⟨(callee, [(.unpackIterable, spread)]), shape⟩ ← callExpression? value | none
    let target ← globalReference? scope callee
    match identified : spread with
    | .name name =>
      let reference ← globalReference? scope name
      return ⟨⟨callee, target, .inl ⟨name, reference⟩⟩, .global (identified ▸ shape) target reference⟩
    | _ =>
      match literal : exactScalarLiteral? spread with
      | some scalar => some ⟨⟨callee, target, .inr scalar⟩, .scalar shape target literal⟩
      | none => none
  | _ => none

/-- A discarded call with one explicit keyword, not a positional or
expanded argument. The callee's signature is checked only at runtime. -/
structure KeywordDiscard (scope : Scope) where
  callee : Name
  reference : GlobalReference scope callee
  keyword : Name
  input : Sum (Σ name, GlobalReference scope name) Int

inductive KeywordDiscard.Translation (scope : Scope) : Source.Stmt → KeywordDiscard scope → Prop where
  | global {source callee keyword name}
      (site : CallSite source .discard callee [(.keyword keyword, .name name)])
      (target : GlobalReference scope callee) (argument : GlobalReference scope name) :
      Translation scope source ⟨callee, target, keyword, .inl ⟨name, argument⟩⟩
  | integer {source callee keyword value}
      (site : CallSite source .discard callee [(.keyword keyword, .integer value)])
      (target : GlobalReference scope callee) :
      Translation scope source ⟨callee, target, keyword, .inr value⟩

def KeywordDiscard.check (scope : Scope) (source : Source.Stmt) :
    Option {plan // Translation scope source plan} := do
  let ⟨(.discard, callee, [(.keyword keyword, value)]), site⟩ ← callSite? source | none
  let target ← globalReference? scope callee
  match identified : value with
  | .name name =>
    let argument ← globalReference? scope name
    return ⟨⟨callee, target, keyword, .inl ⟨name, argument⟩⟩, .global (identified ▸ site) target argument⟩
  | .integer number => return ⟨⟨callee, target, keyword, .inr number⟩, .integer (identified ▸ site) target⟩
  | _ => none

/-- Suites reuse the ordinary named positional call check and the limited
protected preparation checks. -/
inductive CallStep (scope : Scope) where
  | localImport (statement : LocalModules.Statement)
  | plain (step : Step scope)
  | augment (update : TupleFor.Update scope)
  | assertContext (test : ContextTest scope)
  | sequenceRead (destination : Destination scope) (read : SequenceRead scope)
  | flatList (action : FlatListAction scope)
  | itemMutation (operation : ItemMutation (CallArgument scope))
  | sequenceUnpack (plan : SequenceUnpack (CallArgument scope))
  | textAssertion (plan : TextAssertion.Plan)
  | reraise
  | assertCall (plan : CallAssertion.Plan (CallArgument scope) (CallValue scope))
  | starredDiscard (plan : StarredDiscard scope)
  | keywordDiscard (plan : KeywordDiscard scope)
  | flat (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (inputs : List (Operand scope))
  | nested (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (inputs : List (CallArgument scope))

def CallStep.conjunct {scope : Scope} : ComparisonConjunction.Check scope → CallStep scope
  | .scalar operand => .plain (.scalar (.assertion operand))
  | .call plan => .assertCall plan
  | .listEqual lhs rhs => .flatList (.equal lhs rhs)

inductive CallSuite (scope : Scope) (inactive : Bool) : List Source.Stmt → List (CallStep scope) → Prop where
  | nil : CallSuite scope inactive [] []
  | plain {source rest steps tail} (checked : Suite scope inactive [source] steps)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (steps.map .plain ++ tail)
  | augment {source rest update tail} (checked : TupleFor.UpdateOf scope source update)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.augment update :: tail)
  | assertContext {source rest test tail} (checked : ContextTest.Translation scope source test)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.assertContext test :: tail)
  | sequenceRead {source rest destination read tail}
      (checked : SequenceReadStatement scope source destination read)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.sequenceRead destination read :: tail)
  | flatList {source rest action tail} (checked : FlatListTranslation scope source action)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.flatList action :: tail)
  | itemMutation {source rest operation tail}
      (checked : ItemMutationTranslation scope source operation)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.itemMutation operation :: tail)
  | sequenceUnpack {source rest plan tail}
      (checked : SequenceUnpackTranslation scope source plan)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.sequenceUnpack plan :: tail)
  | localImport {source rest statement tail}
      (checked : LocalModules.Translation scope source statement)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.localImport statement :: tail)
  | textAssertion {source rest plan tail}
      (checked : TextAssertion.Translation scope source plan)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.textAssertion plan :: tail)
  | reraise {source rest tail} (form : source = .raise_ none none)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.reraise :: tail)
  | assertCall {source rest plan tail} (checked : CallAssertion.Translation scope source plan)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.assertCall plan :: tail)
  | assertConjunction {source rest checks tail} (checked : ComparisonConjunction.Translation scope source checks)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (checks.map CallStep.conjunct ++ tail)
  | starredDiscard {source rest plan tail} (checked : StarredDiscard.Translation scope source plan)
      (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.starredDiscard plan :: tail)
  | keywordDiscard {source rest plan tail} (body : inactive = true)
      (checked : KeywordDiscard.Translation scope source plan) (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.keywordDiscard plan :: tail)
  | flat {source rest target callee args destination reference inputs tail}
      (site : CallSite source target callee args) (placed : destination.placement = target)
      (arguments : Positional scope args inputs) (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.flat destination callee reference inputs :: tail)
  | nested {source rest target callee args destination reference inputs tail}
      (site : CallSite source target callee args) (placed : destination.placement = target)
      (arguments : CallArguments scope args inputs) (remaining : CallSuite scope inactive rest tail) :
      CallSuite scope inactive (source :: rest) (.nested destination callee reference inputs :: tail)

def bareRaise? : (statement : Source.Stmt) → Option (PLift (statement = .raise_ none none))
  | .raise_ none none => some ⟨rfl⟩
  | _ => none

def callSuite? (scope : Scope) (receivers : ModuleReceivers) (inactive : Bool) :
    (source : List Source.Stmt) → Option {steps // CallSuite scope inactive source steps}
  | [] => some ⟨[], .nil⟩
  | statement :: rest => do
    if let some checked := LocalModules.check scope receivers.localModules statement then
      let after := { receivers with localModules := checked.val.moduleNames receivers.localModules }
      let tail ← callSuite? scope after inactive rest
      return ⟨.localImport checked.val :: tail.val, .localImport checked.property tail.property⟩
    let tail ← callSuite? scope receivers inactive rest
    if let some bare := bareRaise? statement then
      return ⟨.reraise :: tail.val, .reraise bare.down tail.property⟩
    else if let some plain := suite? scope inactive [statement] then
      return ⟨plain.val.map .plain ++ tail.val, .plain plain.property tail.property⟩
    else if let some checked := TupleFor.update? scope statement then
      return ⟨.augment checked.val :: tail.val, .augment checked.property tail.property⟩
    else if let some checked := contextTest? scope statement then
      return ⟨.assertContext checked.val :: tail.val, .assertContext checked.property tail.property⟩
    else if let some checked := flatListAction? scope receivers.instances statement then
      return ⟨.flatList checked.val :: tail.val, .flatList checked.property tail.property⟩
    else if let some checked := sequenceReadStatement? scope statement then
      return ⟨.sequenceRead checked.val.1 checked.val.2 :: tail.val, .sequenceRead checked.property tail.property⟩
    else if let some result := lowerItemMutation scope receivers statement then
      let checked ← result.toOption
      return ⟨.itemMutation checked.val :: tail.val, .itemMutation checked.property tail.property⟩
    else if let some checked := lowerSequenceUnpack scope receivers statement then
      return ⟨.sequenceUnpack checked.val :: tail.val, .sequenceUnpack checked.property tail.property⟩
    else if let some checked := CallAssertion.check scope receivers statement then
      return ⟨.assertCall checked.val :: tail.val, .assertCall checked.property tail.property⟩
    else if let some checked := ComparisonConjunction.check scope receivers statement then
      return ⟨checked.val.map CallStep.conjunct ++ tail.val, .assertConjunction checked.property tail.property⟩
    else if let some checked := TextAssertion.check scope statement then
      return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
    else if let some checked := StarredDiscard.check scope statement then
      return ⟨.starredDiscard checked.val :: tail.val, .starredDiscard checked.property tail.property⟩
    let keyword := KeywordDiscard.check scope statement
    if body : inactive = true then
      if let some checked := keyword then
        return ⟨.keywordDiscard checked.val :: tail.val, .keywordDiscard body checked.property tail.property⟩
    let ⟨(target, name, args), site⟩ ← callSite? statement
    let destination ← (lowerDestination scope target).toOption
    let reference ← globalReference? scope name
    if let .ok inputs := lowerArguments scope args then
      return ⟨.flat destination.val name reference inputs.val :: tail.val,
        .flat site destination.property inputs.property tail.property⟩
    else
      let inputs ← (lowerCallArguments scope receivers args).toOption
      return ⟨.nested destination.val name reference inputs.val :: tail.val,
        .nested site destination.property inputs.property tail.property⟩

inductive CallPlanTranslation (scope : Scope) {action : Type}
    (suite : Bool → List Source.Stmt → List action → Prop) : Source.Stmt → Plan action → Prop where
  | checked {body handlers otherwise cleanup first handler normal final}
      (present : body.isEmpty = false)
      (shape : (!handlers.isEmpty || (otherwise.isEmpty && !cleanup.isEmpty)) = true)
      (bodyCode : suite true body first)
      (handlerCode : SuiteHandlers scope (suite false) handlers handler)
      (elseCode : suite false otherwise normal) (cleanupCode : suite false cleanup final) :
      CallPlanTranslation scope suite (.try_ body handlers otherwise cleanup) ⟨first, handler, normal, final⟩

def checkCallPlan (scope : Scope) {action : Type}
    {suite : Bool → List Source.Stmt → List action → Prop}
    (lower : (inactive : Bool) → (source : List Source.Stmt) → Option {steps // suite inactive source steps}) :
    (source : Source.Stmt) → Option {plan // CallPlanTranslation scope suite source plan}
  | .try_ body handlers otherwise cleanup =>
    if present : body.isEmpty = false then do
      if shape : (!handlers.isEmpty || (otherwise.isEmpty && !cleanup.isEmpty)) = true then
        let first ← lower true body
        let handler ← handlersWith? scope (lower false) handlers
        let normal ← lower false otherwise
        let final ← lower false cleanup
        return ⟨⟨first.val, handler.val, normal.val, final.val⟩,
          .checked present shape first.property handler.property normal.property final.property⟩
      else none
    else none
  | _ => none

inductive ProtectedStep (scope : Scope) where
  | leaf (step : CallStep scope)
  | enter (plan : Plan (CallStep scope))
  | guarded (test : TupleFor.Test scope) (step : CallStep scope)

inductive ProtectedSuite (scope : Scope) (inactive : Bool) :
    List Source.Stmt → List (ProtectedStep scope) → Prop where
  | nil : ProtectedSuite scope inactive [] []
  | leaf {statement rest steps tail} (checked : CallSuite scope inactive [statement] steps)
      (remaining : ProtectedSuite scope inactive rest tail) :
      ProtectedSuite scope inactive (statement :: rest) (steps.map .leaf ++ tail)
  | enter {statement rest plan tail} (checked : CallPlanTranslation scope (CallSuite scope) statement plan)
      (remaining : ProtectedSuite scope inactive rest tail) :
      ProtectedSuite scope inactive (statement :: rest) (.enter plan :: tail)
  | guarded {condition statement callee points rest test step tail} (checked : TupleFor.TestOf scope condition test)
      (call : CallSite statement .discard callee [(.positional, .text points)])
      (arm : CallSuite scope inactive [statement] [step]) (remaining : ProtectedSuite scope inactive rest tail) :
      ProtectedSuite scope inactive (.if_ condition [statement] [] :: rest) (.guarded test step :: tail)

/-- One nested checked try may reuse the leaf suite in any reached phase.
A two-name disjunction can guard one checked discarded call on literal text. -/
def protectedSuite? (scope : Scope) (receivers : ModuleReceivers) (inactive : Bool) :
    (source : List Source.Stmt) → Option {steps // ProtectedSuite scope inactive source steps}
  | [] => some ⟨[], .nil⟩
  | .if_ condition [statement] [] :: rest => do
    let test ← TupleFor.nameOr? scope condition
    let ⟨(.discard, _, [(.positional, .text _)]), call⟩ ← callSite? statement | none
    let ⟨[step], arm⟩ ← callSuite? scope receivers inactive [statement] | none
    let tail ← protectedSuite? scope receivers inactive rest
    return ⟨.guarded test.val step :: tail.val, .guarded test.property call arm tail.property⟩
  | statement :: rest => do
    let tail ← protectedSuite? scope receivers inactive rest
    if let some nested := checkCallPlan scope (callSuite? scope receivers) statement then
      return ⟨.enter nested.val :: tail.val, .enter nested.property tail.property⟩
    else
      let leaf ← callSuite? scope receivers inactive [statement]
      return ⟨leaf.val.map .leaf ++ tail.val, .leaf leaf.property tail.property⟩

abbrev CallTranslation (scope : Scope) :=
  CallPlanTranslation scope (ProtectedSuite scope)

def checkCalls (scope : Scope) (receivers : ModuleReceivers) :
    (source : Source.Stmt) → Option {plan // CallTranslation scope source plan} :=
  checkCallPlan scope (protectedSuite? scope receivers)

end ExceptionalTry

/-- CPython 3.13.5 can interleave insertion with expression evaluation
above fifteen explicit pairs. The computed profile uses one build after
all operands for displays within this bound. -/
def computedDictionaryLimit : Nat := 15

/-- Source displays contribute one key and one value at each position. -/
inductive DictionaryItems (scope : Scope) :
    List (Option Source.Expr × Source.Expr) → List (CallArgument scope) → Prop where
  | nil : DictionaryItems scope [] []
  | cons {key value rest first second tail}
      (keyChecked : ArgumentTranslation scope key first)
      (valueChecked : ArgumentTranslation scope value second)
      (remaining : DictionaryItems scope rest tail) :
      DictionaryItems scope ((some key, value) :: rest) (first :: second :: tail)

def lowerDictionaryItems (scope : Scope) (receivers : ModuleReceivers) :
    (entries : List (Option Source.Expr × Source.Expr)) →
      Except Error {items // DictionaryItems scope entries items}
  | [] => .ok ⟨[], .nil⟩
  | (some key, value) :: rest => do
    let first ← lowerCallArgument scope receivers key
    let second ← lowerCallArgument scope receivers value
    let tail ← lowerDictionaryItems scope receivers rest
    return ⟨first.val :: second.val :: tail.val, .cons first.property second.property tail.property⟩
  | (none, _) :: _ => .error (.scalar .expressionProfile)

def integerAugment? : Source.BinaryOperator → Option Core.Closure.IntegerAugment
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .trueDiv => some .trueDiv
  | .floorDiv => some .floorDiv
  | .modulo => some .modulo
  | .pow => some .pow
  | .bitAnd => some .bitAnd
  | .bitOr => some .bitOr
  | .bitXor => some .bitXor
  | .shiftLeft => some .shiftLeft
  | .shiftRight => some .shiftRight
  | .matrixMul => none

/-- Module membership in metadata already certified by the linked-function compiler. -/
inductive CodeMetadata where
  | cellVars
  | codeNames

def CodeMetadata.attribute : CodeMetadata → String
  | .cellVars => "co_cellvars"
  | .codeNames => "co_names"

def CodeMetadata.field : CodeMetadata → Core.Closure.Executor.MetadataField
  | .cellVars => .cellvars
  | .codeNames => .codeNames

inductive Action (scope : Scope) where
  | defineGenerator (name : Name) (definition : Generator.Program)
  | classBody (body : ModuleClass.Code)
  | classSuiteInstance (plan : ClassSuiteInstance.Plan)
  | descriptorStore (plan : LinkedDescriptor.Store)
  | descriptorSet (plan : LinkedDescriptor.Set) (allowPlain : Bool)
  | classFieldStore (plan : LinkedDescriptor.ClassFieldStore)
  | descriptorFieldComparison (plan : LinkedDescriptor.FieldComparison)
  | descriptorAssertRead (plan : LinkedDescriptor.AssertRead)
  | methodClassBody (body : ModuleClass.MethodCode)
  | preparedClass (plan : Core.Closure.Executor.ClassStatement.Plan)
  | localImport (statement : LocalModules.Statement)
  | scalar (action : ModuleEntry.Action scope)
  | tupleFor (code : TupleFor.Code scope)
  | appendEach (target source receiver : Name)
  | rangeDictionaryStore (target receiver : Name) (inputs : List Int) (value : Core.Closure.GlobalTupleItem)
  | augAssign (name : Name) (reference : GlobalReference scope name)
      (operator : Core.Closure.IntegerAugment) (right : CallArgument scope)
  | exceptionalTry (plan : ExceptionalTry.Plan (ExceptionalTry.Step scope))
  | truthRaise (plan : TruthRaise.Plan scope)
  | proxyMembership (test : ProxyMembership.Test scope)
  | ownMembership (test : ProxyMembership.OwnTest scope)
  | constructMembership (test : ProxyMembership.OwnTest scope)
  | linkedOrder (plan : LinkedOrder.Plan scope)
  | linkedIndex (plan : LinkedIndex.Plan scope)
  | callClassCell (site : ClassCell.Site scope)
  | methodFreevars (test : MethodFreevars.Test scope)
  | functionAttributeStore (plan : FunctionAttributeStore.Plan scope)
  | functionModule (plan : FunctionModule.Plan scope)
  | moduleDoc (value : Core.Text)
  | checkDoc (plan : LiteralDoc.Plan)
  | defineDoc (name : Name) (child : ScopeTree)
      (parameters : Core.Closure.Parameters (frameLayout child.scope))
      (body : Compile.Closure.Body.Code (frameLayout child.scope)) (doc : Option Core.Text)
  | deleteGlobal (name : Name) (reference : GlobalReference scope name)
  | tryCalls (plan : ExceptionalTry.Plan (ExceptionalTry.ProtectedStep scope))
  | assertCall (plan : CallAssertion.Plan (CallArgument scope) (CallValue scope))
  | assertChainedMessage (test : CallAssertion.Plan (CallArgument scope) (CallValue scope)) (message : Name)
  | assertStarredListNone (test : StarredListAssertion scope)
  | assertPositionalNone (test : PositionalNoneAssertion scope)
  | bindText (name : Name) (reference : GlobalReference scope name) (value : Core.Text)
  | bindIdentityGenerator (name stop : Name)
  | assertIdentityList (plan : Core.Closure.Executor.IdentityList.Assertion)
  | callIdentityList (plan : Core.Closure.Executor.IdentityList.EqualityCall)
  | callKeywordCollector (plan : KeywordCollector.Plan)
  | assertImmediateLambda (plan : ImmediateLambdaPlan scope)
  | readInlineFunctionActual (plan : InlineFunctionActual.Plan)
  | defineFixedKeywordCollector (plan : FixedKeywordCollector.Definition)
  | callFixedKeywordCollector (site : FixedKeywordCollector.CallSite)
  | checkMappingTupleIndex (site : FixedKeywordCollector.Indexed)
  | bindDictionary (name : Name) (reference : GlobalReference scope name)
      (display : List Core.Module.Dictionary.Entry)
  | bindComputedDictionary (name : Name) (reference : GlobalReference scope name)
      (items : List (CallArgument scope))
  | readDictionary (name : Name) (reference : GlobalReference scope name) (test : Core.Module.Dictionary.Get)
  | clearDictionary (destination : Option Name) (call : Core.Module.Dictionary.Clear)
  | itemMutation (operation : ItemMutation (CallArgument scope))
  | sequenceUnpack (plan : SequenceUnpack (CallArgument scope))
  | textAssertion (plan : TextAssertion.Plan)
  | starredResidual (plan : StarredResidual.Plan)
  | sequenceRead (destination : Destination scope) (read : SequenceRead scope)
  | flatList (action : FlatListAction scope)
  | bindTuple (name : Name) (reference : GlobalReference scope name) (items : List Core.Closure.GlobalTupleItem)
  | assertNot (condition : Operand scope)
  | assertIntegerBuiltin (test : IntegerBuiltinTest scope)
  | assertBoolIdentity (test : BoolIdentityTest scope)
  | assertListConstruction (test : ListConstructionTest scope)
  | assertTupleChain (test : TupleChainTest scope)
  | textSliceGuard (test : TextSlice.Guard)
  | listIdentityGuard (guard : ListIdentity.Guard scope)
  /-- Read the current module binding once at this assertion. -/
  | keywordTuple (code : KeywordTuple.Code) (outer : GlobalReference scope "___assertEqual")
      (inner : GlobalReference scope code.inner)
  | assertVarNames (receiver : Name) (reference : GlobalReference scope receiver) (needle : List UInt32)
  | assertCodeMetadata (field : CodeMetadata) (receiver : Name)
      (reference : GlobalReference scope receiver) (needle : List UInt32)
  | decorate (name : Name) (reference : GlobalReference scope name) (child : ScopeTree)
      (parameters : Core.Closure.Parameters (frameLayout child.scope)) (code : Code (frameLayout child.scope))
      (saved : Option (Core.Closure.Call.PositionalDefaults parameters))
      (decorators : List DecoratedDefinition.Operand)
  | define (name : Name) (reference : GlobalReference scope name) (child : ScopeTree)
      (parameters : Core.Closure.Parameters (frameLayout child.scope)) (code : Code (frameLayout child.scope))
      (keywordDefault : Option (Fin (frameLayout child.scope).locals × Int) := none)
      (collectPositionals : Bool := false)
      (savedPositionals : Option (Core.Closure.Call.PositionalDefaults parameters) := none)
      (fixedNames : Option (List Name) := none)
  | call (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (arguments : List (Operand scope))
  | callLivePair (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (left right : Name) (leftRef : GlobalReference scope left) (rightRef : GlobalReference scope right)
  | callLiveFields (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (actuals : List LinkedDescriptor.LiveActual)
  | callTupleIdentity (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (test : TupleIdentity.Test)
  | callTupleFromListDisplay (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (contents : List Core.Module.Value) (remaining : Option (List (CallArgument scope)))
  | callListDisplay (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (display : ListDisplay.Display)
  | adjacentKeywordDiscard (name : Name) (reference : GlobalReference scope name) (value : Int)
  | nestedCall (destination : Destination scope) (name : Name) (reference : GlobalReference scope name)
      (arguments : List (CallArgument scope))
  | chainedCall (destination : Destination scope) (factory : Name) (reference : GlobalReference scope factory)
      (inputs : List (CallValue scope)) (arguments : List (CallArgument scope))
  | bindSetAlgebra (name : Name) (reference : GlobalReference scope name) (operator : SetOperator)
      (left right : SetOperand scope)
  | bindAttribute (name : Name) (reference : GlobalReference scope name) (read : AttributeRead scope)
  | bindClosure (name : Name) (reference : GlobalReference scope name) (receiver : ClosureObservation scope)
  | attributeCall (destination : Destination scope) (read : AttributeRead scope) (arguments : List (CallArgument scope))
  | classMethodChain (read : AttributeRead scope) (exact : read.field = Core.Closure.ClassMethod.getAttribute)
      (arguments : List (CallArgument scope))

def Action.conjunct {scope : Scope} : ComparisonConjunction.Check scope → Action scope
  | .scalar operand => .scalar (.assertion operand)
  | .call plan => .assertCall plan
  | .listEqual lhs rhs => .flatList (.equal lhs rhs)

abbrev Action.assertSequenceLength {scope : Scope} (test : SequenceLengthTest scope) : Action scope :=
  .assertIntegerBuiltin test.toIntegerBuiltin

inductive Translation (tree : ScopeTree) : Nat → List Source.Stmt → List (Action tree.scope) → Prop where
  | defineGenerator {index name declaration body rest child code tail}
      (located : tree.children[index]? = some child)
      (matched : child.scope.context.path = tree.scope.context.path ++ [index] ∧ child.scope.context.kind = .function)
      (reference : GlobalReference tree.scope name)
      (checked : Generator.check child.scope name declaration body = some code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest) (.defineGenerator name code :: tail)
  | done {index} (covered : index = tree.children.length) : Translation tree index [] []
  | classDef {index name bases source keywords firstLine rest child code tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (checked : ModuleClass.define? tree.scope child.scope name bases source keywords = some code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.classDef name bases source [] keywords firstLine :: rest) (.classBody code :: tail)
  | classDefMethod {index name bases source firstLine rest child code tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (checked : ModuleClass.defineMethods? tree.scope child name bases source = some code)
      (later : Translation tree (index + 1) rest tail) :
      Translation tree index (.classDef name bases source [] [] firstLine :: rest) (.methodClassBody code :: tail)
  | classDefSuiteInstance {index name bases source firstLine rest child plan tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (checked : ClassSuiteInstance.check? tree.scope child name bases source = some plan)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.classDef name bases source [] [] firstLine :: rest) (.classSuiteInstance plan :: tail)
  | descriptorStore {index statement plan rest tail}
      (checked : LinkedDescriptor.store? tree.scope statement = some plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.descriptorStore plan :: tail)
  | descriptorSet {index statement plan allowPlain rest tail}
      (checked : LinkedDescriptor.set? tree.scope statement = some plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.descriptorSet plan allowPlain :: tail)
  | classFieldStore {index statement plan rest tail}
      (checked : LinkedDescriptor.classFieldStore? tree.scope statement = some plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.classFieldStore plan :: tail)
  | descriptorFieldComparison {index statement plan rest tail}
      (checked : LinkedDescriptor.fieldComparison? tree.scope statement = some plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.descriptorFieldComparison plan :: tail)
  | descriptorAssertRead {index statement plan rest tail}
      (checked : LinkedDescriptor.assertRead? tree.scope statement = some plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.descriptorAssertRead plan :: tail)
  | classDefPrepared {index name bases source keywords firstLine rest child plan tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (checked : PreparedClass.checkStatement? ⟨.classDef name bases source [] keywords firstLine, firstLine⟩ = some plan)
      (bound : GlobalReference tree.scope name)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.classDef name bases source [] keywords firstLine :: rest) (.preparedClass plan :: tail)
  | classUse {index classes statement rest use tail}
      (checked : ModuleClass.use? tree.scope classes statement = some use)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.classBody use.code :: tail)
  | scalar {index statement rest actions tail}
      (first : ModuleEntry.Translation tree.scope [statement] actions) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (actions.map .scalar ++ tail)
  | appendEach {index target source receiver item rest tail}
      (targetRef : GlobalReference tree.scope target) (sourceRef : GlobalReference tree.scope source)
      (receiverRef : GlobalReference tree.scope receiver) (same : item = target)
      (next : Translation tree index rest tail) :
      Translation tree index
        (.for_ (.name target) (.name source)
          [.expression (.callWith (.attribute (.name receiver) "append") [(.positional, .name item)])] [] :: rest)
        (.appendEach target source receiver :: tail)
  | rangeDictionaryStore {index target receiver key iterator value arguments inputs rhs rest tail}
      (range : CallExpression iterator "range" arguments) (rangeRead : GlobalReference tree.scope "range")
      (globalTarget : GlobalReference tree.scope target) (globalReceiver : GlobalReference tree.scope receiver)
      (indexTarget : key = target) (checked : arguments.mapM exactIntActual? = some inputs)
      (bounded : inputs.length ≤ 3) (source : FlatTupleItem tree.scope value rhs)
      (remaining : Translation tree index rest tail) :
      Translation tree index
        (.for_ (.name target) iterator [.assignTargets [.subscript (.name receiver) (.name key)] value] [] :: rest)
        (.rangeDictionaryStore target receiver inputs rhs :: tail)
  | tupleFor {index target iterator body otherwise rest code tail}
      (checked : TupleFor.Checked tree.scope 0 [.for_ target iterator body otherwise] code)
      (remaining : Translation tree index rest tail) :
      Translation tree index (.for_ target iterator body otherwise :: rest) (.tupleFor code :: tail)
  | whileLoop {index condition body otherwise rest code tail}
      (checked : TupleFor.Checked tree.scope 0 [.while_ condition body otherwise] code)
      (remaining : Translation tree index rest tail) :
      Translation tree index (.while_ condition body otherwise :: rest) (.tupleFor code :: tail)
  | protectedSuite {index statement rest code tail}
      (checked : TupleFor.Checked tree.scope 0 [statement] code)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.tupleFor code :: tail)
  | augAssign {index name operator source op value reference rest tail}
      (checked : integerAugment? operator = some op)
      (right : ArgumentTranslation tree.scope source value)
      (remaining : Translation tree index rest tail) :
      Translation tree index (.augAssign name operator source :: rest) (.augAssign name reference op value :: tail)
  | starredResidual {index statement rest plan tail}
      (checked : StarredResidual.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.starredResidual plan :: tail)
  | unpack {index statement rest actions tail}
      (checked : Unpack.Translation tree.scope statement actions) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (actions.map .scalar ++ tail)
  | assertConjunction {index statement rest checks tail}
      (checked : ComparisonConjunction.Translation tree.scope statement checks)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (checks.map Action.conjunct ++ tail)
  | literalBooleanAssertion {index value rest tail} (remaining : Translation tree index rest tail) :
      Translation tree index (.assert_ (.boolean value) none :: rest)
        (.scalar (ModuleEntry.Action.assertion (.boolean value)).inLiteralArm :: tail)
  | normalTry {index statement rest actions tail}
      (selected : NormalTry.Translation tree.scope statement actions)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (actions.map .scalar ++ tail)
  | exceptionalTry {index statement rest plan tail}
      (checked : ExceptionalTry.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.exceptionalTry plan :: tail)
  | truthRaise {index statement rest plan tail}
      (checked : TruthRaise.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.truthRaise plan :: tail)
  | deleteGlobal {index name rest tail} (reference : GlobalReference tree.scope name)
      (next : Translation tree index rest tail) :
      Translation tree index (.deleteTargets [.name name] :: rest) (.deleteGlobal name reference :: tail)
  | moduleDoc {points value rest tail}
      (literal : Core.Text.ofPoints? points = some value) (remaining : Translation tree 0 rest tail) :
      Translation tree 0 (.expression (.text points) :: rest) (.moduleDoc value :: tail)
  | checkDoc {index statement rest plan tail}
      (checked : LiteralDoc.check? tree.scope statement = some plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.checkDoc plan :: tail)
  | defineDoc {index name declaration first body rest child parameters code doc tail}
      (checked : LiteralDoc.prefix? first = some doc)
      (definition : DefinitionTranslation tree index declaration body child parameters code)
      (_reference : GlobalReference tree.scope name)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration (first :: body) [] none :: rest)
        (.defineDoc name child parameters code doc :: tail)
  | functionModule {index statement rest plan tail}
      (checked : FunctionModule.Translation tree.scope statement plan)
      (next : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.functionModule plan :: tail)
  | proxyMembership {index statement rest test tail}
      (checked : ProxyMembership.Translation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.proxyMembership test :: tail)
  | ownMembership {index statement rest test tail}
      (checked : ProxyMembership.OwnTranslation tree.scope statement test)
      (next : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.ownMembership test :: tail)
  | constructMembership {index statement rest test tail}
      (checked : ProxyMembership.ConstructTranslation tree.scope statement test)
      (next : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.constructMembership test :: tail)
  | linkedOrder {index statement rest plan tail}
      (checked : LinkedOrder.Translation tree.scope statement plan)
      (next : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.linkedOrder plan :: tail)
  | linkedIndex {index statement rest plan tail}
      (checked : LinkedIndex.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.linkedIndex plan :: tail)
  | callClassCell {index statement rest site tail}
      (checked : ClassCell.Translation tree.scope statement site)
      (next : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callClassCell site :: tail)
  | methodFreevars {index statement rest test tail}
      (checked : MethodFreevars.Translation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.methodFreevars test :: tail)
  | functionAttributeStore {index statement rest plan tail}
      (checked : FunctionAttributeStore.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.functionAttributeStore plan :: tail)
  | tryCalls {index statement rest plan tail}
      (checked : ExceptionalTry.CallTranslation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.tryCalls plan :: tail)
  | bindIdentityGenerator {index statement rest name target outer stop tail}
      (binding : Binding statement name (.identityGenerator target outer))
      (rangeCall : CallExpression outer "range" [(.positional, .name stop)])
      (destination : GlobalReference tree.scope name) (constructor : GlobalReference tree.scope "range")
      (endpoint : GlobalReference tree.scope stop) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindIdentityGenerator name stop :: tail)
  | assertIdentityList {index statement rest plan tail}
      (checked : Generator.ListAssertion tree.scope statement plan) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertIdentityList plan :: tail)
  | callIdentityList {index statement rest plan tail}
      (checked : Generator.ListEqualityCall tree.scope statement plan) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callIdentityList plan :: tail)
  | callKeywordCollector {index statement rest plan tail}
      (checked : KeywordCollector.check? tree index statement = some plan)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest) (.callKeywordCollector plan :: tail)
  | assertImmediateLambda {index statement rest plan tail}
      (checked : immediateLambda? tree index statement = some plan)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest) (.assertImmediateLambda plan :: tail)
  | readInlineFunctionActual {index statement rest plan tail}
      (checked : InlineFunctionActual.check? tree index statement = some plan)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest) (.readInlineFunctionActual plan :: tail)
  | defineFixedKeywordCollector {index name declaration body rest child plan tail}
      (located : tree.children[index]? = some child)
      (checked : FixedKeywordCollector.definition? child name declaration body = some plan)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.defineFixedKeywordCollector plan :: tail)
  | callFixedKeywordCollector {index statement rest collectors keywordOnly assertionCollectors site tail}
      (checked : FixedKeywordCollector.call? tree.scope collectors keywordOnly assertionCollectors statement = some site)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callFixedKeywordCollector site :: tail)
  | checkMappingTupleIndex {index statement rest tuples site tail}
      (checked : FixedKeywordCollector.indexed? tree.scope tuples statement = some site)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.checkMappingTupleIndex site :: tail)
  | bindText {index statement rest name points reference value tail}
      (binding : Binding statement name (.text points)) (checked : Core.Text.ofPoints? points = some value)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindText name reference value :: tail)
  | bindDictionary {index statement rest name entries reference display tail}
      (binding : Binding statement name (.dictionary entries))
      (checked : entries.mapM Dictionary.entry? = some display)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindDictionary name reference display :: tail)
  | bindComputedDictionary {index statement rest name entries reference items tail}
      (binding : Binding statement name (.dictionary entries))
      (bounded : entries.length ≤ computedDictionaryLimit)
      (checked : DictionaryItems tree.scope entries items)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindComputedDictionary name reference items :: tail)
  | readDictionary {index statement rest name source reference test tail}
      (binding : Binding statement name source) (checked : Dictionary.checkedGet? tree.scope source = some test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.readDictionary name reference test :: tail)
  | clearDictionary {index statement rest destination call tail}
      (site : DictionaryClearSite tree.scope statement destination call)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.clearDictionary destination call :: tail)
  | flatList {index statement rest action tail} (checked : FlatListTranslation tree.scope statement action)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.flatList action :: tail)
  | sequenceRead {index statement rest destination read tail}
      (checked : SequenceReadStatement tree.scope statement destination read)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.sequenceRead destination read :: tail)
  | itemMutation {index statement rest operation tail}
      (checked : ItemMutationTranslation tree.scope statement operation)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.itemMutation operation :: tail)
  | sequenceUnpack {index statement rest plan tail}
      (checked : SequenceUnpackTranslation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.sequenceUnpack plan :: tail)
  | localImport {index source rest statement tail}
      (checked : LocalModules.Translation tree.scope source statement)
      (remaining : Translation tree index rest tail) :
      Translation tree index (source :: rest) (.localImport statement :: tail)
  | textAssertion {index statement rest plan tail}
      (checked : TextAssertion.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.textAssertion plan :: tail)
  | bindTuple {index statement rest name elements reference items tail}
      (binding : Binding statement name (.tuple elements)) (checked : FlatTupleItems tree.scope elements items)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindTuple name reference items :: tail)
  | assertNot {index condition operand rest tail}
      (translated : TestTranslation tree.scope condition operand)
      (remaining : Translation tree index rest tail) :
      Translation tree index (.assert_ (.unary .not_ condition) none :: rest) (.assertNot operand :: tail)
  | assertCall {index statement rest plan tail}
      (checked : CallAssertion.Translation tree.scope statement plan)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertCall plan :: tail)
  | assertChainedMessage {index statement rest test message tail}
      (checked : CallAssertion.MessageTranslation tree.scope statement (test, message))
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertChainedMessage test message :: tail)
  | assertStarredListNone {index statement rest test tail}
      (checked : StarredListAssertion.Translation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertStarredListNone test :: tail)
  | assertPositionalNone {index statement rest test tail}
      (checked : PositionalNoneAssertion.Translation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertPositionalNone test :: tail)
  | assertIntegerBuiltin {index statement test rest tail}
      (checked : IntegerBuiltinTranslation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertIntegerBuiltin test :: tail)
  | assertBoolIdentity {index statement test rest tail}
      (checked : BoolIdentityTranslation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertBoolIdentity test :: tail)
  | assertListConstruction {index statement test rest tail}
      (checked : ListConstructionTranslation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertListConstruction test :: tail)
  | assertTupleChain {index statement test rest tail}
      (checked : TupleChainTranslation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.assertTupleChain test :: tail)
  | listIdentityGuard {index statement guard rest tail}
      (checked : ListIdentity.Translation tree.scope statement guard)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.listIdentityGuard guard :: tail)
  | textSliceGuard {index statement test rest tail}
      (checked : TextSliceGuardTranslation tree.scope statement test)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.textSliceGuard test :: tail)
  | omittedIf {index statement value rest tail}
      (first : ClosedGuard.Omitted statement value) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) tail
  | keywordTuple {index statement rest code tail} (checked : KeywordTuple.check? statement = some code)
      (remaining : Translation tree index rest tail) {outer inner} :
      Translation tree index (statement :: rest) (.keywordTuple code outer inner :: tail)
  | assertVarNames {index receiver needle rest tail} (reference : GlobalReference tree.scope receiver)
      (remaining : Translation tree index rest tail) :
      Translation tree index
        (.assert_ (.comparison (.text needle)
          [(.in_, .attribute (.attribute (.name receiver) "__code__") "co_varnames")]) none :: rest)
        (.assertVarNames receiver reference needle :: tail)
  | assertCodeMetadata {index field receiver needle rest tail}
      (reference : GlobalReference tree.scope receiver) (remaining : Translation tree index rest tail) :
      Translation tree index
        (.assert_ (.comparison (.text needle)
          [(.in_, .attribute (.attribute (.name receiver) "__code__") field.attribute)]) none :: rest)
        (.assertCodeMetadata field receiver reference needle :: tail)
  | call {index statement rest target name arguments destination reference values tail}
      (site : CallSite statement target name arguments) (result : destination.placement = target)
      (operandOrder : Positional tree.scope arguments values) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.call destination name reference values :: tail)
  | callLivePair {index statement rest target name destination reference left right lhs rhs tail}
      (site : CallSite statement target name [(.positional, .name left), (.positional, .name right)])
      (result : destination.placement = target) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callLivePair destination name reference left right lhs rhs :: tail)
  | callLiveFields {index statement rest target name arguments destination reference actuals tail}
      (site : CallSite statement target name arguments) (result : destination.placement = target)
      (operands : LiveActuals tree.scope arguments actuals) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callLiveFields destination name reference actuals :: tail)
  | callTupleIdentity {index statement rest target name arguments destination reference test tail}
      (site : CallSite statement target name arguments) (result : destination.placement = target)
      (operand : TupleIdentity.Argument tree.scope arguments test) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callTupleIdentity destination name reference test :: tail)
  | callTupleFromListDisplay {index statement rest target name arguments destination reference contents operands tail}
      (site : CallSite statement target name arguments) (result : destination.placement = target)
      (checked : TupleListDisplayArguments tree.scope name arguments contents operands)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callTupleFromListDisplay destination name reference contents operands :: tail)
  | callListDisplay {index statement rest target name arguments destination reference display tail}
      (site : CallSite statement target name arguments) (result : destination.placement = target)
      (checked : ListDisplay.Argument tree.scope arguments display)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.callListDisplay destination name reference display :: tail)
  | nestedCall {index statement rest target name arguments destination reference values tail}
      (site : CallSite statement target name arguments) (result : destination.placement = target)
      (operandOrder : CallArguments tree.scope arguments values) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.nestedCall destination name reference values :: tail)
  | chainedCall {index statement rest target callee arguments factory inputs destination reference first values tail}
      (site : CallTargetSite statement target callee arguments) (result : destination.placement = target)
      (factoryCall : CallExpression callee factory inputs) (factoryOrder : PositionalValues tree.scope inputs first)
      (operandOrder : CallArguments tree.scope arguments values) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.chainedCall destination factory reference first values :: tail)
  | bindSetAlgebra {index statement rest name reference sourceOp operator left right lhs rhs tail}
      (binding : Binding statement name (.binary sourceOp left right))
      (op : setOperator? sourceOp = some operator)
      (first : SetOperandTranslation tree.scope left lhs) (second : SetOperandTranslation tree.scope right rhs)
      (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindSetAlgebra name reference operator lhs rhs :: tail)
  | bindAttribute {index statement rest name reference read tail}
      (binding : Binding statement name read.source) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindAttribute name reference read :: tail)
  | bindClosure {index statement rest name reference receiver tail}
      (binding : Binding statement name receiver.source) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.bindClosure name reference receiver :: tail)
  | attributeCall {index statement rest target arguments destination read values tail}
      (site : CallTargetSite statement target read.source arguments) (result : destination.placement = target)
      (order : CallArguments tree.scope arguments values) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.attributeCall destination read values :: tail)
  | classMethodChain {index statement rest callee arguments read values tail}
      (site : CallTargetSite statement .discard callee [])
      (getter : CallTargetExpression callee read.source arguments)
      (exact : read.field = Core.Closure.ClassMethod.getAttribute)
      (order : CallArguments tree.scope arguments values) (remaining : Translation tree index rest tail) :
      Translation tree index (statement :: rest) (.classMethodChain read exact values :: tail)
  | defineCollector {index name declaration body rest child reference parameters code tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (signature : Compile.Closure.Body.positionalCollector? child.scope declaration = some parameters)
      (checked : Compile.Closure.Body.Translation child 0 body code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.define name reference child parameters code none true :: tail)
  | defineSavedPositionals {index name declaration body rest child reference parameters code saved tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (signature : Compile.Closure.Body.savedIntDefaults? child.scope declaration = some ⟨parameters, saved⟩)
      (checked : Compile.Closure.Body.Translation child 0 body code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.define name reference child parameters (retainSavedDefinitionResult child.scope declaration body code)
          none false (some saved) ((Compile.Closure.fixedNames? child.scope parameters declaration).map (·.val)) :: tail)
  | defineSavedDefinitionCollector {index name declaration body rest child reference parameters code saved tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (signature : savedDefinitionCollector? child.scope declaration body = some ⟨parameters, saved⟩)
      (checked : Compile.Closure.Body.Translation child 0 body code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.define name reference child parameters (retainSavedDefinitionResult child.scope declaration body code)
          none true (some saved) :: tail)
  | decorate {index name declaration body sources rest child reference parameters code saved decorators tail}
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (operands : DecoratedDefinition.check? tree.scope sources = some decorators)
      (signature : DecoratedDefinition.signature? child.scope declaration = some ⟨parameters, saved⟩)
      (checked : Compile.Closure.Body.Translation child 0 body code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body sources none :: rest)
        (.decorate name reference child parameters code saved decorators :: tail)
  | define {index name declaration body rest child reference parameters code tail}
      (definition : DefinitionTranslation tree index declaration body child parameters code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.define name reference child parameters code :: tail)
  | defineSavedLambda {index statement name declaration body rest child reference parameters code saved tail}
      (binding : Compile.Closure.Body.Assignment statement name (.lambda declaration body))
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (signature : savedLambdaDefaults? child.scope declaration body = some ⟨parameters, saved⟩)
      (checked : Compile.Closure.Body.Translation child 0 [.return_ (some body)] code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest)
        (.define name reference child parameters (retainSavedLambdaResult code) none false (some saved) :: tail)
  | defineSavedLambdaCollector {index statement name declaration body rest child reference parameters code saved tail}
      (binding : Compile.Closure.Body.Assignment statement name (.lambda declaration body))
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (signature : savedLambdaCollector? child.scope declaration body = some ⟨parameters, saved⟩)
      (checked : Compile.Closure.Body.Translation child 0 [.return_ (some body)] code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest)
        (.define name reference child parameters (retainSavedLambdaResult code) none true (some saved) :: tail)
  | defineLambdaCollector {index statement name declaration body rest child reference parameters code tail}
      (binding : Compile.Closure.Body.Assignment statement name (.lambda declaration body))
      (found : tree.children[index]? = some child)
      (located : child.scope.context.path = tree.scope.context.path ++ [index])
      (functionScope : child.scope.context.kind = .function)
      (signature : Compile.Closure.Body.positionalCollector? child.scope declaration = some parameters)
      (checked : Compile.Closure.Body.Translation child 0 [.return_ (some body)] code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest)
        (.define name reference child parameters code none true :: tail)
  | defineLambda {index statement name declaration body rest child reference parameters code tail}
      (binding : Compile.Closure.Body.Assignment statement name (.lambda declaration body))
      (definition : DefinitionTranslation tree index declaration [.return_ (some body)] child parameters code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (statement :: rest) (.define name reference child parameters code :: tail)
  | defineLiteralKeywordDefault {index name declaration body rest child reference parameter slot value code tail}
      (located : tree.children[index]? = some child)
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (kind : child.scope.context.kind = .function)
      (shape : LiteralKeywordDefault parameter value declaration body)
      (binding : Compile.Closure.SlotTranslation child.scope parameter (.local slot))
      (functionBody : Compile.Closure.Body.Translation child 0 body code)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.define name reference child ⟨[], .nil⟩ code (some (slot, value)) :: tail)
  | defineThenKeywordDiscard {index name declaration body statement rest child reference parameters code value tail}
      (definition : DefinitionTranslation tree index declaration body child parameters code)
      (call : AdjacentKeywordDiscard name declaration statement value)
      (remaining : Translation tree (index + 1) rest tail) :
      Translation tree index (.functionDef name declaration body [] none :: statement :: rest)
        (.define name reference child parameters code :: .adjacentKeywordDiscard name reference value :: tail)

/-- Attribute sites in the module profile use names introduced by chained
construction or their aliases. Runtime reads still check the live receiver. -/
def lowerPlan (tree : ScopeTree) (index : Nat) (source : List Source.Stmt) (receivers : ModuleReceivers := {}) :
    Except Error {actions // Translation tree index source actions} :=
  match source with
  | [] =>
    if covered : index = tree.children.length then .ok ⟨[], .done covered⟩
    else .error (.functionScope tree.scope.context.path)
  | .for_ (.name target) iterator [.assignTargets [.subscript (.name receiver) (.name key)] value] [] :: rest => do
    let some ⟨("range", arguments), range⟩ := callExpression? iterator | throw (.scalar .statementProfile)
    let some rangeRead := globalReference? tree.scope "range" | throw (.unresolvedGlobal "range")
    let some targetRef := globalReference? tree.scope target | throw (.unresolvedGlobal target)
    let some receiverRef := globalReference? tree.scope receiver | throw (.unresolvedGlobal receiver)
    if same : key = target then
      match checked : arguments.mapM exactIntActual? with
      | some inputs =>
        if bounded : inputs.length ≤ 3 then
          let rhs ← lowerFlatTupleItem tree.scope value
          let tail ← lowerPlan tree index rest { receivers with
            instances := receivers.instances.filter (· != target)
            dictionaries := receivers.dictionaries.filter (· != target) }
          return ⟨.rangeDictionaryStore target receiver inputs rhs.val :: tail.val,
            .rangeDictionaryStore range rangeRead targetRef receiverRef same checked bounded rhs.property tail.property⟩
        else throw .argumentProfile
      | none => throw .argumentProfile
    else throw (.scalar .statementProfile)
  | .for_ (.name target) (.name source)
      [.expression (.callWith (.attribute (.name receiver) "append") [(.positional, .name item)])] [] :: rest => do
    if same : item = target then
      let some targetRef := globalReference? tree.scope target | throw (.unresolvedGlobal target)
      let some sourceRef := globalReference? tree.scope source | throw (.unresolvedGlobal source)
      let some receiverRef := globalReference? tree.scope receiver | throw (.unresolvedGlobal receiver)
      let tail ← lowerPlan tree index rest { receivers with
        instances := receivers.instances.filter (· != target)
        dictionaries := receivers.dictionaries.filter (· != target) }
      return ⟨.appendEach target source receiver :: tail.val,
        .appendEach targetRef sourceRef receiverRef same tail.property⟩
    else throw (.scalar .statementProfile)
  | .for_ target iterator body otherwise :: rest => do
    let some code := TupleFor.check tree.scope 0 [.for_ target iterator body otherwise] |
      throw (.scalar .statementProfile)
    let tail ← lowerPlan tree index rest (receivers.afterLoop code.val)
    return ⟨.tupleFor code.val :: tail.val, .tupleFor code.property tail.property⟩
  | .while_ condition body otherwise :: rest => do
    let some code := TupleFor.check tree.scope 0 [.while_ condition body otherwise] |
      throw (.scalar .statementProfile)
    let tail ← lowerPlan tree index rest (receivers.afterLoop code.val)
    return ⟨.tupleFor code.val :: tail.val, .whileLoop code.property tail.property⟩
  | .augAssign name operator source :: rest => do
    match checked : integerAugment? operator with
    | none => throw (.scalar .statementProfile)
    | some op =>
      let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      let right ← lowerCallArgument tree.scope receivers source
      let tail ← lowerPlan tree index rest { receivers with
        instances := receivers.instances.filter (· != name)
        dictionaries := receivers.dictionaries.filter (· != name) }
      return ⟨.augAssign name reference op right.val :: tail.val, .augAssign checked right.property tail.property⟩
  | .classDef name bases body [] keywords firstLine :: rest => do
    let path := tree.scope.context.path ++ [index]
    match found : tree.children[index]? with
    | none => throw (.functionScope path)
    | some child =>
      if located : child.scope.context.path = path then
        let after := { receivers with
          classes := name :: receivers.classes
          classSuiteConstructs := receivers.classSuiteConstructs.filter (fun (owner, _) => owner != name) }
        match checked : ModuleClass.define? tree.scope child.scope name bases body keywords with
        | some code =>
          let tail ← lowerPlan tree (index + 1) rest after
          return ⟨.classBody code :: tail.val, .classDef found located checked tail.property⟩
        | none =>
          if empty : keywords = [] then
            match method : ModuleClass.defineMethods? tree.scope child name bases body with
            | none =>
              match suite : ClassSuiteInstance.check? tree.scope child name bases body with
              | none => throw (.moduleClassProfile name)
              | some plan =>
                let fields : List (Name × ClassSuiteInstance.Operand) :=
                  plan.stores.reverse.foldl (fun fields (field, operand) =>
                    if fields.any (fun entry => entry.1 == field) then fields else (field, operand) :: fields) []
                let candidates := fields.filterMap fun
                  | (field, .construct _) => some (name, field)
                  | _ => none
                let tail ← lowerPlan tree (index + 1) rest
                  { after with classSuiteConstructs := candidates ++ after.classSuiteConstructs }
                return ⟨.classSuiteInstance plan :: tail.val,
                  empty.symm ▸ .classDefSuiteInstance found located suite tail.property⟩
            | some code =>
              let hasSetter := match code with
                | .ordinary (.defineClassMethod _ _ _ "__set__" ..) => true
                | _ => after.hasLinkedSetter
              let hasGetter := match code with
                | .ordinary (.defineClassMethod _ _ _ "__get__" ..) => true
                | _ => after.hasLinkedGetter
              let tail ← lowerPlan tree (index + 1) rest
                { after with hasLinkedSetter := hasSetter, hasLinkedGetter := hasGetter }
              return ⟨.methodClassBody code :: tail.val, empty.symm ▸ .classDefMethod found located method tail.property⟩
          else
            let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
            match prepared : PreparedClass.checkStatement? ⟨.classDef name bases body [] keywords firstLine, firstLine⟩ with
            | none => throw (.moduleClassProfile name)
            | some plan =>
              let tail ← lowerPlan tree (index + 1) rest { after with
                instances := after.instances.filter (· != name)
                dictionaries := after.dictionaries.filter (· != name) }
              return ⟨.preparedClass plan :: tail.val, .classDefPrepared found located prepared reference tail.property⟩
      else throw (.functionScope path)
  | .classDef name .. :: _ => .error (.moduleClassProfile name)
  | .functionDef name declaration body (first :: sources) none :: rest => do
    let decoratorsSource := first :: sources
    if operands : (DecoratedDefinition.check? tree.scope decoratorsSource).isSome then
      let decorators := (DecoratedDefinition.check? tree.scope decoratorsSource).get operands
      let path := tree.scope.context.path ++ [index]
      match found : tree.children[index]? with
      | none => throw (.functionScope path)
      | some child =>
        if located : child.scope.context.path = path ∧ child.scope.context.kind = .function then
          let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
          match signature : DecoratedDefinition.signature? child.scope declaration with
          | none => throw (.functionBody .parameterProfile)
          | some ⟨parameters, saved⟩ =>
            let code ← (Compile.Closure.Body.lowerBodyWith child true 0 body).mapError .functionBody
            -- Either a selector or an application can rebind an arbitrary module name.
            let tail ← lowerPlan tree (index + 1) rest (receivers.keep fun _ => false)
            return ⟨.decorate name reference child parameters code.val saved decorators :: tail.val,
              .decorate found located.1 located.2 (Option.some_get operands).symm signature code.property tail.property⟩
        else throw (.functionScope path)
    else throw (.scalar .statementProfile)
  | .functionDef name declaration body [] none :: rest => do
    let path := tree.scope.context.path ++ [index]
    match located : tree.children[index]? with
    | none => throw (.functionScope path)
    | some child =>
      if scopeMatches : child.scope.context.path = path ∧ child.scope.context.kind = .function then
        let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
        if k : (FixedKeywordCollector.definition? child name declaration body).isSome then
          let plan := (FixedKeywordCollector.definition? child name declaration body).get k
          let reached := { receivers with
            mappingCollectors := receivers.mappingCollectors.filter (· != name),
            keywordOnlyCollectors := receivers.keywordOnlyCollectors.filter (· != name),
            mappingTuples := receivers.mappingTuples.filter (· != name),
            assertionCollectors := receivers.assertionCollectors.filter (· != name) }
          let reached := match plan.body with
            | .checkedBody _ => { reached with assertionCollectors := name :: reached.assertionCollectors }
            | .returnMembers _ =>
              if plan.signature.collectKeywords then { reached with mappingCollectors := name :: reached.mappingCollectors }
              else { reached with keywordOnlyCollectors := name :: reached.keywordOnlyCollectors }
          let tail ← lowerPlan tree (index + 1) rest reached
          return ⟨.defineFixedKeywordCollector plan :: tail.val,
            .defineFixedKeywordCollector located (Option.some_get k).symm tail.property⟩
        let receivers := { receivers with
          mappingCollectors := receivers.mappingCollectors.filter (· != name),
          keywordOnlyCollectors := receivers.keywordOnlyCollectors.filter (· != name),
          mappingTuples := receivers.mappingTuples.filter (· != name),
          assertionCollectors := receivers.assertionCollectors.filter (· != name) }
        match split : body with
        | first :: suite =>
          if doc : (LiteralDoc.prefix? first).isSome then
            let parameters ← (Compile.Closure.Body.checkParameters child.scope declaration).mapError .functionBody
            let code ← (Compile.Closure.Body.lowerBodyWith child true 0 suite).mapError .functionBody
            let definition : DefinitionTranslation tree index declaration suite child parameters.val code.val :=
              ⟨located, scopeMatches.1, scopeMatches.2, parameters.property.1, parameters.property.2, code.property⟩
            let tail ← lowerPlan tree (index + 1) rest receivers
            return ⟨.defineDoc name child parameters.val code.val ((LiteralDoc.prefix? first).get doc) :: tail.val,
              split.symm ▸ .defineDoc (Option.some_get doc).symm definition reference tail.property⟩
        | [] => pure ()
        if h : (Generator.check child.scope name declaration body).isSome then
          let code := (Generator.check child.scope name declaration body).get h
          have checked : Generator.check child.scope name declaration body = some code :=
            (Option.some_get h).symm
          let tail ← lowerPlan tree (index + 1) rest receivers
          return ⟨.defineGenerator name code :: tail.val,
            .defineGenerator located scopeMatches reference checked tail.property⟩
        if let some checked := literalKeywordDefault? declaration body then
          let destination ← (Compile.Closure.Body.lowerSlot child.scope checked.val.1).mapError .functionBody
          match bound : destination.val with
          | .local slot =>
            let code ← (Compile.Closure.Body.lowerBodyWith child true 0 body).mapError .functionBody
            let tail ← lowerPlan tree (index + 1) rest receivers
            return ⟨.define name reference child ⟨[], .nil⟩ code.val (some (slot, checked.val.2)) :: tail.val,
              .defineLiteralKeywordDefault located scopeMatches.1 scopeMatches.2 checked.property
                (bound ▸ destination.property) code.property tail.property⟩
          | _ => throw (.functionBody .parameterProfile)
        match signature : Compile.Closure.Body.savedIntDefaults? child.scope declaration with
        | some ⟨parameters, saved⟩ =>
          let code ← (Compile.Closure.Body.lowerBodyWith child true 0 body).mapError .functionBody
          let tail ← lowerPlan tree (index + 1) rest receivers
          return ⟨.define name reference child parameters (retainSavedDefinitionResult child.scope declaration body code.val)
              none false (some saved) ((Compile.Closure.fixedNames? child.scope parameters declaration).map (·.val)) :: tail.val,
            .defineSavedPositionals located scopeMatches.1 scopeMatches.2 signature code.property tail.property⟩
        | none => pure ()
        match signature : savedDefinitionCollector? child.scope declaration body with
        | some ⟨parameters, saved⟩ =>
          let code ← (Compile.Closure.Body.lowerBodyWith child true 0 body).mapError .functionBody
          let tail ← lowerPlan tree (index + 1) rest receivers
          return ⟨.define name reference child parameters (retainSavedDefinitionResult child.scope declaration body code.val)
              none true (some saved) :: tail.val,
            .defineSavedDefinitionCollector located scopeMatches.1 scopeMatches.2 signature code.property tail.property⟩
        | none => pure ()
        match checked : Compile.Closure.Body.positionalCollector? child.scope declaration with
        | some parameters =>
          let code ← (Compile.Closure.Body.lowerBodyWith child true 0 body).mapError .functionBody
          let tail ← lowerPlan tree (index + 1) rest receivers
          return ⟨.define name reference child parameters code.val none true :: tail.val,
            .defineCollector located scopeMatches.1 scopeMatches.2 checked code.property tail.property⟩
        | none =>
          let parameters ← (Compile.Closure.Body.checkParameters child.scope declaration).mapError .functionBody
          let code ← (Compile.Closure.Body.lowerBodyWith child true 0 body).mapError .functionBody
          let definition : DefinitionTranslation tree index declaration body child parameters.val code.val :=
            ⟨located, scopeMatches.1, scopeMatches.2, parameters.property.1, parameters.property.2, code.property⟩
          let action := Action.define name reference child parameters.val code.val
          match adjacent : rest with
          | statement :: remaining =>
            if let some call := adjacentKeywordDiscard? name declaration statement then
              let tail ← lowerPlan tree (index + 1) remaining receivers
              return ⟨action :: .adjacentKeywordDiscard name reference call.val :: tail.val,
                adjacent.symm ▸ .defineThenKeywordDiscard definition call.property tail.property⟩
            let tail ← lowerPlan tree (index + 1) (statement :: remaining) receivers
            return ⟨action :: tail.val, adjacent.symm ▸ .define definition tail.property⟩
          | [] =>
            let tail ← lowerPlan tree (index + 1) [] receivers
            return ⟨action :: tail.val, adjacent.symm ▸ .define definition tail.property⟩
      else throw (.functionScope path)
  | .assert_ (.comparison (.text needle)
      [(.in_, .attribute (.attribute (.name receiver) "__code__") "co_varnames")]) none :: rest => do
    let some reference := globalReference? tree.scope receiver | throw (.unresolvedGlobal receiver)
    let tail ← lowerPlan tree index rest receivers
    return ⟨.assertVarNames receiver reference needle :: tail.val, .assertVarNames reference tail.property⟩
  | .assert_ (.comparison (.text needle)
      [(.in_, .attribute (.attribute (.name receiver) "__code__") "co_cellvars")]) none :: rest => do
    let some reference := globalReference? tree.scope receiver | throw (.unresolvedGlobal receiver)
    let tail ← lowerPlan tree index rest receivers
    return ⟨.assertCodeMetadata .cellVars receiver reference needle :: tail.val,
      .assertCodeMetadata (field := .cellVars) reference tail.property⟩
  | .assert_ (.comparison (.text needle)
      [(.in_, .attribute (.attribute (.name receiver) "__code__") "co_names")]) none :: rest => do
    let some reference := globalReference? tree.scope receiver | throw (.unresolvedGlobal receiver)
    let tail ← lowerPlan tree index rest receivers
    return ⟨.assertCodeMetadata .codeNames receiver reference needle :: tail.val,
      .assertCodeMetadata (field := .codeNames) reference tail.property⟩
  | .assert_ (.boolean value) none :: rest => do
    let tail ← lowerPlan tree index rest receivers
    return ⟨.scalar (ModuleEntry.Action.assertion (.boolean value)).inLiteralArm :: tail.val,
      .literalBooleanAssertion tail.property⟩
  | .assert_ (.comparison (.call (.lambda params body) args) [(.eq, expected)]) none :: rest => do
    let statement := Source.Stmt.assert_ (.comparison (.call (.lambda params body) args) [(.eq, expected)]) none
    match checked : immediateLambda? tree index statement with
    | none => throw (.scalar .expressionProfile)
    | some plan =>
      let tail ← lowerPlan tree (index + 1) rest receivers
      return ⟨.assertImmediateLambda plan :: tail.val, .assertImmediateLambda checked tail.property⟩
  | .assert_ (.comparison (.callWith (.lambda params body) args) [(.eq, expected)]) none :: rest => do
    let statement := Source.Stmt.assert_ (.comparison (.callWith (.lambda params body) args) [(.eq, expected)]) none
    match checked : immediateLambda? tree index statement with
    | none => throw (.scalar .expressionProfile)
    | some plan =>
      let tail ← lowerPlan tree (index + 1) rest receivers
      return ⟨.assertImmediateLambda plan :: tail.val, .assertImmediateLambda checked tail.property⟩
  | .assert_ (.unary .not_ condition) none :: rest => do
    let statement := Source.Stmt.assert_ (.unary .not_ condition) none
    if checked : (ModuleClass.use? tree.scope receivers.classes statement).isSome then
      let use := (ModuleClass.use? tree.scope receivers.classes statement).get checked
      let tail ← lowerPlan tree index rest receivers
      return ⟨.classBody use.code :: tail.val, .classUse (Option.some_get checked).symm tail.property⟩
    else
      match lowerTest tree.scope condition with
      | .ok operand =>
        let tail ← lowerPlan tree index rest receivers
        return ⟨.assertNot operand.val :: tail.val, .assertNot operand.property tail.property⟩
      | .error error =>
        let some checked := TextAssertion.check tree.scope statement | throw (.scalar error)
        let tail ← lowerPlan tree index rest receivers
        return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
  | .deleteTargets [.name name] :: rest => do
    let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
    let tail ← lowerPlan tree index rest (receivers.keep (· != name))
    return ⟨.deleteGlobal name reference :: tail.val, .deleteGlobal reference tail.property⟩
  | statement :: rest => do
    if checked : (LiteralDoc.check? tree.scope statement).isSome then
      let plan := (LiteralDoc.check? tree.scope statement).get checked
      let tail ← lowerPlan tree index rest receivers
      return ⟨.checkDoc plan :: tail.val, .checkDoc (Option.some_get checked).symm tail.property⟩
    if checked : (InlineFunctionActual.check? tree index statement).isSome then
      let plan := (InlineFunctionActual.check? tree index statement).get checked
      let tail ← lowerPlan tree (index + 1) rest receivers
      return ⟨.readInlineFunctionActual plan :: tail.val,
        .readInlineFunctionActual (Option.some_get checked).symm tail.property⟩
    let collectorCall := FixedKeywordCollector.call? tree.scope receivers.mappingCollectors
      receivers.keywordOnlyCollectors receivers.assertionCollectors statement
    if checked : collectorCall.isSome then
      let site := collectorCall.get checked
      let reached := match site.target with
        | .check .. | .assertNone => receivers
        | .store destination =>
          { receivers with
            mappingCollectors := receivers.mappingCollectors.filter (· != destination),
            keywordOnlyCollectors := receivers.keywordOnlyCollectors.filter (· != destination),
            assertionCollectors := receivers.assertionCollectors.filter (· != destination),
            mappingTuples := if receivers.mappingCollectors.contains site.callee then destination :: receivers.mappingTuples
              else receivers.mappingTuples.filter (· != destination),
            dictionaries := receivers.dictionaries.filter (· != destination),
            instances := receivers.instances.filter (· != destination) }
      let tail ← lowerPlan tree index rest reached
      return ⟨.callFixedKeywordCollector site :: tail.val,
        .callFixedKeywordCollector (Option.some_get checked).symm tail.property⟩
    if checked : (FixedKeywordCollector.indexed? tree.scope receivers.mappingTuples statement).isSome then
      let site := (FixedKeywordCollector.indexed? tree.scope receivers.mappingTuples statement).get checked
      let tail ← lowerPlan tree index rest receivers
      return ⟨.checkMappingTupleIndex site :: tail.val,
        .checkMappingTupleIndex (Option.some_get checked).symm tail.property⟩
    let receivers := match Compile.Closure.Body.assignment? statement with
      | some ⟨(name, value), _⟩ =>
        let carry (members : List Name) :=
          let rest := members.filter (· != name)
          match value with
          | .name source => if members.contains source then name :: rest else rest
          | _ => rest
        { receivers with mappingCollectors := carry receivers.mappingCollectors,
                         mappingTuples := carry receivers.mappingTuples,
                         keywordOnlyCollectors := carry receivers.keywordOnlyCollectors,
                         assertionCollectors := carry receivers.assertionCollectors,
                         classInstances := carry receivers.classInstances }
      | none => receivers
    if checked : (KeywordCollector.check? tree index statement).isSome then
      let plan := (KeywordCollector.check? tree index statement).get checked
      let after := match plan.consumer with
        | .bind name => { receivers with instances := receivers.instances.filter (· != name)
                                         dictionaries := name :: receivers.dictionaries }
        | .call .. => receivers
      let tail ← lowerPlan tree (index + 1) rest after
      return ⟨.callKeywordCollector plan :: tail.val, .callKeywordCollector (Option.some_get checked).symm tail.property⟩
    else if let some checked := Generator.listEqualityCall? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.callIdentityList checked.val :: tail.val, .callIdentityList checked.property tail.property⟩
    else if let some checked := Generator.listAssertion? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertIdentityList checked.val :: tail.val, .assertIdentityList checked.property tail.property⟩
    else if let some checked := TextAssertion.listSliceAssertion? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
    else if let some checked := TextAssertion.rsplitAssertion? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
    else if checked : (KeywordTuple.check? statement).isSome then
      let code := (KeywordTuple.check? statement).get checked
      let some outer := globalReference? tree.scope "___assertEqual" | throw (.unresolvedGlobal "___assertEqual")
      let some inner := globalReference? tree.scope code.inner | throw (.unresolvedGlobal code.inner)
      let tail ← lowerPlan tree index rest receivers
      return ⟨.keywordTuple code outer inner :: tail.val,
        .keywordTuple (Option.some_get checked).symm tail.property⟩
    else if let some checked := LocalModules.check tree.scope receivers.localModules statement then
      let after := { receivers with localModules := checked.val.moduleNames receivers.localModules }
      let tail ← lowerPlan tree index rest after
      return ⟨.localImport checked.val :: tail.val, .localImport checked.property tail.property⟩
    else if let some checked := ClosedGuard.omitted? statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨tail.val, .omittedIf checked.property tail.property⟩
    else if let some checked := (LinkedDescriptor.checkFieldComparison tree.scope statement).filter
        (fun plan => receivers.hasLinkedGetter &&
          receivers.classSuiteConstructs.contains (plan.val.receiver, plan.val.field) &&
          match plan.val.use with | .assert_ => true | .discard => false) then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.descriptorFieldComparison checked.val :: tail.val,
        .descriptorFieldComparison checked.property tail.property⟩
    else if checked : (ModuleClass.use? tree.scope receivers.classes statement).isSome then
      let use := (ModuleClass.use? tree.scope receivers.classes statement).get checked
      let candidates := match use.aliasName, (binding? statement).map Subtype.val with
        | some destination, some (_, .name original) =>
          receivers.classSuiteConstructs.filterMap (fun (owner, field) =>
            if owner == original then some (destination, field) else none) ++
          receivers.classSuiteConstructs.filter (fun (owner, _) => owner != destination)
        | _, _ => receivers.classSuiteConstructs
      let after := { receivers with
        classes := use.aliasName.toList ++ receivers.classes
        classSuiteConstructs := candidates }
      let tail ← lowerPlan tree index rest after
      return ⟨.classBody use.code :: tail.val, .classUse (Option.some_get checked).symm tail.property⟩
    -- Class attributes already have their own checked profile and take precedence.
    else if let some checked := FunctionModule.check? tree.scope statement then
      let after := match checked.val.use with
        | .bind .. => {}
        | _ => receivers
      let tail ← lowerPlan tree index rest after
      return ⟨.functionModule checked.val :: tail.val, .functionModule checked.property tail.property⟩
    else if let some selected := NormalTry.check tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨selected.val.map .scalar ++ tail.val, .normalTry selected.property tail.property⟩
    else if let some checked := ExceptionalTry.check tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.exceptionalTry checked.val :: tail.val, .exceptionalTry checked.property tail.property⟩
    else if let some checked := ExceptionalTry.checkCalls tree.scope receivers statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.tryCalls checked.val :: tail.val, .tryCalls checked.property tail.property⟩
    else if let some checked := TupleFor.protected? tree.scope statement then
      let tail ← lowerPlan tree index rest (receivers.afterLoop checked.val)
      return ⟨.tupleFor checked.val :: tail.val, .protectedSuite checked.property tail.property⟩
    else if let some test := integerBuiltinTest? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertIntegerBuiltin test.val :: tail.val, .assertIntegerBuiltin test.property tail.property⟩
    else if let some test := boolIdentityTest? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertBoolIdentity test.val :: tail.val, .assertBoolIdentity test.property tail.property⟩
    else if let some test := listConstructionTest? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertListConstruction test.val :: tail.val, .assertListConstruction test.property tail.property⟩
    else if let some test := tupleChainTest? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertTupleChain test.val :: tail.val, .assertTupleChain test.property tail.property⟩
    else if let some guard := ListIdentity.check? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.listIdentityGuard guard.val :: tail.val, .listIdentityGuard guard.property tail.property⟩
    else if let some test := textSliceGuard? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.textSliceGuard test.val :: tail.val, .textSliceGuard test.property tail.property⟩
    else if let some checked := (CallAssertion.check tree.scope receivers statement).orElse
        (fun _ => CallAssertion.checkChained tree.scope statement) then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertCall checked.val :: tail.val, .assertCall checked.property tail.property⟩
    else if let some checked := StarredListAssertion.check tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertStarredListNone checked.val :: tail.val, .assertStarredListNone checked.property tail.property⟩
    else if let some checked := PositionalNoneAssertion.check tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertPositionalNone checked.val :: tail.val, .assertPositionalNone checked.property tail.property⟩
    else if let some checked := CallAssertion.checkChainedMessage tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.assertChainedMessage checked.val.1 checked.val.2 :: tail.val,
        .assertChainedMessage checked.property tail.property⟩
    else if let some checked := ComparisonConjunction.check tree.scope receivers statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨checked.val.map Action.conjunct ++ tail.val, .assertConjunction checked.property tail.property⟩
    else if let some checked := StarredResidual.check? tree.scope statement then
      let tail ← lowerPlan tree index rest (receivers.afterResidual checked.val.names)
      return ⟨.starredResidual checked.val :: tail.val, .starredResidual checked.property tail.property⟩
    else if let some checked := Unpack.check tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨checked.val.map .scalar ++ tail.val, .unpack checked.property tail.property⟩
    else if let some checked := lowerSequenceUnpack tree.scope receivers statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.sequenceUnpack checked.val :: tail.val, .sequenceUnpack checked.property tail.property⟩
    else if let some ⟨(name, .identityGenerator _ outer), binding⟩ := binding? statement then
      let some ⟨("range", [(.positional, .name stop)]), rangeCall⟩ := callExpression? outer |
        throw (.scalar .expressionProfile)
      let some destination := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      let some constructor := globalReference? tree.scope "range" | throw (.unresolvedGlobal "range")
      let some endpoint := globalReference? tree.scope stop | throw (.unresolvedGlobal stop)
      let tail ← lowerPlan tree index rest { receivers with
        instances := receivers.instances.filter (· != name)
        dictionaries := receivers.dictionaries.filter (· != name) }
      return ⟨.bindIdentityGenerator name stop :: tail.val,
        .bindIdentityGenerator binding rangeCall destination constructor endpoint tail.property⟩
    else if let some ⟨(name, .text points), binding⟩ := binding? statement then
      let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      match checked : Core.Text.ofPoints? points with
      | some value =>
        let tail ← lowerPlan tree index rest receivers
        return ⟨.bindText name reference value :: tail.val, .bindText binding checked tail.property⟩
      | none => throw (.scalar .expressionProfile)
    else if let some ⟨(name, .dictionary entries), binding⟩ := binding? statement then
      let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      let after := { receivers with
        instances := receivers.instances.filter (· != name)
        dictionaries := name :: receivers.dictionaries }
      match checked : entries.mapM Dictionary.entry? with
      | some display =>
        let tail ← lowerPlan tree index rest after
        return ⟨.bindDictionary name reference display :: tail.val, .bindDictionary binding checked tail.property⟩
      | none =>
        if bounded : entries.length ≤ computedDictionaryLimit then
          let items ← lowerDictionaryItems tree.scope receivers entries
          let tail ← lowerPlan tree index rest after
          return ⟨.bindComputedDictionary name reference items.val :: tail.val,
            .bindComputedDictionary binding bounded items.property tail.property⟩
        else throw (.scalar .expressionProfile)
    else if let some ⟨(name, .tuple elements), binding⟩ := binding? statement then
      let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      let items ← lowerFlatTupleItems tree.scope elements
      let tail ← lowerPlan tree index rest receivers
      return ⟨.bindTuple name reference items.val :: tail.val,
        .bindTuple binding items.property tail.property⟩
    else if let some ⟨(name, .lambda declaration body), binding⟩ := Compile.Closure.Body.assignment? statement then
      let fixed := declaration.all Compile.Closure.Body.fixed
      let path := tree.scope.context.path ++ [index]
      let mismatch := if fixed then Error.functionScope path else .functionBody .parameterProfile
      match located : tree.children[index]? with
      | none => throw mismatch
      | some child =>
        if scopeMatches : child.scope.context.path = path ∧ child.scope.context.kind = .function then
          match signature : savedLambdaDefaults? child.scope declaration body with
          | some ⟨parameters, saved⟩ =>
            let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
            let code ← (Compile.Closure.Body.lowerBodyWith child true 0 [.return_ (some body)]).mapError .functionBody
            let tail ← lowerPlan tree (index + 1) rest receivers
            return ⟨.define name reference child parameters (retainSavedLambdaResult code.val) none false (some saved) :: tail.val,
              .defineSavedLambda binding located scopeMatches.1 scopeMatches.2 signature code.property tail.property⟩
          | none =>
            match signature : savedLambdaCollector? child.scope declaration body with
            | some ⟨parameters, saved⟩ =>
              let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
              let code ← (Compile.Closure.Body.lowerBodyWith child true 0 [.return_ (some body)]).mapError .functionBody
              let tail ← lowerPlan tree (index + 1) rest receivers
              return ⟨.define name reference child parameters (retainSavedLambdaResult code) none true (some saved) :: tail.val,
                .defineSavedLambdaCollector binding located scopeMatches.1 scopeMatches.2 signature code.property tail.property⟩
            | none =>
              if sig : (Compile.Closure.Body.positionalCollector? child.scope declaration).isSome then
                let parameters := (Compile.Closure.Body.positionalCollector? child.scope declaration).get sig
                let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
                let code ← (Compile.Closure.Body.lowerBodyWith child true 0 [.return_ (some body)]).mapError .functionBody
                let tail ← lowerPlan tree (index + 1) rest receivers
                return ⟨.define name reference child parameters code.val none true :: tail.val,
                  .defineLambdaCollector binding located scopeMatches.1 scopeMatches.2
                    (Option.some_get sig).symm code.property tail.property⟩
              unless fixed do throw (.functionBody .parameterProfile)
              let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
              let parameters ← (Compile.Closure.Body.checkParameters child.scope declaration).mapError .functionBody
              let code ← (Compile.Closure.Body.lowerBodyWith child true 0 [.return_ (some body)]).mapError .functionBody
              let tail ← lowerPlan tree (index + 1) rest receivers
              let definition : DefinitionTranslation tree index declaration [.return_ (some body)] child
                  parameters.val code.val :=
                ⟨located, scopeMatches.1, scopeMatches.2, parameters.property.1, parameters.property.2, code.property⟩
              return ⟨.define name reference child parameters.val code.val :: tail.val,
                .defineLambda binding definition tail.property⟩
        else throw mismatch
    else if let some get := (dictionaryBinding? tree.scope statement).filter (fun binding =>
        !receivers.instances.contains binding.test.receiver) then
      let some reference := globalReference? tree.scope get.name | throw (.unresolvedGlobal get.name)
      let tail ← lowerPlan tree index rest receivers
      return ⟨.readDictionary get.name reference get.test :: tail.val,
        .readDictionary get.binding get.checked tail.property⟩
    else if let some ⟨(destination, call), site⟩ := (dictionaryClearSite? tree.scope statement).filter (fun checked =>
        !receivers.instances.contains checked.val.2.receiver) then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.clearDictionary destination call :: tail.val, .clearDictionary site tail.property⟩
    else if let some checked := flatListAction? tree.scope receivers.instances statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.flatList checked.val :: tail.val, .flatList checked.property tail.property⟩
    else if let some checked := closureBinding? tree.scope statement then
      let some reference := globalReference? tree.scope checked.name | throw (.unresolvedGlobal checked.name)
      let tail ← lowerPlan tree index rest receivers
      return ⟨.bindClosure checked.name reference checked.read :: tail.val,
        .bindClosure checked.binding tail.property⟩
    else if let some checked := sequenceReadStatement? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.sequenceRead checked.val.1 checked.val.2 :: tail.val, .sequenceRead checked.property tail.property⟩
    else if let some checked := LinkedDescriptor.checkStore tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.descriptorStore checked.val :: tail.val, .descriptorStore checked.property tail.property⟩
    else if let some checked := (LinkedDescriptor.checkClassFieldStore tree.scope statement).filter
        (fun plan => receivers.classes.contains plan.val.receiver) then
      let tail ← lowerPlan tree index rest { receivers with hasClassFieldStore := true }
      return ⟨.classFieldStore checked.val :: tail.val, .classFieldStore checked.property tail.property⟩
    else if let some checked := (LinkedDescriptor.checkSet tree.scope statement).filter
        (fun plan => receivers.hasLinkedSetter || receivers.classInstances.contains plan.val.receiver) then
      let allowPlain := receivers.classInstances.contains checked.val.receiver
      let tail ← lowerPlan tree index rest { receivers with
        setterReceivers := checked.val.receiver :: receivers.setterReceivers }
      return ⟨.descriptorSet checked.val allowPlain :: tail.val, .descriptorSet checked.property tail.property⟩
    else if let some checked := (LinkedDescriptor.checkFieldComparison tree.scope statement).filter
        (fun plan => receivers.setterReceivers.contains plan.val.receiver ||
          ((receivers.hasClassFieldStore || receivers.hasLinkedGetter) &&
            receivers.classInstances.contains plan.val.receiver &&
            match plan.val.use with | .assert_ => true | .discard => false)) then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.descriptorFieldComparison checked.val :: tail.val,
        .descriptorFieldComparison checked.property tail.property⟩
    else if let some checked := LinkedDescriptor.checkAssertRead tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.descriptorAssertRead checked.val :: tail.val,
        .descriptorAssertRead checked.property tail.property⟩
    else if let some checked := lowerReturnedAttributeStore tree.scope receivers statement then
      let operation ← checked
      -- Enable checked readback through the named actual. This is only a
      -- lowering hint; neither the store nor a read assumes it was returned.
      let after := match operation.val with
        | .storeAttribute _ (.call _ _ [.scalar (.read name _)]) _ =>
          { receivers with instances := name :: receivers.instances }
        | _ => receivers
      let tail ← lowerPlan tree index rest after
      return ⟨.itemMutation operation.val :: tail.val, .itemMutation operation.property tail.property⟩
    else if let some checked := lowerItemMutation tree.scope receivers statement then
      let operation ← checked
      let after := match operation.val with
        | .augmentListInt name .. => { receivers with indexedLists := name :: receivers.indexedLists }
        | _ => receivers
      let tail ← lowerPlan tree index rest after
      return ⟨.itemMutation operation.val :: tail.val, .itemMutation operation.property tail.property⟩
    else if let some checked := FunctionAttributeStore.check? tree.scope receivers.functionAttributes statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.functionAttributeStore checked.val :: tail.val, .functionAttributeStore checked.property tail.property⟩
    else if let some ⟨(target, name, arguments), site⟩ := callSite? statement then
      -- Checked class probes consume the prepared tuple leaves at the
      -- assertion site. The ordinary flat call cannot represent that tuple.
      if let some checked := TextAssertion.check tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
      let destination ← lowerDestination tree.scope target
      let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      if let some test := TupleIdentity.checkArgument tree.scope arguments then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.callTupleIdentity destination.val name reference test.val :: tail.val,
          .callTupleIdentity site destination.property test.property tail.property⟩
      if let some operands := tupleListDisplayArguments? tree.scope name arguments then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.callTupleFromListDisplay destination.val name reference operands.val.1 operands.val.2 :: tail.val,
          .callTupleFromListDisplay site destination.property operands.property tail.property⟩
      if let some display := ListDisplay.argument? tree.scope arguments then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.callListDisplay destination.val name reference display.val :: tail.val,
          .callListDisplay site destination.property display.property tail.property⟩
      if let some ⟨(left, right), exact⟩ := receivers.liveNamePair? arguments then
        let some lhs := globalReference? tree.scope left | throw (.unresolvedGlobal left)
        let some rhs := globalReference? tree.scope right | throw (.unresolvedGlobal right)
        let tail ← lowerPlan tree index rest receivers
        return ⟨.callLivePair destination.val name reference left right lhs rhs :: tail.val,
          .callLivePair (exact ▸ site) destination.property tail.property⟩
      match lowerArguments tree.scope arguments with
      | .ok operands =>
        let after := match target, arguments with
          | .store destination, [] => if receivers.classes.contains name then
              { receivers with classInstances := destination :: receivers.classInstances }
            else receivers
          | _, _ => receivers
        let tail ← lowerPlan tree index rest after
        -- Scalar floor division already parses here. Use the deferred call
        -- operand when the entire call can be checked by that path.
        if operands.val.any (fun | .binary .floorDiv .. => true | _ => false) then
          if let .ok deferred := lowerCallArguments tree.scope receivers arguments then
            return ⟨.nestedCall destination.val name reference deferred.val :: tail.val,
              .nestedCall site destination.property deferred.property tail.property⟩
        return ⟨.call destination.val name reference operands.val :: tail.val,
          .call site destination.property operands.property tail.property⟩
      | .error flatError =>
        if let .ok operands := lowerCallArguments tree.scope receivers arguments then
          let tail ← lowerPlan tree index rest receivers
          return ⟨.nestedCall destination.val name reference operands.val :: tail.val,
            .nestedCall site destination.property operands.property tail.property⟩
        -- The checked field profile extends admission without replacing an
        -- already admitted (possibly effectful) argument-selection route.
        if arguments.length ≤ 4 then
          if let .ok ⟨actuals, checked⟩ := lowerLiveActuals tree.scope receivers arguments then
            if actuals.any LinkedDescriptor.LiveActual.isField then
              let tail ← lowerPlan tree index rest receivers
              return ⟨.callLiveFields destination.val name reference actuals :: tail.val,
                .callLiveFields site destination.property checked tail.property⟩
        throw flatError
    else if let some ⟨(name, .attribute receiver field), binding⟩ := binding? statement then
      let some ⟨read, same⟩ := attributeRead? tree.scope (receivers.instances ++ receivers.localModules) (.attribute receiver field)
        | throw (.scalar .expressionProfile)
      let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
      let tail ← lowerPlan tree index rest receivers
      return ⟨.bindAttribute name reference read :: tail.val, .bindAttribute (same.symm ▸ binding) tail.property⟩
    else if let some checked := ClassCell.check? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.callClassCell checked.val :: tail.val, .callClassCell checked.property tail.property⟩
    else if let some ⟨(target, callee, arguments), site⟩ := callTargetSite? statement then
      if let some ⟨(factory, inputs), factoryCall⟩ := callExpression? callee then
        let destination ← lowerDestination tree.scope target
        let some reference := globalReference? tree.scope factory | throw (.unresolvedGlobal factory)
        let first ← lowerCallValues tree.scope inputs
        let operands ← lowerCallArguments tree.scope receivers arguments
        let reached := match target with
          | .store name => { receivers with instances := name :: receivers.instances }
          | _ => receivers
        let tail ← lowerPlan tree index rest reached
        return ⟨.chainedCall destination.val factory reference first.val operands.val :: tail.val,
          .chainedCall site destination.property factoryCall first.property operands.property tail.property⟩
      else if let some chain := classMethodChainSite? tree.scope site then
        let operands ← lowerCallArguments tree.scope receivers chain.val.2
        let tail ← lowerPlan tree index rest receivers
        let exact := chain.property.2.2
        return ⟨.classMethodChain chain.val.1 exact operands.val :: tail.val,
          .classMethodChain chain.property.1 chain.property.2.1 exact operands.property tail.property⟩
      else if let some ⟨read, same⟩ := (attributeReadIn? tree.scope receivers.instances true callee).filter
          (fun checked => match checked.val.receiver with
            | .global name _ => checked.val.field != Core.Module.Dictionary.clearAttribute ||
                receivers.instances.contains name
            | .display .. => true) then
        let destination ← lowerDestination tree.scope target
        let operands ← lowerCallArguments tree.scope receivers arguments
        let tail ← lowerPlan tree index rest receivers
        return ⟨.attributeCall destination.val read operands.val :: tail.val,
          .attributeCall (same.symm ▸ site) destination.property operands.property tail.property⟩
      else
        let first ← (lowerStatements tree.scope [statement]).mapError .scalar
        let tail ← lowerPlan tree index rest receivers
        return ⟨first.val.map .scalar ++ tail.val, .scalar first.property tail.property⟩
    else if let some ⟨(name, .binary op left right), binding⟩ := binding? statement then
      match lowerStatements tree.scope [statement] with
      | .ok first =>
        let tail ← lowerPlan tree index rest receivers
        return ⟨first.val.map .scalar ++ tail.val, .scalar first.property tail.property⟩
      | .error error =>
        if scalarNoneSubtraction op left right then throw (.scalar error)
        let some reference := globalReference? tree.scope name | throw (.unresolvedGlobal name)
        match checked : setOperator? op with
        | none => throw (.scalar error)
        | some operator =>
          let lhs ← lowerSetOperand tree.scope receivers.instances left
          let rhs ← lowerSetOperand tree.scope receivers.instances right
          let tail ← lowerPlan tree index rest receivers
          return ⟨.bindSetAlgebra name reference operator lhs.val rhs.val :: tail.val,
            .bindSetAlgebra binding checked lhs.property rhs.property tail.property⟩
    else if let some checked := TextAssertion.listTupleMessage? tree.scope statement then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
    else if let some checked := (TextAssertion.check tree.scope statement).filter
        (fun _ => !(lowerStatements tree.scope [statement]).isOk) then
      let tail ← lowerPlan tree index rest receivers
      return ⟨.textAssertion checked.val :: tail.val, .textAssertion checked.property tail.property⟩
    else match lowerStatements tree.scope [statement] with
    | .error error =>
      if let some checked := ProxyMembership.check? tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.proxyMembership checked.val :: tail.val, .proxyMembership checked.property tail.property⟩
      if let some checked := ProxyMembership.ownCheck? tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.ownMembership checked.val :: tail.val, .ownMembership checked.property tail.property⟩
      if let some checked := ProxyMembership.constructCheck? tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.constructMembership checked.val :: tail.val, .constructMembership checked.property tail.property⟩
      if let some checked := LinkedOrder.check? tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.linkedOrder checked.val :: tail.val, .linkedOrder checked.property tail.property⟩
      if let some checked := LinkedIndex.check? tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.linkedIndex checked.val :: tail.val, .linkedIndex checked.property tail.property⟩
      if let some checked := MethodFreevars.check? tree.scope statement then
        let tail ← lowerPlan tree index rest receivers
        return ⟨.methodFreevars checked.val :: tail.val, .methodFreevars checked.property tail.property⟩
      let some checked := TruthRaise.check? tree.scope statement | throw (.scalar error)
      let tail ← lowerPlan tree index rest receivers
      return ⟨.truthRaise checked.val :: tail.val, .truthRaise checked.property tail.property⟩
    | .ok first =>
      let reached := match (binding? statement).map Subtype.val with
        | some (name, .name original) =>
          { instances := if receivers.instances.contains original then name :: receivers.instances else receivers.instances
            dictionaries := if receivers.dictionaries.contains original then
              name :: receivers.dictionaries else receivers.dictionaries
            localModules := if receivers.localModules.contains original then name :: receivers.localModules
              else receivers.localModules.filter (· != name)
            -- A scalar alias cannot create a class witness. It can replace
            -- the destination, but does not invalidate unrelated candidates.
            classes := receivers.classes.filter (· != name)
            mappingCollectors := receivers.mappingCollectors
            mappingTuples := receivers.mappingTuples
            keywordOnlyCollectors := receivers.keywordOnlyCollectors
            assertionCollectors := receivers.assertionCollectors
            functionAttributes := receivers.functionAttributes
            hasLinkedSetter := receivers.hasLinkedSetter
            hasLinkedGetter := receivers.hasLinkedGetter
            setterReceivers := receivers.setterReceivers
            classInstances := receivers.classInstances
            hasClassFieldStore := receivers.hasClassFieldStore
            classSuiteConstructs := receivers.classSuiteConstructs.filter (fun (owner, _) => owner != name) }
        | _ => receivers
      let tail ← lowerPlan tree index rest reached
      return ⟨first.val.map .scalar ++ tail.val, .scalar first.property tail.property⟩

structure Checked (source : Source.Module) where
  tree : ScopeTree
  analyzed : Source.analyze source = .ok tree
  moduleScope : tree.scope.context.kind = .module_
  actions : List (Action tree.scope)
  lowered : Translation tree 0 source.body actions

def lowerModulePlan (tree : ScopeTree) (receivers : ModuleReceivers) : (body : List Source.Stmt) →
    Except Error {actions // Translation tree 0 body actions}
  | .expression (.text points) :: rest => do
    match literal : Core.Text.ofPoints? points with
    | none => lowerPlan tree 0 (.expression (.text points) :: rest) receivers
    | some value =>
      let tail ← lowerPlan tree 0 rest receivers
      return ⟨.moduleDoc value :: tail.val, .moduleDoc literal tail.property⟩
  | body => lowerPlan tree 0 body receivers

def check (source : Source.Module) : Except Error (Checked source) :=
  match analyzed : Source.analyze source with
  | .error diagnostic => .error (.scope diagnostic)
  | .ok tree =>
    if kind : tree.scope.context.kind = .module_ then
      (lowerModulePlan tree { functionAttributes := FunctionAttributeStore.candidates source.body } source.body).map fun lower =>
        ⟨tree, analyzed, kind, lower.val, lower.property⟩
    else .error .moduleScope

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions

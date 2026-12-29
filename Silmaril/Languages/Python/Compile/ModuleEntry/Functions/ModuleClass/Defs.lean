module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedOrder.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedIndex.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Method-free module classes

Base parts are reached global names or small exact scalars, with `*`
consuming an exact tuple or a private tuple display of those operands.
The builder settles the bases, implicit module name and body reads before publication.
The separate stock `type` call has no body. An assertion reads the reached
class, never a compiler-time value. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass

open Source (Scope ScopeTree Expr Stmt)
open Core.Closure
open Core.Closure.Executor (Body NameRead StockTypeCall)

abbrev layout : Layout := ⟨1, 0, 0⟩
abbrev Code := Body layout

private def done : Code := .ret (.literal .none)

private def assignment? (scope : Scope) (target : String) (source : Expr) :
    Option (String × Class.Read layout) := do
  if Class.reserved target || scope.access target != some .className then none else
    let value ← match source with
      | .name name =>
        if !Class.reserved name && scope.access name == some .className then some (.namespaceName name) else none
      | _ => (Dictionary.atom? source).map .literal
    return (target, value)

/-- A private, closed tuple display needs no materialized tuple or dynamic
reads. Validate the entire display and all class-local targets before
emitting the ordinary namespace stores, in source order. -/
private def literalUnpack? (scope : Scope) (targets : List Source.Target) (values : List Expr) :
    Option (Class.Assignments layout) := do
  if targets.length != values.length || targets.length > 8 then none else
    let names ← targets.mapM fun
      | .name name => if !Class.reserved name && scope.access name == some .className then some name else none
      | _ => none
    let items ← values.mapM Dictionary.atom?
    return names.zip (items.map Class.Read.literal)

private def assignments? (scope : Scope) : List Stmt → Option (Class.Assignments layout)
  | [] => some []
  | .pass :: rest => assignments? scope rest
  | .assign target source :: rest | .assignTargets [.name target] source :: rest => do
    return (← assignment? scope target source) :: (← assignments? scope rest)
  | .assignTargets [.tuple targets] (.tuple values) :: rest => do
    return (← literalUnpack? scope targets values) ++ (← assignments? scope rest)
  | _ => none

private abbrev BaseOperand := Core.Closure.Executor.Operand layout

private def base? (scope : Scope) : Expr → Option BaseOperand
  | .name name => (globalReference? scope name).map fun _ => .readGlobal name
  | .integer value => some (.literal (.int value))
  | .boolean value => some (.literal (.bool value))
  | .none_ => some (.literal .none)
  | _ => none

private def basePart? (scope : Scope) : Expr → Option (Class.BasePart BaseOperand)
  | .starred (.tuple items) =>
    if items.length ≤ 3 then (items.mapM (base? scope)).map .tupleDisplay else none
  | .starred value => (base? scope value).map .starred
  | value => (base? scope value).map .single

def define? (scope child : Scope) (name : String) (bases : List Expr) (body : List Stmt)
    (keywords : List (Option String × Expr) := []) : Option Code := do
  if Class.reserved name || child.context.kind != .class_ || body.length > 32 || bases.length > 3 then none else
    let _ ← globalReference? scope name
    let (ordered, metaclass) ← match keywords with
      | [] => (bases.mapM (basePart? scope)).map fun ordered => (ordered, none)
      | [(some "metaclass", .name requested)] =>
        if bases.length > 1 then none else do
          let _ ← globalReference? scope requested
          let ordered ← bases.mapM (base? scope)
          pure (ordered.map Class.BasePart.single, some (Executor.Operand.readGlobal requested))
      | _ => none
    let fields : Class.Assignments layout ← match body with
      | .expression (.text points) :: rest => do
        guard (bases.isEmpty && keywords.isEmpty)
        let doc ← Core.Text.ofPoints? points
        pure (("__doc__", .literal (.text doc)) :: (← assignments? child rest))
      | _ => assignments? child body
    let plan : Class.Plan layout BaseOperand :=
      ⟨name, ordered, fields, none, metaclass, none, []⟩
    return .defineClass (.local 0) plan (.storeGlobal name (.read (.local 0)) done)

/-- Retain a literal Boolean in the ordering slot without broadening
ordinary function returns. Receiver stores use the existing checked lowering. -/
private def orderingBody? (scope : Scope) (receiver : String) :
    List Stmt → Option (Compile.Closure.Body.Code (Compile.Closure.frameLayout scope))
  | [.return_ (some (.boolean value))] => some (.ret (.boolean value))
  | (statement@(.assignTargets [.attribute (.name name) _] (.integer _))) :: rest =>
    if name == receiver then do
      let store ← Compile.Closure.Body.mutation? scope true statement
      return .mutate store (← orderingBody? scope receiver rest)
    else none
  | _ => none

/-- Retain the returned value without validating it until after invocation.
This does not broaden the ordinary function-body profile. -/
private def indexBody? (scope : Scope) (receiver : String) :
    List Stmt → Option (Compile.Closure.Body.Code (Compile.Closure.frameLayout scope))
  | [.return_ (some (.boolean value))] => some (.ret (.boolean value))
  | [.return_ (some .none_)] | [.return_ none] => some (.ret .none)
  | [.return_ (some source)] => do
    if let some number := integerLiteral? source then return .ret (.integer number)
    let .name _ := source | none
    let operand ← (Compile.Closure.Body.lowerExprWith scope true source).toOption
    return .ret operand.val
  | (statement@(.assignTargets [.attribute (.name name) _] (.integer _))) :: rest =>
    if name == receiver then do
      let store ← Compile.Closure.Body.mutation? scope true statement
      return .mutate store (← indexBody? scope receiver rest)
    else none
  | _ => none

/-- The single method is linked as ordinary function code. The class frame
only supplies the temporary destination: there are no class-cell captures.
Defaults would need class-namespace evaluation before function construction;
the ordinary fixed-parameter check deliberately excludes them here. -/
def defineMethod? (scope : Scope) (child : ScopeTree) (name : String)
    (bases : List Expr) (body : List Stmt) : Option (Compile.Closure.Body.Code layout) := do
  let _ ← globalReference? scope name
  if Class.reserved name || child.scope.context.kind != .class_ || body.length > 32 then none else
    let [method] := child.children | none
    if method.scope.context.path != child.scope.context.path ++ [0] ||
        method.scope.context.kind != .function || !method.children.isEmpty ||
        (["__class__", "__classcell__", "__classdict__", "super"].any fun key => (method.scope.access key).isSome)
        then none else
      let methodLayout := Compile.Closure.frameLayout method.scope
      if empty : methodLayout.captures = 0 then
        let source ← Compile.Closure.Body.classMethod? body
        if child.scope.access source.name != some .className then none else
          let isPrepare := source.name == "__prepare__"
          -- Retain a checked own descriptor method in the stock class. This
          -- publishes the actual function, without selecting or invoking a slot.
          let ownDescriptor := (source.name == "__get__" || source.name == "__set__") &&
            bases.isEmpty && source.parameters.length == 3
          let base : Option (Option (Compile.Closure.Body.Expr layout)) := match bases with
            | [] => if isPrepare then none else some none
            | [.name key] => if isPrepare || key == "object" then
                (globalReference? scope key).map fun _ => some (.globalName key) else none
            | _ => none
          let base ← base
          let (formals, keywords) ← if isPrepare then
              Compile.Closure.Body.hookFormals? 2 method.scope source.parameters
            else if (Class.reserved source.name && source.name != "__init__" &&
                !LinkedOrder.orderingName source.name && !LinkedIndex.slot source.name && !ownDescriptor) ||
                source.parameters.isEmpty then
              none
            else
              ((Compile.Closure.Body.checkParameters method.scope source.parameters).toOption).map
                fun checked => (checked.val, none)
          let before ← assignments? child.scope source.before
          let after ← assignments? child.scope source.after
          let lowered ← if LinkedOrder.orderingName source.name then do
              let [receiver, _] := source.parameters | none
              orderingBody? method.scope receiver.name source.body
            else if LinkedIndex.slot source.name then do
              let receiver :: _ := source.parameters | none
              indexBody? method.scope receiver.name source.body
            else
              ((Compile.Closure.Body.lowerBodyWith method true 0 source.body).toOption).map Subtype.val
          let plan : Class.Plan layout (Compile.Closure.Body.Expr layout) :=
            ⟨name, base.toList.map .single, before, none, none, keywords, []⟩
          return .defineClassMethod (.local 0) plan after source.name method.scope.context.path methodLayout
            formals (fun position => Fin.elim0 (empty ▸ position)) lowered
            (.assignGlobal name (.read (.local 0)) (.ret .none))
      else none

private def cellFields? (scope : Scope) : List Stmt → Option (Class.Assignments ClassCell.layout)
  | [] => some []
  | .pass :: rest => cellFields? scope rest
  | .assignTargets [.name name] value :: rest | .assign name value :: rest => do
    guard (scope.access name == some .className && (!Class.reserved name || name == "__class__"))
    return (name, .literal (← Dictionary.atom? value)) :: (← cellFields? scope rest)
  | _ => none

/-- An explicit class-cell read is distinct from a class namespace binding
of the same name. Admit only the direct class as lexical capture origin;
no implicit `super`, capture writes, nested closures, or decorated methods. -/
def defineClassCell? (scope : Scope) (child : ScopeTree) (name : String) (bases : List Expr)
    (body : List Stmt) : Option ClassCell.SourcePlan := do
  let _ ← globalReference? scope name
  guard (!Class.reserved name && child.scope.context.kind == .class_ && bases.isEmpty && body.length ≤ 32)
  let [method] := child.children | none
  let source ← Compile.Closure.Body.classMethod? body
  let context := method.scope.context
  guard (context.kind == .function && context.path == child.scope.context.path ++ [0] &&
    method.children.isEmpty && method.scope.captures == [⟨"__class__", child.scope.context.path⟩] &&
    method.scope.access "__class__" == some (.free child.scope.context.path) &&
    !(context.assigned.contains "__class__") && context.nonlocals.isEmpty &&
    !(["__classcell__", "__classdict__", "super"].any fun key => (method.scope.access key).isSome) &&
    !Class.reserved source.name && child.scope.access source.name == some .className && source.after.isEmpty)
  let [_] := source.parameters | none
  let fields ← cellFields? child.scope source.before
  let formals ← (Compile.Closure.Body.checkParameters method.scope source.parameters).toOption
  let code ← (Compile.Closure.Body.lowerBodyWith method true 0 source.body).toOption
  let methodLayout := Compile.Closure.frameLayout method.scope
  if one : methodLayout.captures = 1 then
    return ⟨name, fields, source.name, context.path, methodLayout, one, formals.val, code.val⟩
  else none

structure HookBody where
  kind : HookKind
  path : Source.BlockPath
  frameLayout : Layout
  formals : Parameters frameLayout
  keywordCollector : Option String
  body : Compile.Closure.Body.Code frameLayout
  after : Class.Assignments layout
  keywordFormals : List String
  intSubclass : Bool
  metaclass : Bool

structure HookClass where
  name : String
  base : Executor.Operand layout
  before : Class.Assignments layout
  hooks : List HookBody

inductive MethodCode where
  | ordinary (code : Compile.Closure.Body.Code layout)
  | hooks (code : HookClass)
  | lexicalCell (plan : ClassCell.SourcePlan)

private def hookShape? : String → Option (HookKind × Nat)
  | "__prepare__" => some (.prepare, 2)
  | "__new__" => some (.allocate, 4)
  | "__init__" => some (.initialize, 4)
  | _ => none

private def hookBodies? (child : ScopeTree) (fuel index : Nat) (stmts : List Stmt) :
    Option (Class.Assignments layout × List HookBody) := do
  if index == child.children.length then
    return (← assignments? child.scope stmts, [])
  else
    let fuel + 1 := fuel | none
    let source ← Compile.Closure.Body.classMethod? stmts
    let method ← child.children[index]?
    let (kind, metaclassArity) ← hookShape? source.name
    let arity := match source.parameters.getLast?.map (·.kind) with
      | some .varKeyword => source.parameters.length - 1
      | _ => source.parameters.length
    let metaclass := arity == metaclassArity
    let intSubclass := kind != .prepare && arity > 0 && arity ≤ 5 && arity == source.parameters.length
    if !metaclass && !intSubclass then none else
    let frameLayout := Compile.Closure.frameLayout method.scope
    if method.scope.context.path != child.scope.context.path ++ [index] ||
        method.scope.context.kind != .function || !method.children.isEmpty || frameLayout.captures != 0 ||
        child.scope.access source.name != some .className ||
        (["__class__", "__classcell__", "__classdict__", "super"].any fun key => (method.scope.access key).isSome)
      then none
      else
        let before ← assignments? child.scope source.before
        let (formals, keywords) ← Compile.Closure.Body.hookFormals? arity method.scope source.parameters
        let body ← (Compile.Closure.Body.lowerBodyWith method true 0 source.body).toOption
        let (after, rest) ← hookBodies? child fuel (index + 1) source.after
        let keywordFormals := (source.parameters.take arity).filterMap fun param =>
          match param.kind with
          | .positionalOrKeyword => some param.name
          | _ => none
        return (before, ⟨kind, method.scope.context.path, frameLayout, formals, keywords, body.val, after,
          keywordFormals, intSubclass, metaclass⟩ :: rest)

private def defineHooks? (scope : Scope) (child : ScopeTree) (name : String) (bases : List Expr)
    (body : List Stmt) : Option HookClass := do
  let [.name base] := bases | none
  let _ ← globalReference? scope name
  let _ ← globalReference? scope base
  if Class.reserved name || child.scope.context.kind != .class_ || body.length > 32 then none else
    let (before, hooks) ← hookBodies? child 3 0 body
    let kinds := hooks.map HookBody.kind
    if hooks.isEmpty || !(decide kinds.Nodup) ||
        !(hooks.all (·.metaclass) || (kinds.length == 2 && hooks.all (·.intSubclass))) then none else
      return ⟨name, .readGlobal base, before, hooks⟩

def defineMethods? (scope : Scope) (child : ScopeTree) (name : String) (bases : List Expr)
    (body : List Stmt) : Option MethodCode :=
  ((defineMethod? scope child name bases body).map .ordinary).orElse fun _ =>
    ((defineHooks? scope child name bases body).map .hooks).orElse fun _ =>
      (defineClassCell? scope child name bases body).map .lexicalCell

structure Use where
  code : Code
  aliasName : Option String := none

private def observableField (field : String) : Bool :=
  (!Class.reserved field && field != "mro") || ["__doc__", "__module__", "__name__"].contains field

private def alias? (scope : Scope) (classes : List String) (target receiver : String) : Option Use := do
  if !classes.contains receiver then none else
    let _ ← globalReference? scope receiver
    let _ ← globalReference? scope target
    return ⟨.storeGlobal target (.readGlobal receiver) done, some target⟩

private def check (observation : Class.Observation) : Use :=
  ⟨.assert (.classObservation observation) done, none⟩

private def typeRead? (scope : Scope) (name : String) : Option (NameRead layout) :=
  (globalReference? scope name).map fun _ => .global name

private def typeItem? (scope : Scope) : Expr → Option (TupleItem layout)
  | .name name => (globalReference? scope name).map fun _ => .global name
  | value => (Dictionary.atom? value).map .literal

private def typeInputs? (scope : Scope) (callee : String)
    (assertion : Option (NameRead layout × NameRead layout)) : List Expr → Option (StockTypeCall layout)
  | [name, bases, space] => do
    let saved ← typeRead? scope callee
    let name ← typeItem? scope name
    let bases ← match bases with
      | .tuple items => if items.length ≤ 3 then (items.mapM (typeItem? scope)).map Sum.inl else none
      | other => (typeItem? scope other).map Sum.inr
    let namespaceArg ← match space with
      | .dictionary entries =>
        if entries.length ≤ 1 then (entries.mapM Dictionary.entry?).map Sum.inl else none
      | other => (typeItem? scope other).map Sum.inr
    return ⟨saved, assertion, name, bases, namespaceArg⟩
  | _ => none

private def stockTypeCall? (scope : Scope) : Expr → Option (StockTypeCall layout)
  | .call (.name "type") args => typeInputs? scope "type" none args
  | .callWith (.name "type") [(.positional, a), (.positional, b), (.positional, c)] =>
    typeInputs? scope "type" none [a, b, c]
  | _ => none

private def stockTypeCheck? (scope : Scope) (expected : String) (args : List Expr) : Option Use := do
  let expected ← typeRead? scope expected
  let target ← typeRead? scope "type"
  let call ← typeInputs? scope "___assertRaises" (some (expected, target)) args
  return ⟨.store (.local 0) (.stockTypeCall call) done, none⟩

private def bindType? (scope : Scope) (target : String) (value : Expr) : Option Use := do
  let _ ← globalReference? scope target
  let call ← stockTypeCall? scope value
  return ⟨.storeGlobal target (.stockTypeCall call) done, some target⟩

/-- Use the class frame's private result slot, never a source binding. The
ordinary call must return before reading the field of that actual object;
reading the class namespace directly would skip construction and faults. -/
private def constructedFieldCheck? (scope : Scope) (classes : List String) (receiver field : String)
    (expected : Expr) : Option Use := do
  if !classes.contains receiver || Class.reserved field || field == "mro" then none else
    let _ ← globalReference? scope receiver
    let value ← Dictionary.atom? expected
    let fieldRead : BaseOperand := .readAttribute (.slot (.local 0)) field
    return ⟨.call (.local 0) (.readGlobal receiver) []
      (.assert (.stockEquality false fieldRead (.literal (Value.ofTupleElement value))) done), none⟩

/-- The syntactic candidate list is for admission only. Every observation
checks the live receiver and resolves right-hand names in order. -/
def use? (scope : Scope) (classes : List String) : Stmt → Option Use
  | .assign target (.name receiver) | .assignTargets [.name target] (.name receiver) =>
    alias? scope classes target receiver
  | .assign target value | .assignTargets [.name target] value => bindType? scope target value
  | .expression (.call (.name "___assertRaises") (.name expected :: .name "type" :: args)) =>
    stockTypeCheck? scope expected args
  | .expression (.callWith (.name "___assertRaises")
      [(.positional, .name expected), (.positional, .name "type"), (.positional, a), (.positional, b), (.positional, c)]) =>
    stockTypeCheck? scope expected [a, b, c]
  | .expression value => (stockTypeCall? scope value).map fun call =>
    ⟨.store (.local 0) (.stockTypeCall call) done, none⟩
  | .assert_ (.unary .not_ (.unary .not_ (.name receiver))) none => do
    if !classes.contains receiver then none else
      let _ ← globalReference? scope receiver
      return check (.truth receiver)
  | .assert_ (.comparison (.name lhs) [(.is_, .name rhs)]) none => do
    if !classes.contains lhs || !classes.contains rhs then none else
      let _ ← globalReference? scope lhs
      let _ ← globalReference? scope rhs
      return check (.same lhs rhs)
  | .assert_ (.comparison (.attribute (.name receiver) field) [(.is_, .name expected)]) none => do
    if !classes.contains receiver || !(field == "__class__" || field == "__base__") then none else
      let _ ← globalReference? scope receiver
      let _ ← globalReference? scope expected
      return check (.classIdentity receiver expected (field == "__class__"))
  | .assert_ (.comparison (.attribute (.name receiver) field) [(.is_, .none_)]) none => do
    if !classes.contains receiver || !observableField field then none else
      let _ ← globalReference? scope receiver
      return check (.noneField receiver field)
  | .assert_ (.comparison (.call (.name "type") [.name actual]) [(.ne, .name expected)]) none
  | .assert_ (.comparison (.callWith (.name "type") [(.positional, .name actual)]) [(.ne, .name expected)]) none => do
    let callee ← typeRead? scope "type"
    let actual ← typeRead? scope actual
    let expected ← typeRead? scope expected
    return ⟨.assert (.stockTypeNe callee actual expected) done, none⟩
  | .assert_ (.comparison (.attribute (.call (.name receiver) []) field) [(.eq, expected)]) none
  | .assert_ (.comparison (.attribute (.callWith (.name receiver) []) field) [(.eq, expected)]) none =>
    constructedFieldCheck? scope classes receiver field expected
  | .assert_ (.comparison (.attribute (.name receiver) field) [(.eq, expected)]) none => do
    if !classes.contains receiver then none else
      let _ ← globalReference? scope receiver
      if field == "__bases__" || field == "__mro__" then
        let .tuple items := expected | none
        if items.length > 32 then none else
          let names ← items.mapM fun
            | .name name => (globalReference? scope name).map fun _ => name
            | _ => none
          return check (.lineage receiver (field == "__mro__") names)
      else if observableField field then
        return check (.equalField receiver field (← Dictionary.atom? expected))
      else none
  | _ => none

/-- An ordinary named call other than stock `type` is not a module-class use.
This equation lets checked clients reject that alternative without importing
private stock-type recognition implementations. -/
public theorem use_assignTargets_callWith (scope : Scope) (classes : List String)
    (target callee : String) (arguments : List (Source.ArgumentKind × Expr)) (ordinary : callee ≠ "type") :
    use? scope classes (.assignTargets [.name target] (.callWith (.name callee) arguments)) = none := by
  cases found : globalReference? scope target <;>
    simp [use?, bindType?, stockTypeCall?, ordinary, found]

/-- A method-bearing class cannot take the method-free definition alternative.
This rejection equation exposes no private recognizer implementation. -/
public theorem define_functionDef (scope child : Scope) (name method : String)
    (bases : List Expr) (parameters : List Source.Parameter) (body rest : List Stmt)
    (decorators : List Expr) (returns : Option Expr)
    (keywords : List (Option String × Expr)) :
    define? scope child name bases
      (.functionDef method parameters body decorators returns :: rest) keywords = none := by
  simp only [define?, assignments?]
  split
  · rfl
  · simp [Option.bind_eq_none_iff]
    intro reference found
    split <;> rfl

theorem use_if (scope : Scope) (classes : List String) (test : Expr) (yes no : List Stmt) :
    use? scope classes (.if_ test yes no) = none := by
  simp [use?]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ModuleClass

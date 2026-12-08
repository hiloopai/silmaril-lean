module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition.Defs

/-! # Ordered instance-valued stores in a stock class suite

The temporary namespace is private to the suite: an initializer runs with
module globals, not in the class namespace. Publication uses the reached
heap and occurs only after every checked store has settled. -/

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassSuiteInstance

open Core.Closure
open Core.Module.Functions (Session)
open Source (Expr Scope ScopeTree Stmt)
open DecoratedDefinition (Reached Runner Stop)

inductive Operand where
  | scalar (value : Core.Module.TupleDispatch.Element)
  | name (key : String)
  | construct (callee : String)

structure Plan where
  name : String
  stores : List (String × Operand)

abbrev Fields := List (String × SuiteField)

private def readable (scope : Scope) (name : String) : Bool :=
  !Class.reserved name && (scope.access name == some .className || scope.access name == some .implicitGlobal)

private def operand? (scope : Scope) : Expr → Option Operand
  | .name name => if readable scope name then some (.name name) else none
  | .callWith (.name name) [] | .call (.name name) [] =>
    if readable scope name then some (.construct name) else none
  | source => (Dictionary.atom? source).map .scalar

private def stores? (scope : Scope) : List Stmt → Option (List (String × Operand))
  | [] => some []
  | .pass :: rest => stores? scope rest
  | .assignTargets [.name name] source :: rest | .assign name source :: rest => do
    guard (!Class.reserved name && name != "mro" && scope.access name == some .className)
    return (name, ← operand? scope source) :: (← stores? scope rest)
  | _ => none

def check? (scope : Scope) (child : ScopeTree) (name : String) (bases : List Expr)
    (body : List Stmt) : Option Plan := do
  let _ ← globalReference? scope name
  guard (!Class.reserved name && child.scope.context.kind == .class_ && child.children.isEmpty &&
    bases.isEmpty && body.length ≤ 12)
  let stores ← stores? child.scope body
  guard (stores.any fun | (_, .construct _) => true | _ => false)
  return ⟨name, stores⟩

/-- Replace the original key in place, or append the new key. This is a
namespace store, not attribute assignment on a class or instance. -/
@[expose] def bind (fields : Fields) (key : String) (value : SuiteField) : Fields :=
  if (fields.lookup key).isSome then
    fields.map fun entry => if entry.1 == key then (key, value) else entry
  else fields ++ [(key, value)]

@[expose] def project (heap : Heap) : SuiteField → Except Failure Value
  | .scalar value | .replacedInstance _ value | .ownScalarWrite value => .ok (Value.ofTupleElement value)
  | .instanceRef instanceValue => .ok (.linkedInstance instanceValue)
  | .classRef identity => do
    let some (some (.linkedClass cls)) := heap.lookup identity | throw .unsupportedClass
    unless cls.identity == identity do throw .unsupportedClass
    return .linkedClass cls

/-- Only absence in the temporary namespace allows global lookup. An
unprojectable local binding does not fall through. -/
@[expose] def read (global : Heap → String → Except Failure Value) (heap : Heap)
    (fields : Fields) (key : String) : Except Failure Value :=
  match fields.lookup key with
  | some value => project heap value
  | none => global heap key

def fieldOf (heap : Heap) (value : Value) : Except Failure SuiteField := do
  match value with
  | .linkedClass cls =>
    unless (heap.liveClassDefinition cls).isSome && cls.metaclass.isNone && cls.hooks.isEmpty do
      throw .unsupportedClass
    return .classRef cls.identity
  | .linkedInstance instanceValue =>
    let (owner, _, _) ← Class.instanceParts heap instanceValue
    -- No user __set_name__ slot is installed on this exact owner. Other
    -- classes are not silently copied with an unmodeled type-new callback.
    unless owner.base.isNone && owner.metaclass.isNone && owner.hierarchy.isNone &&
        owner.hooks.isEmpty && !owner.method.any (fun method => method.1 == "__set_name__") do
      throw .unsupportedClass
    return .instanceRef instanceValue
  | value => (value.tupleElement?.map .scalar).elim (.error .unsupportedClass) .ok

private def requestedClass (heap : Heap) (value : Value) : Except Failure LinkedClass := do
  match value with
  | .linkedClass cls =>
    let some live := heap.liveClassDefinition cls | throw .unsupportedClass
    unless live.base.isNone && live.metaclass.isNone && live.hierarchy.isNone &&
        live.hooks.isEmpty && live.prepareKeywords.isNone && live.copiedNamespace.isNone do
      throw .unsupportedClass
    return live
  | .int _ | .bool _ | .none | .text _ => throw (.defined .notCallable)
  | _ => throw .unsupportedPreparedCall

private def checked {α : Type} (result : Heap → Except Failure α) : EStateM Stop Reached α := fun reached =>
  match result reached.heap with
  | .ok value => .ok value reached
  | .error failure => .error (.preparation failure) reached

private def eval (runner : Runner) (session : Session) (fuel : Nat)
    (global : Heap → String → Except Failure Value) (fields : Fields) : Operand → EStateM Stop Reached SuiteField
  | .scalar value => pure (.scalar value)
  | .name key => checked fun heap => read global heap fields key >>= fieldOf heap
  | .construct name => do
    let cls ← checked fun heap => read global heap fields name >>= requestedClass heap
    let instanceValue ← DecoratedDefinition.invokeLinked runner session fuel name (.linkedClass cls) []
    checked fun heap => match instanceValue with
      | .linkedInstance handle =>
        if handle.classId == cls.identity then fieldOf heap instanceValue else .error .unsupportedClass
      | _ => .error .unsupportedClass

private def execute (runner : Runner) (session : Session) (fuel : Nat)
    (global : Heap → String → Except Failure Value) (plan : Plan) : EStateM Stop Reached Value := do
  let moduleName ← checked fun heap => do
    match session.classBuilder with
    | .missing => throw (.defined .missingBuildClass)
    | .nonCallable => throw (.defined .notCallable)
    | .unsupported => throw .unsupportedClass
    | .stock =>
      let .text name ← global heap "__name__" | throw .unsupportedClass
      return name
  let fields ← plan.stores.foldlM (fun fields (key, source) => do
    let value ← eval runner session fuel global fields source
    return bind fields key value) []
  fun reached =>
    let definition : LinkedClass := {
      identity := ⟨reached.heap.next⟩, name := plan.name, moduleName, base := none
      attributes := fields.filterMap fun | (key, .scalar value) => some (key, value) | _ => none
      suiteNamespace := some fields }
    let value := Value.linkedClass definition
    let (_, heap) := reached.heap.allocate value
    .ok value { reached with heap }

def run (runner : Runner) (session : Session) (fuel : Nat)
    (global : Heap → String → Except Failure Value) (plan : Plan) : EStateM.Result Stop Reached Value :=
  if fuel == 0 then .error .fuel { heap := session.heap }
  else execute runner session fuel global plan { heap := session.heap }

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassSuiteInstance

module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs

/-! Checked instance reads of own non-data slots in a stock class suite.
This path neither implements class access nor overrides ordinary attribute dispatch. -/

public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor

open Source (Scope Stmt Expr)
open Core.Closure
open Core.Closure.Executor (Preparation applyHeapUpdateWith)
open Core.Module.Functions (Session)
open DecoratedDefinition (Reached Stop Runner invoke invokeLinked)

structure Access where
  receiver : String
  member : String
  field : String

structure Store where
  target : Access
  rhs : String

/-- Parse only two ordinary fields rooted at a module name. -/
def access? (scope : Scope) : Expr → Option Access
  | .attribute (.attribute (.name receiver) member) field => do
    let _ ← globalReference? scope receiver
    guard (!Class.reserved member && !Class.reserved field)
    return ⟨receiver, member, field⟩
  | _ => none

@[expose] def store? (scope : Scope) : Stmt → Option Store
  | .assignTargets [.attribute target field] (.call (.name rhs) [])
  | .assignTargets [.attribute target field] (.callWith (.name rhs) []) => do
    let access ← access? scope (.attribute target field)
    let _ ← globalReference? scope rhs
    return ⟨access, rhs⟩
  | _ => none

@[expose] def checkStore (scope : Scope) (stmt : Stmt) : Option {plan // store? scope stmt = some plan} :=
  match store? scope stmt with
  | none => none
  | some plan => some ⟨plan, rfl⟩

theorem checkStore_if (scope : Scope) (guard : Expr) (yes no : List Stmt) :
    checkStore scope (.if_ guard yes no) = none := rfl

inductive Selection where
  | value (object : Value)
  | call (getter : Function) (descriptor receiver : LinkedInstance) (owner : LinkedClass)

/-- Identify an exact non-data slot before considering the instance dictionary.
A class-ref member and arbitrary special slots are not classified here. -/
def classify (heap : Heap) (receiver : LinkedInstance) (owner : LinkedClass) :
    Core.Closure.SuiteField → Except Failure Selection
  | .scalar atom | .replacedInstance _ atom => .ok (.value (Value.ofTupleElement atom))
  | .classRef _ => .error .unsupportedClass
  | .instanceRef descriptor => do
    let (definition, _, _) ← Class.instanceParts heap descriptor
    unless Class.flatStock definition && definition.suiteNamespace.isNone &&
        definition.attributes.all (fun (name, _) => !Class.reserved name) do
      throw .unsupportedClass
    match definition.method with
    | none => return .value (.linkedInstance descriptor)
    | some ("__get__", getter) => return .call getter descriptor receiver owner
    | some (name, _) =>
      if !Class.reserved name || name == "__init__" || name == "__call__" then
        return .value (.linkedInstance descriptor)
      else throw .unsupportedClass

@[expose] def preferOwn (own : Option Core.Module.TupleDispatch.Element) (selected : Selection) : Selection :=
  own.elim selected (fun entry => .value (Value.ofTupleElement entry))

/-- Select from the receiver's actual current class, never the module binding
of its class name. Known non-data entries defer to the live own field. -/
def select (heap : Heap) (receiver : Value) (member : String) : Except Failure Selection := do
  let .linkedInstance instanceValue := receiver | throw .unsupportedClass
  let (owner, _, entries) ← Class.instanceParts heap instanceValue
  unless Class.flatStock owner && owner.method.isNone do throw .unsupportedClass
  let some fields := owner.suiteNamespace | throw .unsupportedClass
  let some field := fields.lookup member | throw .unsupportedClass
  let selected ← classify heap instanceValue owner field
  return preferOwn (Core.Module.Dictionary.lookup entries (Class.attributeKey member)) selected

private def reachedResult {α : Type} (f : Heap → Except Failure α) : EStateM Stop Reached α := fun state =>
  match f state.heap with
  | .ok answer => .ok answer state
  | .error failure => .error (.preparation failure) state

private def live (session : Session) (name : String) : EStateM Stop Reached Value :=
  reachedResult fun heap => ({ session with heap }).readLiveName name

def resolve (runner : Runner) (session : Session) (fuel : Nat) (site : Access) : EStateM Stop Reached Value := do
  let receiver ← live session site.receiver
  match ← reachedResult (fun heap => select heap receiver site.member) with
  | .value result => pure result
  | .call getter descriptor actual owner =>
    invokeLinked runner session fuel "__get__" (.function getter)
      [.linkedInstance descriptor, .linkedInstance actual, .linkedClass owner]

private def checkedStore (receiver : Value) (field : String) (saved : Value) : EStateM Stop Reached Unit :=
  fun state =>
    let update : Except Failure Class.HeapUpdate := do
      match receiver with
      | .linkedInstance handle =>
        let (owner, _, _) ← Class.instanceParts state.heap handle
        unless Class.flatStock owner && owner.attributes.all (fun (name, _) => !Class.reserved name) &&
            owner.method.all (fun (name, _) => !Class.reserved name ||
              name == "__init__" || name == "__get__" || name == "__call__") do
          throw .unsupportedClass
        Class.storeAttribute state.heap receiver field saved
      | .int _ | .bool _ =>
        -- Stock integer attributes are not modeled as writable fields.
        -- Only a missing name gets the no-instance-dictionary diagnostic.
        if Class.reserved field || ["as_integer_ratio", "bit_count", "bit_length", "conjugate",
            "denominator", "from_bytes", "imag", "is_integer", "numerator", "real", "to_bytes"].contains field then
          throw .unsupportedClass
        let some name := Class.valueTypeName state.heap receiver | throw .unsupportedClass
        throw (.defined (.raisedInstance (.message .attributeError (Core.Text.ofString
          s!"'{name}' object has no attribute '{field}' and no __dict__ for setting new attributes"))))
      | _ => throw .unsupportedClass
    match update with
    | .error failure => .error (.preparation failure) state
    | .ok mutation =>
      match applyHeapUpdateWith Preparation.ordinary state.heap mutation with
      | .ok _ heap => .ok () { state with heap }
      | .error failure heap => .error (.preparation failure) { state with heap }

/-- Preserve each successful result and the state reached by its phase.
In particular, target selection does not run if the RHS fails. -/
@[expose] def storeAfterRhs (rhs target : EStateM Stop Reached Value)
    (store : Value → Value → EStateM Stop Reached Unit) : EStateM Stop Reached Unit := do
  let saved ← rhs
  let object ← target
  store object saved

def runStore (runner : Runner) (session : Session) (fuel : Nat) (plan : Store) :
    EStateM.Result Stop Reached Unit :=
  if fuel == 0 then .error .fuel { heap := session.heap } else
    let rhs := do
      let callee ← live session plan.rhs
      invoke runner session fuel plan.rhs callee []
    storeAfterRhs rhs (resolve runner session fuel plan.target)
      (fun object => checkedStore object plan.target.field) { heap := session.heap }

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor

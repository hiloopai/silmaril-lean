module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs

/-! Checked non-data reads and data-descriptor writes in a stock class suite.
Stock class and ordinary instance field stores update checked own namespaces.
None of these paths replaces general attribute dispatch. -/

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

inductive Operand where
  | integer (value : Int)
  | name (key : String)
  | nullary (callee : String)

structure Set where
  receiver : String
  member : String
  rhs : Operand

structure ClassFieldStore where
  receiver : String
  field : String
  rhs : Operand

inductive ComparisonUse where
  | discard
  | assert_

structure FieldComparison where
  receiver : String
  field : String
  rhs : Operand
  use : ComparisonUse

structure AssertRead where
  target : Access
  expected : Int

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

def operand? (scope : Scope) : Expr → Option Operand
  | .name name => (globalReference? scope name).map fun _ => .name name
  | .call (.name name) [] | .callWith (.name name) [] =>
    (globalReference? scope name).map fun _ => .nullary name
  | source => (integerLiteral? source).map .integer

@[expose] def set? (scope : Scope) : Stmt → Option Set
  | .assignTargets [.attribute (.name receiver) member] source => do
    let _ ← globalReference? scope receiver
    guard (!Class.reserved member && member != "mro")
    return ⟨receiver, member, ← operand? scope source⟩
  | _ => none

@[expose] def checkSet (scope : Scope) (stmt : Stmt) : Option {plan // set? scope stmt = some plan} :=
  match set? scope stmt with
  | none => none
  | some plan => some ⟨plan, rfl⟩

theorem checkSet_if (scope : Scope) (guard : Expr) (yes no : List Stmt) :
    checkSet scope (.if_ guard yes no) = none := rfl

@[expose] def classFieldStore? (scope : Scope) : Stmt → Option ClassFieldStore
  | .assignTargets [.attribute (.name receiver) field] source => do
    let _ ← globalReference? scope receiver
    guard (Class.ownedScalarName field)
    return ⟨receiver, field, ← operand? scope source⟩
  | _ => none

@[expose] def checkClassFieldStore (scope : Scope) (stmt : Stmt) :
    Option {plan // classFieldStore? scope stmt = some plan} :=
  match classFieldStore? scope stmt with
  | none => none
  | some plan => some ⟨plan, rfl⟩

theorem checkClassFieldStore_if (scope : Scope) (guard : Expr) (yes no : List Stmt) :
    checkClassFieldStore scope (.if_ guard yes no) = none := rfl

def fieldComparisonOf? (scope : Scope) (use : ComparisonUse) : Expr → Option FieldComparison
  | .comparison (.attribute (.name receiver) field) [(.eq, right)] => do
    let _ ← globalReference? scope receiver
    guard (!Class.reserved field && field != "mro")
    return ⟨receiver, field, ← operand? scope right, use⟩
  | _ => none

@[expose] def fieldComparison? (scope : Scope) : Stmt → Option FieldComparison
  | .expression source => fieldComparisonOf? scope .discard source
  | .assert_ source none => fieldComparisonOf? scope .assert_ source
  | _ => none

@[expose] def checkFieldComparison (scope : Scope) (stmt : Stmt) :
    Option {plan // fieldComparison? scope stmt = some plan} :=
  match fieldComparison? scope stmt with
  | none => none
  | some plan => some ⟨plan, rfl⟩

theorem checkFieldComparison_if (scope : Scope) (guard : Expr) (yes no : List Stmt) :
    checkFieldComparison scope (.if_ guard yes no) = none := rfl

@[expose] def assertRead? (scope : Scope) : Stmt → Option AssertRead
  | .assert_ (.comparison source [(.eq, .integer expected)]) none => do
    let access ← access? scope source
    return ⟨access, expected⟩
  | _ => none

@[expose] def checkAssertRead (scope : Scope) (stmt : Stmt) :
    Option {plan // assertRead? scope stmt = some plan} :=
  match assertRead? scope stmt with
  | none => none
  | some plan => some ⟨plan, rfl⟩

theorem checkAssertRead_if (scope : Scope) (guard : Expr) (yes no : List Stmt) :
    checkAssertRead scope (.if_ guard yes no) = none := rfl

inductive Selection where
  | value (object : Value)
  | call (getter : Function) (descriptor receiver : LinkedInstance) (owner : LinkedClass)
  | classCall (getter : Function) (descriptor : LinkedInstance) (owner : LinkedClass)

/-- Identify an exact non-data slot before considering the instance dictionary.
A class-ref member and arbitrary special slots are not classified here. -/
@[expose] def classify (heap : Heap) (receiver : LinkedInstance) (owner : LinkedClass) :
    Core.Closure.SuiteField → Except Failure Selection
  | .scalar atom | .replacedInstance _ atom | .ownScalarWrite atom => .ok (.value (Value.ofTupleElement atom))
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

/-- Check the live holder, suite member and descriptor class. The data slot
is selected independently of the receiver dictionary (which may already
contain the name). Anything outside this profile refuses without a store. -/
@[expose] def selectSetter (heap : Heap) (receiver : Value) (member : String) :
    Except Failure (Function × LinkedInstance × LinkedInstance) := do
  let .linkedInstance actual := receiver | throw .unsupportedClass
  let (owner, _, _) ← Class.instanceParts heap actual
  unless Class.flatStock owner && owner.method.isNone do throw .unsupportedClass
  let some (.instanceRef descriptor) := owner.suiteNamespace.bind (·.lookup member)
    | throw .unsupportedClass
  let (definition, _, _) ← Class.instanceParts heap descriptor
  unless Class.flatStock definition && definition.suiteNamespace.isNone &&
      definition.attributes.all (fun (name, _) => !Class.reserved name) do
    throw .unsupportedClass
  let some ("__set__", setter) := definition.method | throw .unsupportedClass
  return (setter, descriptor, actual)

/-- Select from the class's own live suite, not from a metaclass namespace.
Only a direct stock-metaclass owner and an ordinary named slot are admitted;
reserved stock metaclass fields and custom metaclass precedence are outside
this profile. There is no instance dictionary or scalar fallback. -/
@[expose] def selectClassGetter (heap : Heap) (owner : LinkedClass) (member : String) : Except Failure Selection := do
  let some live := heap.liveClassDefinition owner | throw .unsupportedClass
  unless Class.flatStock live && live.method.isNone && Class.ownedScalarName member do throw .unsupportedClass
  let some (.instanceRef descriptor) := live.suiteNamespace.bind (·.lookup member)
    | throw .unsupportedClass
  let (definition, _, _) ← Class.instanceParts heap descriptor
  unless Class.flatStock definition && definition.suiteNamespace.isNone &&
      definition.attributes.all (fun (name, _) => !Class.reserved name) do throw .unsupportedClass
  let some ("__get__", getter) := definition.method | throw .unsupportedClass
  return .classCall getter descriptor live

private def reachedResult {α : Type} (f : Heap → Except Failure α) : EStateM Stop Reached α := fun state =>
  match f state.heap with
  | .ok answer => .ok answer state
  | .error failure => .error (.preparation failure) state

private def live (session : Session) (name : String) : EStateM Stop Reached Value :=
  reachedResult fun heap => ({ session with heap }).readLiveName name

/-- Dispatch the saved selection; only an actual function selection enters
an ordinary frame. -/
def invokeSelected (runner : Runner) (session : Session) (fuel : Nat) : Selection → EStateM Stop Reached Value
  | .value result => pure result
  | .call getter descriptor actual owner =>
    invokeLinked runner session fuel "__get__" (.function getter)
      [.linkedInstance descriptor, .linkedInstance actual, .linkedClass owner]
  | .classCall getter descriptor owner =>
    invokeLinked runner session fuel "__get__" (.function getter)
      [.linkedInstance descriptor, .none, .linkedClass owner]

def resolve (runner : Runner) (session : Session) (fuel : Nat) (site : Access) : EStateM Stop Reached Value := do
  let receiver ← live session site.receiver
  let selected ← reachedResult (fun heap => select heap receiver site.member)
  invokeSelected runner session fuel selected

def checkPlainResult (heap : Heap) (handle : LinkedInstance) : Except Failure Unit := do
  let (owner, _, _) ← Class.instanceParts heap handle
  unless owner.emptyStrProfile || (Class.flatStock owner && owner.attributes.all (fun (name, _) => !Class.reserved name) &&
      owner.method.all (fun (name, _) => !Class.reserved name ||
        name == "__init__" || name == "__get__" || name == "__call__")) do
    throw .unsupportedClass

private def absentIntegerField (field : String) : Bool :=
  !Class.reserved field && !["as_integer_ratio", "bit_count", "bit_length", "conjugate",
    "denominator", "from_bytes", "imag", "is_integer", "numerator", "real", "to_bytes"].contains field

private def checkedRead (heap : Heap) (receiver : Value) (field : String) : Except Failure Value :=
  match receiver with
  | .linkedInstance handle => do
    checkPlainResult heap handle
    Class.readAttribute heap receiver field
  | .int _ | .bool _ => do
    unless absentIntegerField field do throw .unsupportedClass
    let some name := Class.valueTypeName heap receiver | throw .unsupportedClass
    throw (Class.missingAttribute name field)
  | _ => throw .unsupportedClass

/-- Positionals in a live field call evaluate to exact values, not to tuple
components. The literal arm only records the checked source representation. -/
inductive LiveActual where
  | value (item : Core.Closure.GlobalTupleItem)
  | field (receiver member : String)

def LiveActual.isField : LiveActual → Bool
  | .field .. => true
  | .value _ => false

/-- Save a read of the actual class or instance. The class case must pass
exactly the flat owner guard of a plain class write. The instance selector
excludes unclassified suite slots even with an own shadow. -/
def readCallField (heap : Heap) (receiver : Value) (field : String) : Except Failure Value := do
  match receiver with
  | .linkedClass handle => Class.readFlatField heap handle field
  | _ =>
    unless Class.ownedScalarName field do throw .unsupportedClass
    checkedRead heap receiver field

/-- Use the ordinary integer comparison (including the checked bool cases)
and the bare assertion boundary, not the assertion-helper invocation. -/
def assertInt (value : Value) (expected : Int) : Except Failure Unit := do
  match ← value.equalInt expected with
  | .bool true => pure ()
  | .bool false => throw (.defined .assertionError)
  | _ => throw .unsupportedEqualityOperands

/-- A fresh lookup and invocation precede the field read. A failed lookup
or getter cannot continue to either the attribute read or the assertion. -/
@[expose] def assertAfterGet (get : EStateM Stop Reached Value)
    (read : Value → EStateM Stop Reached Value) (test : Value → EStateM Stop Reached Unit) :
    EStateM Stop Reached Unit := do
  let actual ← get
  let field ← read actual
  test field

def runAssertRead (runner : Runner) (session : Session) (fuel : Nat) (plan : AssertRead) :
    EStateM.Result Stop Reached Unit :=
  if fuel == 0 then .error .fuel { heap := session.heap } else
    assertAfterGet (resolve runner session fuel plan.target)
      (fun value => reachedResult fun heap => checkedRead heap value plan.target.field)
      (fun value => reachedResult fun _ => assertInt value plan.expected) { heap := session.heap }

private def checkedStore (receiver : Value) (field : String) (saved : Value) : EStateM Stop Reached Unit :=
  fun state =>
    let update : Except Failure Class.HeapUpdate := do
      match receiver with
      | .linkedInstance handle =>
        checkPlainResult state.heap handle
        Class.storeAttribute state.heap receiver field saved
      | .int _ | .bool _ =>
        -- Stock integer attributes are not modeled as writable fields.
        -- Only a missing name gets the no-instance-dictionary diagnostic.
        unless absentIntegerField field do throw .unsupportedClass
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

private def evalOperand (runner : Runner) (session : Session) (fuel : Nat) :
    Operand → EStateM Stop Reached Value
  | .integer value => pure (.int value)
  | .name key => live session key
  | .nullary name => do
    let callee ← live session name
    invoke runner session fuel name callee []

/-- Deliberately discard a successful return; preserve call effects and
errors, with no fall-through to an ordinary instance store. -/
@[expose] def discardSetterReturn (call : EStateM Stop Reached Value) : EStateM Stop Reached Unit :=
  fun reached => match call reached with
    | .ok _ after => .ok () after
    | .error failure after => .error failure after

/-- A failure to select a supported setter is not proof that the receiver
uses the stock store. Require an exact flat class with scalar namespace and
no method or reserved entries (or the checked passive native `str`
layout) before allowing any own-field mutation. -/
@[expose] def plainModuleStore (heap : Heap) (receiver : Value) (field : String)
    (saved : Value) : Except Failure Class.HeapUpdate := do
  unless Class.ownedScalarName field do throw .unsupportedClass
  let .linkedInstance actual := receiver | throw .unsupportedClass
  let (owner, _, _) ← Class.instanceParts heap actual
  unless owner.emptyStrProfile || (Class.flatStock owner && owner.method.isNone && owner.flatWrites?.isSome &&
      (Class.scalarFields owner).all (fun (name, _) => !Class.reserved name)) do
    throw .unsupportedClass
  match saved with
  | .int _ | .bool _ => Class.storeAttribute heap receiver field saved
  | _ => throw .unsupportedClass

private def storePlainModuleField (receiver : Value) (field : String) (saved : Value) :
    EStateM Stop Reached Unit := fun state =>
  match plainModuleStore state.heap receiver field saved with
  | .error failure => .error (.preparation failure) state
  | .ok mutation =>
    match applyHeapUpdateWith Preparation.ordinary state.heap mutation with
    | .ok _ heap => .ok () { state with heap }
    | .error failure heap => .error (.preparation failure) { state with heap }

/-- The ordinary alternative is only considered at selection, never after
an invocation fails. The reached RHS and receiver are each saved once. -/
def runSet (runner : Runner) (session : Session) (fuel : Nat) (plan : Set) (allowPlain : Bool) :
    EStateM.Result Stop Reached Unit :=
  if fuel == 0 then .error .fuel { heap := session.heap } else
    storeAfterRhs (evalOperand runner session fuel plan.rhs) (live session plan.receiver)
      (fun receiver saved => fun state =>
        match selectSetter state.heap receiver plan.member with
        | .ok (setter, descriptor, actual) =>
          discardSetterReturn (invokeLinked runner session fuel "__set__" (.function setter)
            [.linkedInstance descriptor, .linkedInstance actual, saved]) state
        | .error failure =>
          if allowPlain then storePlainModuleField receiver plan.member saved state
          else .error (.preparation failure) state) { heap := session.heap }

/-- The RHS may write or rebind the target name. Only after it succeeds
is the live class resolved, and its own slot is updated in place. -/
def runClassFieldStore (runner : Runner) (session : Session) (fuel : Nat)
    (plan : ClassFieldStore) : EStateM.Result Stop Reached Unit :=
  if fuel == 0 then .error .fuel { heap := session.heap } else
    storeAfterRhs (evalOperand runner session fuel plan.rhs) (live session plan.receiver)
      (fun receiver saved => fun state =>
        match Class.storeFlatField state.heap receiver plan.field saved with
        | .error failure => .error (.preparation failure) state
        | .ok mutation =>
          match applyHeapUpdateWith Preparation.ordinary state.heap mutation with
          | .ok _ heap => .ok () { state with heap }
          | .error failure heap => .error (.preparation failure) { state with heap }) { heap := session.heap }

/-- The bounded equality is numeric, including Python's bool/int equality.
Discarding the result does not suppress either operand or any reached fault. -/
@[expose] def finishComparison (use : ComparisonUse) (left right : Value) : Except Failure Unit := do
  let n ← match right with
    | .int value => pure value
    | .bool value => pure (if value then 1 else 0)
    | _ => throw .unsupportedEqualityOperands
  match left with
  | .int _ | .bool _ => pure ()
  | _ => throw .unsupportedEqualityOperands
  match ← left.equalInt n with
  | .bool result =>
    match use with
    | .discard => pure ()
    | .assert_ => if result then pure () else throw (.defined .assertionError)
  | _ => throw .unsupportedEqualityOperands

/-- Save the observed field before the RHS; a RHS call may mutate the old
receiver or rebind its module name. Nothing rereads the field at settlement. -/
@[expose] def compareInOrder (left right : EStateM Stop Reached Value)
    (finish : Value → Value → EStateM Stop Reached Unit) : EStateM Stop Reached Unit := do
  let saved ← left
  let expected ← right
  finish saved expected

/-- Dispatch on the actual receiver. Instance access classifies a suite
member before considering an own shadow; class access has a separate lookup
and operand shape. Neither path falls back after selecting a slot. -/
@[expose] def comparisonSelection (heap : Heap) (actual : Value) (field : String) : Except Failure Selection :=
  match actual with
  | .linkedClass owner => selectClassGetter heap owner field
  | .linkedInstance handle => do
    let (owner, _, _) ← Class.instanceParts heap handle
    match owner.suiteNamespace.bind (·.lookup field) with
    | some _ => select heap actual field
    | none =>
      checkPlainResult heap handle
      return .value (← Class.readAttribute heap actual field)
  | _ => .error .unsupportedClass

def runFieldComparison (runner : Runner) (session : Session) (fuel : Nat) (plan : FieldComparison) :
    EStateM.Result Stop Reached Unit :=
  if fuel == 0 then .error .fuel { heap := session.heap } else
    let field := do
      let actual ← live session plan.receiver
      let selected ← reachedResult fun heap => comparisonSelection heap actual plan.field
      invokeSelected runner session fuel selected
    compareInOrder field (evalOperand runner session fuel plan.rhs)
      (fun lhs rhs => reachedResult fun _ => finishComparison plan.use lhs rhs) { heap := session.heap }

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor

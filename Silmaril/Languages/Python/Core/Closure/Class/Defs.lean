module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Ordinary linked class namespaces and construction -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Class

abbrev Fields := List (String × Core.Module.TupleDispatch.Element)

inductive Builder where
  | missing
  | stock
  | nonCallable
  | unsupported
  deriving DecidableEq, Repr

inductive Read (layout : Layout) where
  | literal (value : Core.Module.TupleDispatch.Element)
  | namespaceName (name : String)
  | capture (name : String) (slot : CaptureSlot layout)
  deriving Repr

structure Method (layout : Layout) where
  name : String
  ref : CodeRef
  captures : Fin ref.layout.captures → CaptureSlot layout

abbrev Assignments (layout : Layout) := List (String × Read layout)

structure Plan (layout : Layout) (operand : Type) where
  name : String
  bases : List operand
  assignments : Assignments layout
  method : Option (Method layout × Assignments layout) := none

def reserved (name : String) : Bool := name.startsWith "__"

def readable (name : String) : Bool := !reserved name || name == "__call__"

def unboundFreeName (name : String) : RuntimeError :=
  .raisedInstance (.message .nameError (Core.Text.ofString
    s!"cannot access free variable '{name}' where it is not associated with a value in enclosing scope"))

def readNamespace (fields : Fields) (method : Option (String × Function)) (name : String) :
    Option Value :=
  match fields.lookup name with
  | some value => some (Value.ofTupleElement value)
  | none => (method.filter (·.1 == name)).map fun entry => .function entry.2

def Read.eval {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (fields : Fields) (method : Option (String × Function)) :
    Read layout → Except Failure Value
  | .literal value => .ok (Value.ofTupleElement value)
  | .namespaceName name =>
    ((readNamespace fields method name).orElse fun _ => globals name).elim
      (.error (.defined (.nameError name))) .ok
  | .capture name slot =>
    match readNamespace fields method name with
    | some value => .ok value
    | none => heap.read (frame.captureCell slot) (unboundFreeName name)

def bindField (fields : Fields) (name : String) (value : Core.Module.TupleDispatch.Element) : Fields :=
  if (fields.lookup name).isSome then
    fields.map fun entry => if entry.1 = name then (name, value) else entry
  else fields ++ [(name, value)]

def runBody {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (assignments : Assignments layout) (before : Fields := [])
    (method : Option (String × Function) := none) : Except Failure Fields :=
  assignments.foldlM (init := before) fun fields (name, read) => do
    let value ← read.eval globals heap frame fields method
    let some scalar := value.tupleElement? | throw .unsupportedClass
    return bindField fields name scalar

def Heap.liveClass (heap : Heap) (definition : LinkedClass) : Bool :=
  match heap.lookup definition.identity with
  | some (some (.linkedClass stored)) => decide (stored = definition)
  | _ => false

def typeError (message : String) : RuntimeError :=
  .raisedInstance (.message .typeError (Core.Text.ofString message))

inductive Base where
  | object
  | linked (identity : CellId)
  | rejects (error : RuntimeError)

/-- Scalar non-type bases in this profile select a stock metaclass whose
three-argument call fails after the body. Other metaclasses are outside it. -/
def selectBase (heap : Heap) : Option Value → Except Failure Base
  | none | some .stockObjectClass => .ok .object
  | some (.linkedClass definition) =>
    if definition.pair.isNone && Heap.liveClass heap definition then .ok (.linked definition.identity)
    else .error .unsupportedClass
  | some .none => .ok (.rejects (typeError "NoneType takes no arguments"))
  | some (.int _) => .ok (.rejects (typeError "int expected at most 2 arguments, got 3"))
  | some (.bool _) => .ok (.rejects (typeError "bool expected at most 1 argument, got 3"))
  | some (.stockObject identity) =>
    if heap.hasStockObject identity then .ok (.rejects (typeError "object() takes no arguments"))
    else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- Evaluate the implicit module read and then the assignments. A rejected
metaclass call cannot publish the class. The body has a fresh namespace. -/
def build {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (base : Option Value) (assignments : Assignments layout)
    (method : Option (Method layout × Assignments layout) := none) : Except Failure LinkedClass := do
  let selected ← selectBase heap base
  let some value := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := value | throw .unsupportedClass
  let fields ← runBody globals heap frame assignments
  let (fields, method) ← match method with
    | none => pure (fields, none)
    | some (checked, remaining) => do
      let fn := frame.closure checked.ref checked.captures
      let method := some (checked.name, fn)
      let priorFields := fields.filter (·.1 != checked.name)
      let after ← runBody globals heap frame remaining priorFields method
      pure (after, if (after.lookup checked.name).isSome then none else method)
  match selected with
  | .rejects error => throw (.defined error)
  | .object => return ⟨⟨heap.next⟩, name, moduleName, none, fields, method, none⟩
  | .linked identity => return ⟨⟨heap.next⟩, name, moduleName, some identity, fields, method, none⟩

def instanceParts (heap : Heap) (instanceValue : LinkedInstance) :
    Except Failure (LinkedClass × Option Core.Module.Dictionary.Object × List Core.Module.Dictionary.Entry) := do
  let some (some (.linkedInstanceData stored dictionary)) := heap.lookup instanceValue.identity
    | throw .unsupportedClass
  let some (some (.linkedClass definition)) := heap.lookup instanceValue.classId
    | throw .unsupportedClass
  unless stored = instanceValue && definition.identity = instanceValue.classId do
    throw .unsupportedClass
  match dictionary with
  | none => return (definition, none, [])
  | some object =>
    let some entries := heap.dictionaryEntries? object | throw .unsupportedClass
    return (definition, dictionary, entries)

def attributeKey (name : String) : Core.Module.Dictionary.Atom :=
  .text (Core.Text.ofString name)

def missingAttribute (name field : String) : Failure :=
  let typeName := String.fromUTF8Lossy (name.toUTF8.extract 0 100)
  .defined (.raisedInstance (.message .attributeError
    (Core.Text.ofString s!"'{typeName}' object has no attribute '{field}'")))

inductive DictionaryAccess where
  | existing (object : Core.Module.Dictionary.Object)
  | materialize (instanceValue : LinkedInstance)

def instanceDictionary (heap : Heap) : Value → Except Failure DictionaryAccess
  | .stockObject identity =>
    if heap.hasStockObject identity then .error (missingAttribute "object" "__dict__")
    else .error .unsupportedClass
  | .linkedInstance instanceValue =>
    (instanceParts heap instanceValue).map fun (_, dictionary, _) =>
      dictionary.elim (.materialize instanceValue) .existing
  | _ => .error .unsupportedClass

def checkedParent (heap : Heap) (definition : LinkedClass) (base : CellId) : Except Failure LinkedClass := do
  let some (some (.linkedClass parent)) := heap.lookup base | throw .unsupportedClass
  unless parent.identity = base && base.address < definition.identity.address do
    throw .unsupportedClass
  return parent

/-- Check the complete legacy base chain before using it as input to C3.
Only plain object-shaped heap classes can enter the pair profile. -/
def plainAncestry (heap : Heap) : Nat → LinkedClass → Except Failure (List ClassIdentity)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition => do
    unless definition.pair.isNone && definition.method.isNone &&
        definition.attributes.all (fun (name, _) => !reserved name) do throw .unsupportedClass
    let tail ← match definition.base with
      | none => pure [.object]
      | some parent => (checkedParent heap definition parent).bind (plainAncestry heap fuel)
    return .linked definition.identity :: tail

/-- The admitted base identities all have the exact stock `type` metaclass.
Their solid layouts are the object root, or the two incomparable native
roots for `int` and `list`. Python-defined object-shaped classes do not
change that root; class hooks, slots, and other type layouts are excluded. -/
structure PairBase where
  identity : ClassIdentity
  solid : ClassIdentity
  mro : List ClassIdentity

def pairBase (heap : Heap) : Value → Except Failure PairBase
  | .stockObjectClass => .ok ⟨.object, .object, [.object]⟩
  | .stockBuiltin .int => .ok ⟨.int, .int, [.int, .object]⟩
  | .stockListClass => .ok ⟨.list, .list, [.list, .object]⟩
  | .linkedClass definition => do
    unless Heap.liveClass heap definition do throw .unsupportedClass
    return ⟨.linked definition.identity, .object, ← plainAncestry heap heap.next definition⟩
  | _ => .error .unsupportedClass

def bestBase (left right : PairBase) : Except Failure ClassIdentity :=
  if left.solid == right.solid || right.solid == .object then .ok left.identity
  else if left.solid == .object then .ok right.identity
  else .error (.defined (typeError "multiple bases have instance lay-out conflict"))

/-- Pick the first remaining head absent from every tail. Fuel can be the
sum of initial lengths because every emitted identity removes an occurrence. -/
def mergeMro : Nat → List (List ClassIdentity) → Except (List ClassIdentity) (List ClassIdentity)
  | 0, inputs => if inputs.all List.isEmpty then .ok [] else .error []
  | fuel + 1, inputs =>
    let heads := inputs.filterMap List.head?
    match heads.find? (fun head => inputs.all fun row => !row.tail.contains head) with
    | some head => (mergeMro fuel (inputs.map fun row =>
        if row.head? == some head then row.tail else row)).map (head :: ·)
    | none => if heads.isEmpty then .ok [] else .error heads.eraseDups

def identityName (heap : Heap) : ClassIdentity → Except Failure String
  | .object => .ok "object"
  | .int => .ok "int"
  | .list => .ok "list"
  | .linked id => do
    let some (some (.linkedClass definition)) := heap.lookup id | throw .unsupportedClass
    return definition.name

def buildPair {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (first second : Value) (assignments : Assignments layout) : Except Failure LinkedClass := do
  let left ← pairBase heap first
  let right ← pairBase heap second
  let some value := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := value | throw .unsupportedClass
  let fields ← runBody globals heap frame assignments
  let best ← bestBase left right
  if left.identity == right.identity then
    let duplicate ← identityName heap left.identity
    throw (.defined (typeError s!"duplicate base class {duplicate}"))
  let inputs := [left.mro, right.mro, [left.identity, right.identity]]
  match mergeMro (left.mro.length + right.mro.length + 2) inputs with
  | .ok mro => return ⟨⟨heap.next⟩, name, moduleName, none, fields, none,
      some ⟨left.identity, right.identity, best, mro⟩⟩
  | .error blocked =>
    let names ← blocked.mapM (identityName heap)
    let message := "Cannot create a consistent method resolution order (MRO) for bases " ++ String.intercalate ", " names
    if names.isEmpty || message.toUTF8.size >= 1000 then throw .unsupportedClass
    else throw (.defined (typeError message))

def buildFromBases {layout : Layout} {α : Type} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (plan : Plan layout α) (bases : List Value) : Except Failure LinkedClass :=
  match bases with
  | [] => build globals heap frame plan.name none plan.assignments plan.method
  | [only] => build globals heap frame plan.name (some only) plan.assignments plan.method
  | [first, second] =>
    if plan.method.isNone then buildPair globals heap frame plan.name first second plan.assignments
    else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- Legacy instance and method operations cannot treat a pair as a
single-inheritance record. -/
def lookupMember {α : Type} (heap : Heap) (select : LinkedClass → Option α) :
    Nat → LinkedClass → Except Failure (Option α)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition =>
    if definition.pair.isSome then .error .unsupportedClass else
    match select definition, definition.base with
    | some value, _ => .ok (some value)
    | none, none => .ok none
    | none, some base =>
      (checkedParent heap definition base).bind (lookupMember heap select fuel)

/-- Include the class itself and every linked base. The stock object root
has no linked heap identity. -/
def lineage (heap : Heap) : Nat → LinkedClass → Except Failure (List CellId)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition =>
    if definition.pair.isSome then .error .unsupportedClass else
    match definition.base with
    | none => .ok [definition.identity]
    | some base => do
      let parent ← checkedParent heap definition base
      let tail ← lineage heap fuel parent
      return definition.identity :: tail

def checkedLineage (heap : Heap) (definition : LinkedClass) : Except Failure (List CellId) :=
  if Heap.liveClass heap definition then lineage heap heap.next definition
  else .error .unsupportedClass

/-- Module checks project exact linked-class fields; they do not materialize
identity-bearing tuples or expose a mapping proxy. -/
inductive Observation where
  | truth (receiver : String)
  | same (left right : String)
  | equalField (receiver field : String) (expected : Core.Module.TupleDispatch.Element)
  | noneField (receiver field : String)
  | lineage (receiver : String) (mro : Bool) (expected : List String)

def readObservedClass (globals : String → Option Value) (heap : Heap) (name : String) : Except Failure LinkedClass := do
  let some value := heap.lookupGlobal globals name | throw (.defined (.nameError name))
  let .linkedClass definition := value | throw .unsupportedClass
  if Heap.liveClass heap definition then return definition else throw .unsupportedClass

def observePairField (heap : Heap) (definition : LinkedClass) (field : String) :
    List ClassIdentity → Except Failure (Option Core.Module.TupleDispatch.Element)
  | [] => .ok none
  | .object :: rest => observePairField heap definition field rest
  | .linked id :: rest => do
    let cls ← checkedParent heap definition id
    if let some value := cls.attributes.lookup field then return some value
    else observePairField heap definition field rest
  | _ => .error .unsupportedClass -- Stock native descriptor lookup is not modeled.

def observeScalarField (heap : Heap) (definition : LinkedClass) (field : String) :
    Except Failure Core.Module.TupleDispatch.Element :=
  match field with
  | "__name__" => .ok (.text (Core.Text.ofString definition.name))
  | "__module__" => .ok (.text definition.moduleName)
  | "__doc__" => .ok (.scalar .none)
  | _ => do
    unless !reserved field && field != "mro" do throw .unsupportedClass
    let select (entry : LinkedClass) : Option (Except Failure Core.Module.TupleDispatch.Element) :=
      if entry.method.any (·.1 == field) then some (.error .unsupportedClass)
      else (entry.attributes.lookup field).map Except.ok
    let value ← match definition.pair with
      | none => lookupMember heap select heap.next definition
      | some pair =>
        if let some own := definition.attributes.lookup field then pure (some (.ok own))
        else (observePairField heap definition field pair.mro).map (Option.map Except.ok)
    if let some observed := value then observed
    else if definition.name.toUTF8.size > 100 then throw .unsupportedClass
    else throw (.defined (.raisedInstance (.message .attributeError
      (Core.Text.ofString s!"type object '{definition.name}' has no attribute '{field}'"))))

def resolveObservedIdentity (globals : String → Option Value) (heap : Heap) (name : String) :
    Except Failure ClassIdentity := do
  let some value := heap.lookupGlobal globals name | throw (.defined (.nameError name))
  match value with
  | .stockObjectClass => return .object
  | .stockBuiltin .int => return .int
  | .stockListClass => return .list
  | .linkedClass definition =>
    if Heap.liveClass heap definition then return .linked definition.identity else throw .unsupportedClass
  | _ => throw .unsupportedClass

def Observation.eval (globals : String → Option Value) (heap : Heap) : Observation → Except Failure Value
  | .truth receiver => (readObservedClass globals heap receiver).map fun _ => .bool true
  | .same left right => do
    let first ← readObservedClass globals heap left
    let second ← readObservedClass globals heap right
    return .bool (first.identity == second.identity)
  | .equalField receiver field expected => do
    let definition ← readObservedClass globals heap receiver
    return .bool ((← observeScalarField heap definition field).equal expected)
  | .noneField receiver field => do
    let definition ← readObservedClass globals heap receiver
    return .bool (match ← observeScalarField heap definition field with | .scalar .none => true | _ => false)
  | .lineage receiver mro expected => do
    let definition ← readObservedClass globals heap receiver
    let identities ← match definition.pair with
      | some pair => pure (if mro then .linked definition.identity :: pair.mro else [pair.left, pair.right])
      | none =>
        if mro then do
          let ancestry ← checkedLineage heap definition
          pure (ancestry.map .linked ++ [.object])
        else pure [definition.base.elim .object .linked]
    let actual ← expected.mapM (resolveObservedIdentity globals heap)
    return .bool (identities == actual)

def linkedInstanceLineage (heap : Heap) (instanceValue : LinkedInstance) : Except Failure (List CellId) := do
  let (definition, _, _) ← instanceParts heap instanceValue
  checkedLineage heap definition

/-- Stock identities used for class tests. The only cross-class edge in
this scalar and container family is from bool to int, plus the object root. -/
inductive ExactClass where
  | object | type | noneType | bool | int | float | str | bytes | tuple | list | dict | set
  | exception (kind : ExceptionClass)
  deriving DecidableEq

def ExactClass.derivesFrom (actual expected : ExactClass) : Bool :=
  decide (actual = expected ∨ expected = .object ∨ (actual = .bool ∧ expected = .int)) ||
  match actual, expected with
  | .exception child, .exception parent => decide (parent.catches child)
  | _, _ => false

def exactClassToken? : Value → Option ExactClass
  | .stockObjectClass => some .object
  | .stockTypeClass => some .type
  | .stockBoolClass => some .bool
  | .stockBuiltin .int => some .int
  | .stockBuiltin .float => some .float
  | .stockStrClass => some .str
  | .stockBuiltin .bytes => some .bytes
  | .stockBuiltin .tuple => some .tuple
  | .stockListClass => some .list
  | .stockDictClass => some .dict
  | .stockSetClass => some .set
  | .exceptionClass kind => some (.exception kind)
  | _ => none

def exactInstanceClass? (heap : Heap) : Value → Option ExactClass
  | .none => some .noneType
  | .bool _ => some .bool
  | .int _ => some .int
  | .float64 _ => some .float
  | .text _ => some .str
  | .bytes _ => some .bytes
  | .tuple _ => some .tuple
  | .tupleObject object => (heap.flatTupleContents? (.tupleObject object)).map fun _ => .tuple
  | .flatList object => (heap.listMembers? object).map fun _ => .list
  | .dictionary object => (heap.dictionaryEntries? object).map fun _ => .dict
  | .stockSet identity => (heap.stockSetMembers? identity).map fun _ => .set
  | .stockObject identity => if heap.hasStockObject identity then some .object else none
  | .exceptionInstance exception => some (.exception exception.classify)
  | value => (exactClassToken? value).map fun _ => .type

inductive ClassTest where
  | instanceOf
  | subclassOf

def ClassTest.invalidClassInfo : ClassTest → RuntimeError
  | .instanceOf => typeError "isinstance() arg 2 must be a type, a tuple of types, or a union"
  | .subclassOf => typeError "issubclass() arg 2 must be a class, a tuple of classes, or a union"

/-- These scalar values cannot be types or supply a custom class protocol.
An unrepresented value must stay outside the checked profile. -/
def scalarNonClass : Value → Bool
  | .none | .bool _ | .int _ | .float64 _ | .text _ => true
  | _ => false

/-- Exact non-class values whose stock types have no `__bases__`.
Tuples instead need the classinfo traversal. -/
def exactNonClass (heap : Heap) (value : Value) : Bool :=
  match exactInstanceClass? heap value with
  | none | some .type | some .tuple => false
  | some _ => true

/-- The linked instance path checks the reached object and class identities. -/
def testLinkedInstance (heap : Heap) (instanceValue : LinkedInstance) : Value → Except Failure Bool
  | .linkedClass expected => do
    let actual ← linkedInstanceLineage heap instanceValue
    let _ ← checkedLineage heap expected
    return actual.contains expected.identity
  | .stockObjectClass => (linkedInstanceLineage heap instanceValue).map fun _ => true
  | expected =>
    if scalarNonClass expected then throw (.defined ClassTest.instanceOf.invalidClassInfo)
    else throw .unsupportedPreparedCall

def ClassTest.testLeaf (heap : Heap) (test : ClassTest) (subject expected : Value) :
    Except Failure Bool := do
  match test, subject with
  | .instanceOf, .linkedInstance instanceValue => testLinkedInstance heap instanceValue expected
  | _, _ =>
    let target := exactClassToken? expected
    let invalidInfo := exactNonClass heap expected
    unless target.isSome || invalidInfo do throw .unsupportedPreparedCall
    let actual ← match test with
      | .instanceOf => pure (exactInstanceClass? heap subject)
      | .subclassOf =>
        if exactNonClass heap subject || (heap.flatTupleContents? subject).isSome then
          throw (.defined (typeError "issubclass() arg 1 must be a class"))
        else pure (exactClassToken? subject)
    let some actual := actual | throw .unsupportedPreparedCall
    let some target := target | throw (.defined test.invalidClassInfo)
    return actual.derivesFrom target

/-- Explicit classinfo tuples are traversed left to right after all their
expressions are prepared. Empty subtuples contribute no leaves. -/
def ClassTest.scan (heap : Heap) (test : ClassTest) (subject : Value) :
    List Value → Except Failure Value
  | [] => .ok (.bool false)
  | expected :: rest => do
    if ← test.testLeaf heap subject expected then return .bool true
    else test.scan heap subject rest

def ClassTest.invoke (heap : Heap) (test : ClassTest) : List Value → Except Failure Value
  | [subject, expected] => test.scan heap subject [expected]
  | arguments => .error (.defined (.positionalArity 2 arguments.length))

def invokeStockIsinstance (heap : Heap) : List Value → Except Failure Value :=
  ClassTest.invoke heap .instanceOf

def lookupAttribute (heap : Heap) (receiver : LinkedInstance) (field : Core.Text)
    (definition : LinkedClass) : Except Failure (Option Value) :=
  lookupMember heap (fun cls =>
    match cls.attributes.find? (fun (name, _) => Core.Text.ofString name == field) with
    | some (_, value) => some (Value.ofTupleElement value)
    | none => (cls.method.filter (fun entry => Core.Text.ofString entry.1 == field)).map fun (_, fn) =>
        .boundMethod ⟨receiver, fn⟩)
    heap.next definition

def lookupMethod (heap : Heap) (definition : LinkedClass) (name : String) :
    Except Failure (Option Function) :=
  lookupMember heap (fun cls => (cls.method.filter (·.1 == name)).map Prod.snd) heap.next definition

def initializer (heap : Heap) (definition : LinkedClass) : Except Failure (Option Function) :=
  if Heap.liveClass heap definition then lookupMethod heap definition "__init__"
  else .error .unsupportedClass

/-- An instance call consults the type's slot, bypassing the instance
dictionary even when it contains a value under the same name. -/
def instanceCall (heap : Heap) (instanceValue : LinkedInstance) : Except Failure Function := do
  let (definition, _, _) ← instanceParts heap instanceValue
  let method ← lookupMethod heap definition "__call__"
  let typeName := String.fromUTF8Lossy (definition.name.toUTF8.extract 0 200)
  method.elim (.error (.defined (typeError s!"'{typeName}' object is not callable"))) .ok

def exceptionTypeName : ExceptionClass → String
  | .exception => "Exception"
  | .assertionError => "AssertionError"
  | .attributeError => "AttributeError"
  | .keyError => "KeyError"
  | .indexError => "IndexError"
  | .importError => "ImportError"
  | .moduleNotFoundError => "ModuleNotFoundError"
  | .nameError => "NameError"
  | .unboundLocalError => "UnboundLocalError"
  | .typeError => "TypeError"
  | .valueError => "ValueError"
  | .zeroDivisionError => "ZeroDivisionError"
  | .overflowError => "OverflowError"
  | .runtimeError => "RuntimeError"
  | .syntaxError => "SyntaxError"
  | .stopIteration => "StopIteration"

def ExactClass.name : ExactClass → String
  | .object => "object"
  | .type => "type"
  | .noneType => "NoneType"
  | .bool => "bool"
  | .int => "int"
  | .float => "float"
  | .str => "str"
  | .bytes => "bytes"
  | .tuple => "tuple"
  | .list => "list"
  | .dict => "dict"
  | .set => "set"
  | .exception kind => exceptionTypeName kind

/-- Validate the explicit first argument after positional arity checking. -/
def superType (heap : Heap) (value : Value) : Except Failure ExactClass := do
  if let some cls := exactClassToken? value then return cls
  let some kind := exactInstanceClass? heap value | throw .unsupportedPreparedCall
  throw (.defined (typeError s!"super() argument 1 must be a type, not {kind.name}"))

/-- The stock two-argument check tries subclass binding first, then
instance binding. Exact stock objects have no custom __class__ lookup. -/
def rejectStockSuper (heap : Heap) (expected : ExactClass) (receiver : Value) :
    Except Failure Value := do
  let some kind := exactInstanceClass? heap receiver | throw .unsupportedPreparedCall
  let cls := exactClassToken? receiver
  if kind = .noneType || kind.derivesFrom expected || cls.any (·.derivesFrom expected) then
    throw .unsupportedPreparedCall
  let actual := cls.elim s!"instance of {kind.name}" (fun cls => s!"type {cls.name}")
  throw (.defined (typeError
    s!"super(type, obj): obj ({actual}) is not an instance or subtype of type ({expected.name})."))

/-- The represented profile observes explicit stock rejections only.
Successful bound and unbound super objects and implicit frame lookup
are outside this entry point. -/
def invokeStockSuper {Input : Type} (heap : Heap) (project : Input → Option Value) :
    List Input → Except Failure Value
  | [] => .error .unsupportedPreparedCall
  | [input] => do
    let some value := project input | throw .unsupportedPreparedCall
    let _ ← superType heap value
    throw .unsupportedPreparedCall
  | [input, receiver] => do
    let some kind := project input | throw .unsupportedPreparedCall
    let expected ← superType heap kind
    let some value := project receiver | throw .unsupportedPreparedCall
    rejectStockSuper heap expected value
  | arguments =>
    .error (.defined (typeError s!"super() expected at most 2 arguments, got {arguments.length}"))

def valueTypeName (heap : Heap) : Value → Option String
  | .localModule _ => some "module"
  | .int _ => some "int"
  | .bool _ => some "bool"
  | .float64 _ => some "float"
  | .text _ => some "str"
  | .bytes _ => some "bytes"
  | .none => some "NoneType"
  | .function _ | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .assertInHelper | .assertNotInHelper => some "function"
  | .boundMethod _ => some "method"
  | .boundIteratorNext _ => some "method-wrapper"
  | .boundDictionary .. => some "builtin_function_or_method"
  | .assertRaisesHelper _ => some "function"
  | .tuple _ | .functionTuple .. | .tupleObject _ | .exceptionTypeTuple _ => some "tuple"
  | .updateSequence sequence => some (match sequence.kind with | .list => "list" | .tuple => "tuple")
  | .dictionary _ => some "dict"
  | .flatList _ => some "list"
  | .dictionaryView identity => (heap.dictionaryView? identity).map fun (kind, _) => "dict_" ++ kind.name
  | .stockSet _ => some "set"
  | .stockBuiltin .print
  | .stockHasattr | .stockIsinstance | .stockBuiltin .issubclass | .stockBuiltin .len | .stockBuiltin .eval | .stockBuiltin .exec | .stockIterator _ =>
    some "builtin_function_or_method"
  | .tupleIterator _ => some "tuple_iterator"
  | .listIterator _ => some "list_iterator"
  | .stockObject _ => some "object"
  | .stockObjectClass | .stockTypeClass | .stockStrClass | .stockBoolClass | .stockListClass
  | .stockDictClass | .stockSetClass | .linkedClass _ | .exceptionClass _
  | .stockBuiltin .int | .stockBuiltin .float | .stockBuiltin .tuple | .stockBuiltin .super | .stockBuiltin .range | .stockBuiltin .bytes => some "type"
  | .linkedInstance instanceValue => (instanceParts heap instanceValue).toOption.map
      fun (definition, _, _) => definition.name
  | .exceptionInstance exception => some (exceptionTypeName exception.classify)
  | .flatListData .. | .nestedListData .. | .dictionaryData _ | .namespaceDictionaryData _ | .dictionaryViewData .. | .stockSetData _ | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ => none

def finishInitializer (heap : Heap) (instanceValue : LinkedInstance) :
    Value → Except Failure Value
  | .none => .ok (.linkedInstance instanceValue)
  | value => do
    let some name := valueTypeName heap value | throw .unsupportedClass
    let typeName := String.fromUTF8Lossy (name.toUTF8.extract 0 200)
    throw (.defined (typeError s!"__init__() should return None, not '{typeName}'"))

def instanceAttribute (heap : Heap) (instanceValue : LinkedInstance) (field : Core.Text) :
    Except Failure (LinkedClass × Option Value) := do
  if [95, 95].isPrefixOf field.points && field != Core.Text.ofString "__call__" then throw .unsupportedClass
  let (definition, _, entries) ← instanceParts heap instanceValue
  let value ← match Core.Module.Dictionary.lookup entries (.text field) with
    | some value => pure (some (Value.ofTupleElement value))
    | none => lookupAttribute heap instanceValue field definition
  return (definition, value)

def readAttribute (heap : Heap) (receiver : Value) (field : String) : Except Failure Value := do
  match receiver with
  | .stockObject identity =>
    if readable field && heap.hasStockObject identity then throw (missingAttribute "object" field)
    else throw .unsupportedClass
  | .linkedInstance instanceValue =>
    let (definition, value) ← instanceAttribute heap instanceValue (Core.Text.ofString field)
    value.elim (.error (missingAttribute definition.name field)) .ok
  | _ => throw .unsupportedClass

/-- The source expression of a store precedes target evaluation. For item
targets the receiver precedes the key, including for deletion. -/
inductive Mutation (operand : Type) where
  | storeAttribute (receiver : operand) (field : String) (source : operand)
  | replaceDictionary (receiver source : operand)
  | deleteDictionary (receiver : operand)
  | storeItem (receiver key source : operand)
  | deleteItem (receiver key : operand)

abbrev DictionaryUpdate := Core.Module.Dictionary.Object × List Core.Module.Dictionary.Entry

/-- Update an allocated cell, optionally installing one new dictionary at
the current frontier. Both parts of materialization settle together. -/
structure HeapUpdate where
  cell : CellId
  value : Value
  append : Option Value := none

def DictionaryUpdate.heapUpdate (update : DictionaryUpdate) : HeapUpdate :=
  ⟨⟨update.1.address⟩, .dictionaryData update.2, none⟩

def materializeDictionary (heap : Heap) (instanceValue : LinkedInstance)
    (entries : List Core.Module.Dictionary.Entry) : Core.Module.Dictionary.Object × HeapUpdate :=
  let object : Core.Module.Dictionary.Object := ⟨heap.next⟩
  (object, ⟨instanceValue.identity, .linkedInstanceData instanceValue (some object),
    some (.dictionaryData entries)⟩)

def storeAttribute (heap : Heap) (receiver : Value) (field : String)
    (source : Value) : Except Failure HeapUpdate := do
  if reserved field then throw .unsupportedClass
  match receiver with
  | .stockObject _ => throw (receiver.rejectStockAttributeStore heap field)
  | .linkedInstance instanceValue =>
    let (_, dictionary, entries) ← instanceParts heap instanceValue
    let some value := source.tupleElement? | throw .unsupportedDictionaryOperand
    let updated := Core.Module.Dictionary.insert (attributeKey field, value) entries
    return dictionary.elim (materializeDictionary heap instanceValue updated).2
      (fun object => DictionaryUpdate.heapUpdate (object, updated))
  | _ => throw .unsupportedClass

def missingDictionaryMutation (name : String) : Failure :=
  .defined (.raisedInstance (.message .attributeError
    (Core.Text.ofString s!"'{name}' object has no attribute '__dict__' and no __dict__ for setting new attributes")))

def immutableDictionary (name : String) : Failure :=
  .defined (typeError s!"cannot set '__dict__' attribute of immutable type '{name}'")

def rejectDictionaryMutation (heap : Heap) : Value → Failure
  | .linkedClass definition =>
    if Heap.liveClass heap definition then
      .defined (.raisedInstance (.message .attributeError
        (Core.Text.ofString "attribute '__dict__' of 'type' objects is not writable")))
    else .unsupportedClass
  | .stockObjectClass => immutableDictionary "object"
  | .stockTypeClass => immutableDictionary "type"
  | .exceptionClass kind => immutableDictionary (exceptionTypeName kind)
  | .stockObject identity =>
    if heap.hasStockObject identity then missingDictionaryMutation "object" else .unsupportedClass
  | .dictionary object =>
    if (heap.dictionaryEntries? object).isSome then missingDictionaryMutation "dict" else .unsupportedClass
  | value@(.int _) | value@(.bool _) | value@(.float64 _) | value@(.text _)
  | value@(.none) | value@(.tuple _) | value@(.tupleObject _) =>
    ((valueTypeName heap value).map missingDictionaryMutation).getD .unsupportedClass
  | _ => .unsupportedClass

/-- Validate the descriptor receiver before checking the replacement value.
The handle is installed verbatim. Deletion leaves only the stable witness. -/
def changeDictionary (heap : Heap) (receiver : Value) (source : Option Value) :
    Except Failure HeapUpdate := do
  let .linkedInstance instanceValue := receiver | throw (rejectDictionaryMutation heap receiver)
  let _ ← instanceParts heap instanceValue
  let dictionary ← match source with
    | none => pure none
    | some (.dictionary object) =>
      if (heap.dictionaryEntries? object).isSome then pure (some object)
      else throw .unsupportedDictionaryOperand
    | some value => do
      let some name := valueTypeName heap value | throw .unsupportedDictionaryOperand
      let typeName := String.fromUTF8Lossy (name.toUTF8.extract 0 200)
      throw (.defined (typeError s!"__dict__ must be set to a dictionary, not a '{typeName}'"))
  return ⟨instanceValue.identity, .linkedInstanceData instanceValue dictionary, none⟩

def itemTarget (heap : Heap) (receiver key : Value) :
    Except Failure (Core.Module.Dictionary.Object × List Core.Module.Dictionary.Entry × Core.Module.Dictionary.Atom) := do
  let .dictionary dictionary := receiver | throw .unsupportedDictionaryOperand
  let some entries := heap.dictionaryEntries? dictionary | throw .unsupportedDictionaryOperand
  let some atom := key.tupleElement? | throw .unsupportedDictionaryOperand
  return (dictionary, entries, atom)

def storeItem (heap : Heap) (receiver key source : Value) : Except Failure DictionaryUpdate := do
  let (dictionary, entries, atom) ← itemTarget heap receiver key
  let some value := source.tupleElement? | throw .unsupportedDictionaryOperand
  return (dictionary, Core.Module.Dictionary.insert (atom, value) entries)

def deleteItem (heap : Heap) (receiver key : Value) : Except Failure DictionaryUpdate := do
  let (dictionary, entries, atom) ← itemTarget heap receiver key
  let some remaining := Core.Module.Dictionary.erase entries atom | throw (.defined (.missingDictionaryKey atom))
  return (dictionary, remaining)

end Silmaril.Languages.Python.Core.Closure.Class

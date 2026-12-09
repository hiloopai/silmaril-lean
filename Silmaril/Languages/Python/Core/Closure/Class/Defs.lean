module

public import Silmaril.Languages.Python.Core.Closure.Defs
public import Silmaril.Languages.Python.Core.Closure.FunctionAttributes.Defs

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

inductive BasePart (operand : Type) where
  | single (value : operand)
  | starred (value : operand)
  | tupleDisplay (items : List operand)

def BasePart.mapM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) : BasePart α → m (BasePart β)
  | .single value => .single <$> f value
  | .starred value => .starred <$> f value
  | .tupleDisplay items => .tupleDisplay <$> items.mapM f

structure HookStep (layout : Layout) where
  kind : HookKind
  ref : CodeRef
  keywordCollector : Option String
  after : Assignments layout
  keywordFormals : List String := []
  intSubclass : Bool := false
  metaclass : Bool := true

structure Plan (layout : Layout) (operand : Type) where
  name : String
  bases : List (BasePart operand)
  assignments : Assignments layout
  method : Option (Method layout × Assignments layout) := none
  metaclass : Option operand := none
  /-- The formal bound to the keyword dict when a retained `__prepare__`
  is eventually supported by a hook call adapter. Not a positional input. -/
  prepareKeywords : Option String := none
  hooks : List (HookStep layout) := []

/-- A method-free local class with at most one header operand. An expanded
tuple is checked separately by the protected local builder. -/
structure FixedPlan (layout : Layout) (operand : Type) where
  name : String
  base : Option operand
  assignments : Assignments layout
  expandBase : Bool := false

def FixedPlan.parts {layout : Layout} {operand : Type} (plan : FixedPlan layout operand) :
    List (BasePart operand) :=
  plan.base.toList.map fun value => if plan.expandBase then .starred value else .single value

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

abbrev Heap.liveClassDefinition := Closure.Heap.liveClassDefinition

def Heap.liveClass (heap : Heap) (definition : LinkedClass) : Bool :=
  (Heap.liveClassDefinition heap definition).isSome

/-- Keep original field order, appending post-publication keys only on
first insertion. The stable creation fields are not overwritten. -/
def scalarFields (live : LinkedClass) : Fields :=
  (live.flatWrites?.getD []).foldl (fun fields (name, value) => bindField fields name value) live.attributes

def ownedField (live : LinkedClass) (field : String) : Option Core.Module.TupleDispatch.Element :=
  ((live.copiedNamespace.bind fun copy => copy.ownedWrites.lookup field).orElse fun _ =>
    (scalarFields live).lookup field)

def typeError (message : String) : RuntimeError :=
  .raisedInstance (.message .typeError (Core.Text.ofString message))

def metaclassConflict : Failure := .defined (typeError
  ("metaclass conflict: the metaclass of a derived class must be a " ++
    "(non-strict) subclass of the metaclasses of all its bases"))

inductive Base where
  | object
  | linked (identity : CellId)
  | rejects (error : RuntimeError)

/-- Scalar non-type bases in this profile select a stock metaclass whose
three-argument call fails after the body. Other metaclasses are outside it. -/
def selectBase (heap : Heap) : Option Value → Except Failure Base
  | none | some .stockObjectClass => .ok .object
  | some (.linkedClass definition) =>
    if definition.hierarchy.isNone && definition.metaclass.isNone && definition.hooks.isEmpty &&
        definition.suiteNamespace.isNone && Heap.liveClass heap definition then
      .ok (.linked definition.identity)
    else .error .unsupportedClass
  | some .none => .ok (.rejects (typeError "NoneType takes no arguments"))
  | some (.int _) => .ok (.rejects (typeError "int expected at most 2 arguments, got 3"))
  | some (.bool _) => .ok (.rejects (typeError "bool expected at most 1 argument, got 3"))
  | some (.stockObject identity) =>
    if heap.hasStockObject identity then .ok (.rejects (typeError "object() takes no arguments"))
    else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- The implicit module read precedes the assignments in a fresh private
namespace. A body failure prevents the later stock construction. -/
def runPlainBody {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (assignments : Assignments layout) : Except Failure (Core.Text × Fields) := do
  let some value := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := value | throw .unsupportedClass
  return (moduleName, ← runBody globals heap frame assignments)

/-- Evaluate the checked body before the metaclass call can publish a class. -/
def build {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (base : Option Value) (assignments : Assignments layout)
    (method : Option (Method layout × Assignments layout) := none) : Except Failure LinkedClass := do
  let selected ← selectBase heap base
  let (moduleName, fields) ← runPlainBody globals heap frame assignments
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
  | .object => return ⟨⟨heap.next⟩, name, moduleName, none, fields, method, none, none, none, [], none, none⟩
  | .linked identity => return ⟨⟨heap.next⟩, name, moduleName, some identity, fields, method, none, none, none, [], none, none⟩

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

/-- The exact stock classes used by the linked descriptor path. No inherited
slots or class/metaclass hooks are consulted by this bounded selection. -/
def flatStock (definition : LinkedClass) : Bool :=
  definition.base.isNone && definition.hierarchy.isNone && definition.metaclass.isNone &&
    definition.prepareKeywords.isNone && definition.hooks.isEmpty && definition.copiedNamespace.isNone

/-- The successful alias case of default Python instance equality. A
same-handle test alone is insufficient: a user equality override may return
false or raise even for the same object. Distinct instances remain outside
this helper profile, which does not build their assertion payload. -/
def assertEqualInstanceAlias (heap : Heap) (left right : LinkedInstance) : Except Failure Value := do
  unless left == right do throw .unsupportedEqualityOperands
  let (owner, _, _) ← (instanceParts heap left).mapError fun _ => .unsupportedEqualityOperands
  let some writes := owner.flatWrites? | throw .unsupportedEqualityOperands
  unless flatStock owner && owner.method.isNone &&
      (owner.attributes ++ writes).all (fun field => !reserved field.1) do
    throw .unsupportedEqualityOperands
  return .none

/-- Native equality dispatch for the checked linked-instance alias case;
all other operands keep the existing typed helper semantics. -/
def invokeAssertEqual (heap : Heap) (arguments : List Value) : Except Failure Value :=
  match arguments with
  | [.linkedInstance left, .linkedInstance right] => assertEqualInstanceAlias heap left right
  | _ => Core.Closure.invokeAssertEqual heap arguments

def checkedParent (heap : Heap) (definition : LinkedClass) (base : CellId) : Except Failure LinkedClass := do
  let some (some (.linkedClass parent)) := heap.lookup base | throw .unsupportedClass
  unless parent.identity = base && base.address < definition.identity.address do
    throw .unsupportedClass
  return parent

/-- The exact class-attribute operand represents the stock descriptor, not
an ordinary namespace field shadowing it. Check the reached base chain too. -/
def stockClassAttribute (heap : Heap) : Nat → LinkedClass → Bool
  | 0, _ => false
  | fuel + 1, definition =>
    definition.hierarchy.isNone && definition.metaclass.isNone && definition.hooks.isEmpty &&
    (ownedField definition "__class__").isNone &&
    match definition.base with
    | none => true
    | some base => match checkedParent heap definition base with
      | .error _ => false
      | .ok parent => stockClassAttribute heap fuel parent

def readStockClass (heap : Heap) : Value → Except Failure Value
  | .int _ => .ok (.stockBuiltin .int)
  | .float64 _ => .ok (.stockBuiltin .float)
  | .linkedInstance instanceValue => do
    let (definition, _, _) ← instanceParts heap instanceValue
    unless stockClassAttribute heap heap.next definition do throw .unsupportedStockClassReceiver
    return .linkedClass definition
  | value => value.readStockClass heap

inductive ExactClassKey where
  | object | int | float | cell | linked (identity : CellId)
  deriving DecidableEq

def exactClassKey? (heap : Heap) : Value → Option ExactClassKey
  | .stockObjectClass => some .object
  | .stockBuiltin .int => some .int
  | .stockBuiltin .float => some .float
  | .stockBuiltin .cellType => some .cell
  | .linkedClass cls =>
    if cls.metaclass.isNone && Heap.liveClass heap cls then some (.linked cls.identity) else none
  | _ => none

/-- Identity of two already evaluated class objects. An instance does not
stand for its class, and an out-of-profile pair does not produce `false`. -/
def exactClassValueIs (heap : Heap) (left right : Value) : Except Failure Value := do
  let some lhs := exactClassKey? heap left | throw .unsupportedStockClassReceiver
  let some rhs := exactClassKey? heap right | throw .unsupportedStockClassReceiver
  return .bool (lhs == rhs)

inductive ExactIdentityKey where
  | class_ (key : ExactClassKey)
  | instance_ (identity : CellId)
  deriving DecidableEq

/-- The checked named identity operands recognize live object identities.
An instance is neither its class nor a structural copy of another instance. -/
def exactIdentityKey? (heap : Heap) : Value → Option ExactIdentityKey
  | .linkedInstance instanceValue =>
    if (instanceParts heap instanceValue).isOk then some (.instance_ instanceValue.identity) else none
  | value => (exactClassKey? heap value).map .class_

def exactIdentityIs (heap : Heap) (left right : Value) : Except Failure Value := do
  let some lhs := exactIdentityKey? heap left | throw .unsupportedStockClassReceiver
  let some rhs := exactIdentityKey? heap right | throw .unsupportedStockClassReceiver
  return .bool (lhs == rhs)

/-- Read the checked class before requesting the RHS. Compare exact class
keys, not numeric equality, descriptors, or a metaclass's comparison slot. -/
def exactClassIs (heap : Heap) (receiver : Value) (expected : Unit → Except Failure Value) : Except Failure Value := do
  let value ← readStockClass heap receiver
  let some lhs := exactClassKey? heap value | throw .unsupportedStockClassReceiver
  let target ← expected ()
  let some rhs := exactClassKey? heap target | throw .unsupportedStockClassReceiver
  return .bool (lhs == rhs)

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

/-- Check the complete legacy base chain before using it as input to C3.
Plain object-shaped heap classes have the `object` solid layout root. -/
def plainAncestry (heap : Heap) : Nat → LinkedClass → Except Failure (List ClassIdentity)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition => do
    unless definition.hierarchy.isNone && definition.method.isNone && definition.metaclass.isNone &&
        definition.hooks.isEmpty && definition.suiteNamespace.isNone &&
        definition.attributes.all (fun (name, _) => !reserved name) do throw .unsupportedClass
    let tail ← match definition.base with
      | none => pure [.object]
      | some parent => (checkedParent heap definition parent).bind (plainAncestry heap fuel)
    return .linked definition.identity :: tail

/-- The admitted base identities all have the exact stock `type` metaclass.
Their solid layouts are the object root, or the two incomparable native
roots for `int` and `list`. Python-defined object-shaped classes do not
change that root; class hooks, slots, and other type layouts are excluded. -/
structure BaseInfo where
  identity : ClassIdentity
  solid : ClassIdentity
  mro : List ClassIdentity

def plainBase (heap : Heap) : Value → Except Failure BaseInfo
  | .stockObjectClass => .ok ⟨.object, .object, [.object]⟩
  | .stockBuiltin .int => .ok ⟨.int, .int, [.int, .object]⟩
  | .stockListClass => .ok ⟨.list, .list, [.list, .object]⟩
  | .linkedClass definition => do
    unless Heap.liveClass heap definition do throw .unsupportedClass
    return ⟨.linked definition.identity, .object, ← plainAncestry heap heap.next definition⟩
  | _ => .error .unsupportedClass

/-- Compare two eligible bases by the subtype relation on their solid roots.
The first base wins a tie; an incomparable pair has the stock layout error. -/
def chooseBySolidBase {α : Type} (left right : α) (leftSubRight rightSubLeft : Bool) : Except Failure α :=
  if leftSubRight then .ok left
  else if rightSubLeft then .ok right
  else .error (.defined (typeError "multiple bases have instance lay-out conflict"))

def bestBase (left right : BaseInfo) : Except Failure BaseInfo :=
  chooseBySolidBase left right (left.solid == right.solid || right.solid == .object) (left.solid == .object)

/-- Exact, ready, base-eligible native types with the stock `type` metaclass
and no MRO-entry replacement. Each is its own solid root in CPython 3.13.5;
neither root is a subtype of the other. No heap class inherits this witness. -/
inductive FixedNativeSolid where
  | int | float
  deriving DecidableEq

def fixedNativeSolid? : Value → Option FixedNativeSolid
  | .stockBuiltin .int => some .int
  | .stockBuiltin .float => some .float
  | _ => none

/-- Exact ready CPython 3.13.5 types with stock metaclass `type`, no
MRO-entry replacement, and no `Py_TPFLAGS_BASETYPE`. No heap class can
supply this witness by copying a name or other metadata. -/
inductive FixedNativeIneligible where
  | generator
  | builtinFunction
  | traceback | code | frame | method | slice | cell

def fixedNativeIneligible? : Value → Option FixedNativeIneligible
  | .stockBuiltin .generatorType => some .generator
  | .stockBuiltin .builtinFunctionType => some .builtinFunction
  | .stockBuiltin .tracebackType => some .traceback
  | .stockBuiltin .codeType => some .code
  | .stockBuiltin .frameType => some .frame
  | .stockBuiltin .methodType => some .method
  | .stockBuiltin .slice => some .slice
  | .stockBuiltin .cellType => some .cell
  | _ => none

def FixedNativeIneligible.typeName : FixedNativeIneligible → String
  | .generator => "generator"
  | .builtinFunction => "builtin_function_or_method"
  | .traceback => "traceback"
  | .code => "code"
  | .frame => "frame"
  | .method => "method"
  | .slice => "slice"
  | .cell => "cell"

/-- Build a protected local class from its already expanded bases. With a
certified ineligible singleton, the stock namespace and body precede the
`best_base` eligibility check. With two eligible native bases the body
precedes the layout check. Neither failure route runs MRO or allocates. -/
def buildFixed {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (bases : List Value) (assignments : Assignments layout) : Except Failure LinkedClass :=
  match bases with
  | [] => build globals heap frame name none assignments
  | [base] => do
    if let some exact := fixedNativeIneligible? base then
      let _ ← runPlainBody globals heap frame assignments
      throw (.defined (typeError s!"type '{exact.typeName}' is not an acceptable base type"))
    else build globals heap frame name (some base) assignments
  | [first, second] => do
    let some left := fixedNativeSolid? first | throw .unsupportedClass
    let some right := fixedNativeSolid? second | throw .unsupportedClass
    let _ ← runPlainBody globals heap frame assignments
    let _ ← chooseBySolidBase left right (decide (left = right)) (decide (right = left))
    throw .unsupportedClass
  | _ => .error .unsupportedClass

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
  | .type => .ok "type"
  | .int => .ok "int"
  | .list => .ok "list"
  | .str => .ok "str"
  | .linked id => do
    let some (some (.linkedClass definition)) := heap.lookup id | throw .unsupportedClass
    return definition.name

def firstDuplicate : List ClassIdentity → Option ClassIdentity
  | [] => none
  | head :: tail => if tail.contains head then some head else firstDuplicate tail

/-- Check identities before merging the ordered direct vector and parent MROs. -/
def settleMro (heap : Heap) (best first : BaseInfo) (rest : List BaseInfo) :
    Except Failure (ClassHierarchy × ClassIdentity) := do
  let direct := (first :: rest).map BaseInfo.identity
  if let some repeated := firstDuplicate direct then
    let duplicate ← identityName heap repeated
    throw (.defined (typeError s!"duplicate base class {duplicate}"))
  let inputs := (first :: rest).map BaseInfo.mro ++ [direct]
  match mergeMro (inputs.foldl (fun size row => size + row.length) 0) inputs with
  | .ok mro => return (⟨direct, best.identity, mro⟩, best.solid)
  | .error blocked =>
    let names ← blocked.mapM (identityName heap)
    let message := "Cannot create a consistent method resolution order (MRO) for bases " ++ String.intercalate ", " names
    if names.isEmpty || message.toUTF8.size >= 1000 then throw .unsupportedClass
    else throw (.defined (typeError message))

/-- Stock `type` settlement selects the best layout before merging the MRO. -/
def settleHierarchy (heap : Heap) (first : BaseInfo) (rest : List BaseInfo) :
    Except Failure (ClassHierarchy × ClassIdentity) := do
  let best ← rest.foldlM bestBase first
  settleMro heap best first rest

def recheckPlainBase (heap : Heap) (child : LinkedClass) : ClassIdentity → Except Failure BaseInfo
  | .object => plainBase heap .stockObjectClass
  | .type => .error .unsupportedClass
  | .int => plainBase heap (.stockBuiltin .int)
  | .list => plainBase heap .stockListClass
  | .str => .error .unsupportedClass
  | .linked id => do
    let parent ← checkedParent heap child id
    plainBase heap (.linkedClass parent)

/-- Reuse a live pair only if its direct bases are plain and the stored
layout and MRO agree with fresh settlement. This is one bounded layer of
multi-base ancestry, not recursive reuse of arbitrary graphs. -/
def vectorBase (heap : Heap) (value : Value) : Except Failure BaseInfo := do
  let .linkedClass definition := value | plainBase heap value
  let some stored := definition.hierarchy | plainBase heap value
  unless Heap.liveClass heap definition && definition.base.isNone && definition.method.isNone &&
      definition.hooks.isEmpty &&
      definition.metaclass.isNone && definition.attributes.all (fun (name, _) => !reserved name) do throw .unsupportedClass
  let [first, second] := stored.bases | throw .unsupportedClass
  let left ← recheckPlainBase heap definition first
  let right ← recheckPlainBase heap definition second
  let (checked, solid) ← (settleHierarchy heap left [right]).mapError fun _ => .unsupportedClass
  unless checked = stored do throw .unsupportedClass
  return ⟨.linked definition.identity, solid, .linked definition.identity :: stored.mro⟩

/-- These exact scalar instances have no `__mro_entries__`; their classes
are incomparable with `type` in metaclass selection. No arbitrary non-type
base or mixed scalar-only metaclass invocation is modeled here. -/
def scalarBaseInstance : Value → Bool
  | .int _ | .bool _ | .float64 _ | .none => true
  | _ => false

def selectVector (heap : Heap) (bases : List Value) (explicitType : Bool := false) :
    Except Failure (List BaseInfo) := do
  let selected ← bases.mapM fun base =>
    if scalarBaseInstance base then pure none else (vectorBase heap base).map some
  let types := selected.filterMap id
  if types.length == bases.length then return types
  else if types.isEmpty && !explicitType then throw .unsupportedClass
  else throw metaclassConflict

def buildVector {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (bases : List Value) (assignments : Assignments layout) : Except Failure LinkedClass := do
  let first :: rest ← selectVector heap bases | throw .unsupportedClass
  let some value := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := value | throw .unsupportedClass
  let fields ← runBody globals heap frame assignments
  let (hierarchy, _) ← settleHierarchy heap first rest
  return ⟨⟨heap.next⟩, name, moduleName, none, fields, none, some hierarchy, none, none, [], none, none⟩

def typeBase : BaseInfo := ⟨.type, .type, [.type, .object]⟩

def typeHierarchy : ClassHierarchy := ⟨[.type], .type, [.type, .object]⟩

/-- An exact stock `type` subclass with no executable or custom namespace
members inherits stock prepare, new, init and call unchanged. -/
def passiveMetaclass (heap : Heap) (cls : LinkedClass) : Bool :=
  Heap.liveClass heap cls && cls.base.isNone && cls.method.isNone && cls.metaclass.isNone &&
    cls.prepareKeywords.isNone && cls.hooks.isEmpty && cls.attributes.isEmpty && cls.hierarchy == some typeHierarchy

/-- An explicitly selected stock `type.__new__` can use this subtype
without dispatching its own allocation or initialization hooks. Scalar
attributes are excluded here, notably any `mro` override. -/
def directTypeNewSubtype (heap : Heap) (cls : LinkedClass) : Bool :=
  Heap.liveClass heap cls && cls.base.isNone && cls.metaclass.isNone && cls.attributes.isEmpty &&
    cls.method.all (fun method => method.1 == "__prepare__") && cls.hierarchy == some typeHierarchy

/-- Observing the actual metaclass does not authorize using its slots. -/
def actualMetaclassAt (heap : Heap) (cls : LinkedClass) (id : CellId) : Except Failure LinkedClass := do
  let selected ← checkedParent heap cls id
  unless directTypeNewSubtype heap selected do throw .unsupportedClass
  return selected

def metaclassAt (heap : Heap) (cls : LinkedClass) (id : CellId) : Except Failure LinkedClass := do
  let selected ← checkedParent heap cls id
  unless passiveMetaclass heap selected do throw .unsupportedClass
  return selected

def requestedMetaclass (heap : Heap) : Option Value → Except Failure (Option CellId)
  | none | some .stockTypeClass => .ok none
  | some (.linkedClass cls) =>
    if passiveMetaclass heap cls then .ok (some cls.identity) else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- Check one object-layout lineage with no user-defined hooks. For stock
`type` delegation, recompute the stored single-base layout and MRO and
validate every earlier metaclass link before using it in selection. -/
def delegatingBase (heap : Heap) : Nat → Value → Except Failure (BaseInfo × Option CellId)
  | 0, _ => .error .unsupportedClass
  | _ + 1, .stockTypeClass => .ok (typeBase, none)
  | _ + 1, .stockObjectClass => .ok (⟨.object, .object, [.object]⟩, none)
  | fuel + 1, .linkedClass cls => do
    match cls.metaclass with
    | none => return (← plainBase heap (.linkedClass cls), none)
    | some id =>
      let _ ← metaclassAt heap cls id
      unless Heap.liveClass heap cls && cls.base.isNone && cls.method.isNone && cls.hooks.isEmpty &&
          cls.attributes.all (fun (key, _) => !reserved key) do throw .unsupportedClass
      let some stored := cls.hierarchy | throw .unsupportedClass
      let [root] := stored.bases | throw .unsupportedClass
      let parent ← match root with
        | .object => pure Value.stockObjectClass
        | .linked parent => (checkedParent heap cls parent).map Value.linkedClass
        | _ => throw .unsupportedClass
      let (base, inherited) ← delegatingBase heap fuel parent
      unless base.solid == .object && (inherited.isNone || inherited == some id) do throw .unsupportedClass
      let (checked, _) ← (settleHierarchy heap base []).mapError fun _ => .unsupportedClass
      unless checked == stored do throw .unsupportedClass
      return (⟨.linked cls.identity, .object, .linked cls.identity :: stored.mro⟩, some id)
  | _, _ => .error .unsupportedClass

/-- The admitted metaclasses are stock `type` and unrelated direct children.
Stock `type` loses to a child in either ordering. -/
def chooseMetaclass (requested inherited : Option CellId) : Except Failure (Option CellId) :=
  match requested, inherited with
  | none, winner | winner, none => .ok winner
  | some left, some right =>
    if left == right then .ok (some left)
    else .error metaclassConflict

def buildDelegating {layout : Layout} {α : Type} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (plan : Plan layout α) (base : Value)
    (explicit : Option Value) : Except Failure LinkedClass := do
  unless plan.assignments.all (fun (name, _) => !reserved name) do throw .unsupportedClass
  let requested ← requestedMetaclass heap explicit
  let (base, inherited) ← delegatingBase heap (heap.next + 1) base
  let winner ← chooseMetaclass requested inherited
  match plan.method with
  | none =>
    unless plan.prepareKeywords.isNone && (base.solid != .type || (winner.isNone && plan.assignments.isEmpty)) do
      throw .unsupportedClass
  | some (method, after) =>
    unless base.identity == .type && winner.isNone && method.name == "__prepare__" &&
        method.ref.layout.captures == 0 && after.all (fun (name, _) => !reserved name) do
      throw .unsupportedClass
  let some moduleValue := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := moduleValue | throw .unsupportedClass
  let before ← runBody globals heap frame plan.assignments
  let (fields, method) ← match plan.method with
    | none => pure (before, none)
    | some (checked, after) => do
      let method := some (checked.name, frame.closure checked.ref checked.captures)
      let fields ← runBody globals heap frame after before method
      pure (fields, method)
  let (hierarchy, _) ← settleHierarchy heap base []
  match base.identity, winner with
  | .object, none => return ⟨⟨heap.next⟩, plan.name, moduleName, none, fields, none, none, none, none, [], none, none⟩
  | .linked id, none => return ⟨⟨heap.next⟩, plan.name, moduleName, some id, fields, none, none, none, none, [], none, none⟩
  | _, _ => return ⟨⟨heap.next⟩, plan.name, moduleName, none, fields, method, some hierarchy, winner,
      plan.prepareKeywords, [], none, none⟩

/-- Materialize the raw function at its definition point. Scalar statements
between definitions use the same reached class fields, and cannot read or
replace a reserved hook. No body is called and no namespace can escape. -/
def retainHooks {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout) :
    List (HookStep layout) → Fields → Except Failure (Fields × List (HookKind × RetainedFunction))
  | [], fields => .ok (fields, [])
  | hook :: rest, fields => do
    unless hook.after.all (fun (name, _) => !reserved name) do throw .unsupportedClass
    if empty : hook.ref.layout.captures = 0 then
      let fn := frame.closure hook.ref (fun i => Fin.elim0 (empty ▸ i))
      let after ← runBody globals heap frame hook.after fields
      let (final, tail) ← retainHooks globals heap frame rest after
      return (final, (hook.kind, ⟨fn, hook.keywordCollector, hook.keywordFormals⟩) :: tail)
    else throw .unsupportedClass

def installHook (owner : CellId) : HookKind × RetainedFunction → HookBinding
  | (.prepare, fn) => .prepare fn
  | (.allocate, fn) => .staticNew ⟨owner, fn⟩
  | (.initialize, fn) => .initialize fn

/-- Stock type construction replaces raw `__new__` with the owner's
staticmethod wrapper after the body. The other bindings remain ordinary. -/
def buildHooks {layout : Layout} {α : Type} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (plan : Plan layout α) (intSubclass : Bool := false) : Except Failure LinkedClass := do
  unless plan.method.isNone && plan.prepareKeywords.isNone &&
      decide ((plan.hooks.map HookStep.kind).Nodup) &&
      plan.assignments.all (fun (name, _) => !reserved name) do throw .unsupportedClass
  let some moduleValue := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := moduleValue | throw .unsupportedClass
  let before ← runBody globals heap frame plan.assignments
  let (fields, raw) ← retainHooks globals heap frame plan.hooks before
  let owner : CellId := ⟨heap.next⟩
  let installed := raw.map (installHook owner)
  let base : BaseInfo := if intSubclass then ⟨.int, .int, [.int, .object]⟩ else typeBase
  let (hierarchy, _) ← settleHierarchy heap base []
  return ⟨owner, plan.name, moduleName, none, fields, none, some hierarchy, none, none, installed, none, none⟩

def needsMetaclassSelection : Value → Bool
  | .stockTypeClass => true
  | .linkedClass cls => cls.metaclass.isSome
  | _ => false

/-- Build the passive native layout only after the base expression has
resolved to the exact stock `str` class. The class body is the ordinary
checked scalar body; there are no user allocation or descriptor hooks. -/
def buildEmptyStr {layout : Layout} {α : Type} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (plan : Plan layout α) : Except Failure LinkedClass := do
  unless plan.method.isNone && plan.hooks.isEmpty && plan.prepareKeywords.isNone &&
      plan.assignments.all (fun (key, _) => !reserved key) do
    throw .unsupportedClass
  let cls ← build globals heap frame plan.name none plan.assignments none
  return { cls with hierarchy := some emptyStrHierarchy }

def buildFromBases {layout : Layout} {α : Type} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (plan : Plan layout α) (bases : List Value)
    (explicit : Option Value := none) : Except Failure LinkedClass :=
  if !plan.hooks.isEmpty then
    match bases, explicit with
    | [.stockTypeClass], none =>
      if plan.hooks.all (·.metaclass) then buildHooks globals heap frame plan else .error .unsupportedClass
    | [.stockBuiltin .int], none =>
      let kinds := plan.hooks.map HookStep.kind
      if plan.hooks.all (fun hook => hook.intSubclass && hook.keywordCollector.isNone) &&
          kinds.length == 2 && kinds.contains .allocate && kinds.contains .initialize then
        buildHooks globals heap frame plan true
      else .error .unsupportedClass
    | _, _ => .error .unsupportedClass
  else if explicit.isSome || bases.any needsMetaclassSelection || plan.method.any (fun (method, _) =>
      method.name == "__prepare__") || plan.prepareKeywords.isSome then
    match bases with
    | [] => buildDelegating globals heap frame plan .stockObjectClass explicit
    | [single] => buildDelegating globals heap frame plan single explicit
    | _ => .error .unsupportedClass
  else match bases with
  | [] => build globals heap frame plan.name none plan.assignments plan.method
  | [.stockStrClass] => buildEmptyStr globals heap frame plan
  | [only] => build globals heap frame plan.name (some only) plan.assignments plan.method
  | [_, _] | [_, _, _] =>
    if plan.method.isNone then buildVector globals heap frame plan.name bases plan.assignments
    else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- Settle an exact stock three-argument `type` request. No class body
runs, and an empty base vector implies `object`. Successful publication
requires explicit text `__module__` metadata: inferring it would require a
module-only lookup distinct from the executor's globals/builtins lookup. -/
def settleStockType (heap : Heap) (name : Core.Text) (bases : List Value) :
    Except Failure (String × ClassHierarchy) := do
  unless bases.length ≤ 3 do throw .unsupportedClass
  let first :: rest ← selectVector heap (if bases.isEmpty then [.stockObjectClass] else bases) true
    | throw .unsupportedClass
  -- best_base precedes type_new_set_name, which precedes duplicate checks and C3.
  let best ← rest.foldlM bestBase first
  let some utf8 := name.utf8Bytes? | throw .unsupportedClass
  if name.points.contains 0 then
    throw (.defined (.raisedInstance (.message .valueError
      (Core.Text.ofString "type name must not contain null characters"))))
  let (hierarchy, _) ← settleMro heap best first rest
  return (String.fromUTF8Lossy ⟨utf8.toArray⟩, hierarchy)

def buildStockType (heap : Heap) (name : Core.Text) (bases : List Value)
    (moduleName : Option Core.Text) : Except Failure LinkedClass := do
  let (name, hierarchy) ← settleStockType heap name bases
  let some moduleName := moduleName | throw .unsupportedClass
  return ⟨⟨heap.next⟩, name, moduleName, none, [], none, some hierarchy, none, none, [], none, none⟩

/-- Copy the checked scalar namespace into the result; the original dictionary
is not mutated or installed as the class dictionary. Existing C3 is used
only with its validated stock-metaclass bases, so there is no different
winning metaclass to delegate to or custom `__init_subclass__` to invoke. -/
def buildExplicitTypeNew (heap : Heap) (name : Core.Text) (bases : List Value)
    (metaclass : Option CellId) (moduleName : Core.Text) (fields : Fields) : Except Failure LinkedClass := do
  unless !bases.any scalarBaseInstance && fields.all (fun (key, _) => !reserved key) do throw .unsupportedClass
  let (name, hierarchy) ← settleStockType heap name bases
  return ⟨⟨heap.next⟩, name, moduleName, none, fields, none, some hierarchy, metaclass, none, [], none, none⟩

/-- Legacy instance and method operations cannot treat a base vector as a
single-inheritance record. -/
def lookupMember {α : Type} (heap : Heap) (select : LinkedClass → Option α) :
    Nat → LinkedClass → Except Failure (Option α)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition =>
    if definition.hierarchy.isSome || !definition.hooks.isEmpty then .error .unsupportedClass else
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
    if definition.hierarchy.isSome || !definition.hooks.isEmpty then .error .unsupportedClass else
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
  | classIdentity (receiver expected : String) (metaclass : Bool)
  | equalField (receiver field : String) (expected : Core.Module.TupleDispatch.Element)
  | noneField (receiver field : String)
  | lineage (receiver : String) (mro : Bool) (expected : List String)

def readObservedClass (globals : String → Option Value) (heap : Heap) (name : String) : Except Failure LinkedClass := do
  let some value := heap.lookupGlobal globals name | throw (.defined (.nameError name))
  let .linkedClass definition := value | throw .unsupportedClass
  if Heap.liveClass heap definition then return definition else throw .unsupportedClass

/-- The bounded writable profile has no user base, stock native layout,
class methods, metaclass data descriptors or custom setattr. In stock
`type` and `object` the only public non-dunder name is `mro`; keep it out
as well. We do not generalize the reasoning to user ancestors. -/
def ownedScalarName (field : String) : Bool := !reserved field && field != "mro"

def ownedClassProfile (heap : Heap) (live : LinkedClass) : Bool :=
  live.copiedNamespace.isSome && live.base.isNone && live.method.isNone && live.hooks.isEmpty &&
    live.hierarchy == some ⟨[.object], .object, [.object]⟩ &&
    live.metaclass.any fun id => (actualMetaclassAt heap live id).toOption.any (·.method.isNone)

def checkedOwnedClass (heap : Heap) (receiver : LinkedClass) : Except Failure LinkedClass :=
  match Heap.liveClassDefinition heap receiver with
  | some live => if ownedClassProfile heap live then .ok live else .error .unsupportedClass
  | none => .error .unsupportedClass

def observeMroField (heap : Heap) (definition : LinkedClass) (field : String) :
    List ClassIdentity → Except Failure (Option Core.Module.TupleDispatch.Element)
  | [] => .ok none
  | .object :: rest => observeMroField heap definition field rest
  | .linked id :: rest => do
    let cls ← checkedParent heap definition id
    if let some value := ownedField cls field then return some value
    else observeMroField heap definition field rest
  | _ => .error .unsupportedClass -- Stock native descriptor lookup is not modeled.

def observeScalarField (heap : Heap) (definition : LinkedClass) (field : String) :
    Except Failure Core.Module.TupleDispatch.Element := do
  let definition ← if definition.copiedNamespace.isSome then do
    let some live := Heap.liveClassDefinition heap definition | throw .unsupportedClass
    pure live
  else pure ((Heap.liveClassDefinition heap definition).getD definition)
  match field with
  | "__name__" => .ok (.text (Core.Text.ofString definition.name))
  | "__module__" => .ok (.text definition.moduleName)
  | "__doc__" => .ok (.scalar .none)
  | _ => do
    unless !reserved field && field != "mro" do throw .unsupportedClass
    let select (entry : LinkedClass) : Option (Except Failure Core.Module.TupleDispatch.Element) :=
      if entry.method.any (·.1 == field) || entry.blocksSuiteField (Core.Text.ofString field) then
        some (.error .unsupportedClass)
      else ((scalarFields entry).lookup field).map Except.ok
    let value ← match definition.hierarchy with
      | none => lookupMember heap select heap.next definition
      | some hierarchy =>
        if let some own := ownedField definition field then pure (some (.ok own))
        else (observeMroField heap definition field hierarchy.mro).map (Option.map Except.ok)
    if let some observed := value then observed
    else if definition.name.toUTF8.size > 100 then throw .unsupportedClass
    else throw (.defined (.raisedInstance (.message .attributeError
      (Core.Text.ofString s!"type object '{definition.name}' has no attribute '{field}'"))))

def resolveObservedIdentity (globals : String → Option Value) (heap : Heap) (name : String) :
    Except Failure ClassIdentity := do
  let some value := heap.lookupGlobal globals name | throw (.defined (.nameError name))
  match value with
  | .stockObjectClass => return .object
  | .stockTypeClass => return .type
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
  | .classIdentity receiver expected metaclass => do
    let cls ← readObservedClass globals heap receiver
    let identity ← if metaclass then
        match cls.metaclass with
        | none => pure .type
        | some id => (actualMetaclassAt heap cls id).map fun selected => .linked selected.identity
      else
        pure (cls.hierarchy.elim (cls.base.elim .object .linked) (·.bestBase))
    return .bool (identity == (← resolveObservedIdentity globals heap expected))
  | .equalField receiver field expected => do
    let definition ← readObservedClass globals heap receiver
    return .bool ((← observeScalarField heap definition field).equal expected)
  | .noneField receiver field => do
    let definition ← readObservedClass globals heap receiver
    return .bool (match ← observeScalarField heap definition field with | .scalar .none => true | _ => false)
  | .lineage receiver mro expected => do
    let definition ← readObservedClass globals heap receiver
    let identities ← match definition.hierarchy with
      | some hierarchy => pure (if mro then .linked definition.identity :: hierarchy.mro else hierarchy.bases)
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
    (definition : LinkedClass) : Except Failure (Option Value) := do
  if definition.blocksSuiteField field then throw .unsupportedClass
  lookupMember heap (fun cls =>
    match (scalarFields cls).find? (fun (name, _) => Core.Text.ofString name == field) with
    | some (_, value) => some (Value.ofTupleElement value)
    | none => (cls.method.filter (fun entry => Core.Text.ofString entry.1 == field)).map fun (_, fn) =>
        .boundMethod ⟨receiver, fn⟩)
    heap.next definition

def lookupMethod (heap : Heap) (definition : LinkedClass) (name : String) :
    Except Failure (Option Function) :=
  lookupMember heap (fun cls => (cls.method.filter (·.1 == name)).map Prod.snd) heap.next definition

/-- Only an exact direct stock-int subclass with the retained allocation/init
pair may use the bounded foreign-result call path. Never infer a native
integer layout from the stored method names alone. -/
def intAllocator? (heap : Heap) (receiver : LinkedClass) : Except Failure (Option Function) := do
  unless (receiver.hierarchy.map (·.bases)) == some [.int] && !receiver.hooks.isEmpty do return none
  let some live := Heap.liveClassDefinition heap receiver | throw .unsupportedClass
  unless live.base.isNone && live.method.isNone && live.metaclass.isNone && live.prepareKeywords.isNone &&
      live.copiedNamespace.isNone && live.hierarchy == some ⟨[.int], .int, [.int, .object]⟩ do
    throw .unsupportedClass
  let [allocate] := live.hooks.filter (·.kind == .allocate) | throw .unsupportedClass
  let .staticNew new := allocate | throw .unsupportedClass
  let [.initialize init] := live.hooks.filter (·.kind == .initialize) | throw .unsupportedClass
  unless live.hooks.length == 2 && new.owner == live.identity &&
      new.wrapped.keywordCollector.isNone && init.keywordCollector.isNone &&
      new.wrapped.function.code.layout.captures == 0 && init.function.code.layout.captures == 0 do
    throw .unsupportedClass
  return some new.wrapped.function

def initializer (heap : Heap) (definition : LinkedClass) : Except Failure (Option Function) :=
  if Heap.liveClass heap definition then
    if definition.emptyStrProfile then .ok none else lookupMethod heap definition "__init__"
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
  | .function _ | .generatorFunction _ | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .assertInHelper | .assertNotInHelper => some "function"
  | .boundMethod _ => some "method"
  | .classMethod _ => some "classmethod"
  | .classMethodAccess (.bound _) => some "method"
  | .classMethodAccess (.getter _) => some "method-wrapper"
  | .boundIteratorNext _ => some "method-wrapper"
  | .boundDictionary .. => some "builtin_function_or_method"
  | .assertRaisesHelper _ => some "function"
  | .tuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _ | .exceptionTypeTuple _ | .listPairTuple _ => some "tuple"
  | .assertionTuple actual => if heap.hasAssertionTuple actual then some "tuple" else none
  | .closureTuple identity => (heap.closureCells? identity).map (fun _ => "tuple")
  | .closureCell identity => if identity.address < heap.next then some "cell" else none
  | .closureTupleData _ => none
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
  | .rangeRef .value _ => some "range"
  | .stockObject _ => some "object"
  | .linkedClass cls =>
    if Heap.liveClass heap cls then
      match cls.metaclass with
      | none => some "type"
      | some id => (actualMetaclassAt heap cls id).toOption.map (·.name)
    else none
  | .stockObjectClass | .stockTypeClass | .stockStrClass | .stockBoolClass | .stockListClass
  | .stockDictClass | .stockSetClass | .exceptionClass _
  | .stockBuiltin .int | .stockBuiltin .float | .stockBuiltin .tuple | .stockBuiltin .super | .stockBuiltin .range
  | .stockBuiltin .bytes | .stockBuiltin .generatorType | .stockBuiltin .builtinFunctionType
  | .stockBuiltin .tracebackType | .stockBuiltin .codeType | .stockBuiltin .frameType
  | .stockBuiltin .functionType | .stockBuiltin .methodType | .stockBuiltin .slice | .stockBuiltin .classMethod
  | .stockBuiltin .cellType => some "type"
  | .linkedInstance instanceValue => (instanceParts heap instanceValue).toOption.map
      fun (definition, _, _) => definition.name
  | .exceptionInstance exception => some (exceptionTypeName exception.classify)
  | .flatListData .. | .nestedListData .. | .dictionaryData _ | .namespaceDictionaryData _ | .dictionaryViewData .. | .stockSetData _ | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ | .rangeRef .iterator _ | .rangeState .. | .liveIterator _ | .liveIteratorData _ => none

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
  if definition.blocksSuiteField field || (definition.emptyStrProfile && field == Core.Text.ofString "__call__") then
    throw .unsupportedClass
  let value ← match Core.Module.Dictionary.lookup entries (.text field) with
    | some value => pure (some (Value.ofTupleElement value))
    | none =>
      if definition.emptyStrProfile then
        match definition.attributes.find? (fun (name, _) => Core.Text.ofString name == field) with
        | some (_, scalar) => pure (some (Value.ofTupleElement scalar))
        | none => throw .unsupportedClass -- Do not hide an inherited native method.
      else lookupAttribute heap instanceValue field definition
  return (definition, value)

def readAttribute (heap : Heap) (receiver : Value) (field : String) : Except Failure Value := do
  match receiver with
  | .function fn => FunctionAttributes.read heap fn field
  | .stockObject identity =>
    if readable field && heap.hasStockObject identity then throw (missingAttribute "object" field)
    else throw .unsupportedClass
  | .linkedInstance instanceValue =>
    let (definition, value) ← instanceAttribute heap instanceValue (Core.Text.ofString field)
    value.elim (.error (missingAttribute definition.name field)) .ok
  | .linkedClass receiver =>
    unless ownedScalarName field do throw .unsupportedClass
    let live ← checkedOwnedClass heap receiver
    (observeScalarField heap live field).map Value.ofTupleElement
  | _ => throw .unsupportedClass

/-- The source expression of a store precedes target evaluation. For item
targets the receiver precedes the key, including for deletion. -/
inductive Mutation (operand : Type) where
  | storeAttribute (receiver : operand) (field : String) (source : operand)
  | replaceDictionary (receiver source : operand)
  | deleteDictionary (receiver : operand)
  | storeItem (receiver key source : operand)
  | deleteItem (receiver key : operand)
  | augmentListInt (receiver : operand) (index delta : Int)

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

/-- A saved class handle can observe only its actual live flat owner and its
checked scalar write overlay. -/
def flatFieldOwner (heap : Heap) (handle : LinkedClass) : Except Failure (LinkedClass × Fields) := do
  let some live := heap.liveClassDefinition handle | throw .unsupportedClass
  unless flatStock live && live.method.isNone do throw .unsupportedClass
  let some writes := live.flatWrites? | throw .unsupportedClass
  return (live, writes)

/-- A class actual resolves through the same checked live class and overlay
as a plain class write. In particular, no instance-valued suite or custom
metaclass can be mistaken for a plain scalar namespace. -/
def readFlatField (heap : Heap) (handle : LinkedClass) (field : String) : Except Failure Value := do
  unless ownedScalarName field do throw .unsupportedClass
  let (live, _) ← flatFieldOwner heap handle
  (observeScalarField heap live field).map Value.ofTupleElement

/-- Update one own numeric field of an exact stock class without replacing
its identity. This does not handle class suites, copied namespaces, inherited
fields, reserved fields, or custom metaclass dispatch. -/
def storeFlatField (heap : Heap) (receiver : Value) (field : String)
    (source : Value) : Except Failure HeapUpdate := do
  unless ownedScalarName field do throw .unsupportedClass
  let .linkedClass handle := receiver | throw .unsupportedClass
  let (live, writes) ← flatFieldOwner heap handle
  let value ← match source with
    | .int n => pure (.scalar (.int n))
    | .bool b => pure (.scalar (.bool b))
    | _ => throw .unsupportedClass
  unless (bindField (scalarFields live) field value).length ≤ 32 do throw .unsupportedClass
  let updated := (bindField writes field value).map fun (key, atom) => (key, SuiteField.ownScalarWrite atom)
  return ⟨live.identity, .linkedClass { live with suiteNamespace := some updated }, none⟩

def storeOwnedAttribute (heap : Heap) (receiver : LinkedClass) (field : String)
    (source : Value) : Except Failure HeapUpdate :=
  if !ownedScalarName field then .error .unsupportedClass else
    match checkedOwnedClass heap receiver with
    | .error failure => .error failure
    | .ok live =>
      match live.copiedNamespace, source.tupleElement? with
      | some copy, some value =>
        let ownedWrites := bindField copy.ownedWrites field value
        if ownedWrites.length ≤ 32 then
          let updated := { live with copiedNamespace := some { copy with ownedWrites } }
          .ok ⟨live.identity, .linkedClass updated, none⟩
        else .error .unsupportedClass
      | _, _ => .error .unsupportedClass

def storeAttribute (heap : Heap) (receiver : Value) (field : String)
    (source : Value) : Except Failure HeapUpdate := do
  if reserved field then throw .unsupportedClass
  match receiver with
  | .function fn => do
    let (slot, data) ← FunctionAttributes.update heap fn field source
    return ⟨slot, data, none⟩
  | .linkedClass cls =>
    -- Replacing an existing instance-valued slot by a scalar on a plain
    -- stock class is a namespace write, not a descriptor invocation. Keep
    -- the identity and the ordered suite, including the key's position.
    if let some live := heap.liveClassDefinition cls then
      if let some entries := live.suiteNamespace then
        if flatStock live && live.method.isNone && field != "mro" then
          let original := match entries.lookup field with
            | some (.instanceRef old) | some (.replacedInstance old _) => some old
            | _ => none
          if let some old := original then
            let some value := source.tupleElement? | throw .unsupportedDictionaryOperand
            let suite := entries.map fun entry =>
              if entry.1 == field then (field, .replacedInstance old value) else entry
            return ⟨live.identity, .linkedClass { live with suiteNamespace := some suite }, none⟩
    storeOwnedAttribute heap cls field source
  | .stockObject _ => throw (receiver.rejectStockAttributeStore heap field)
  | .linkedInstance instanceValue =>
    let (definition, dictionary, entries) ← instanceParts heap instanceValue
    if definition.blocksSuiteField (Core.Text.ofString field) then throw .unsupportedClass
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
  if heap.hasAttachedKeyCursor dictionary then throw .unsupportedDictionaryOperand
  return (dictionary, remaining)

end Silmaril.Languages.Python.Core.Closure.Class

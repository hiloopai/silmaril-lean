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
  base : Option operand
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
    if Heap.liveClass heap definition then .ok (.linked definition.identity) else .error .unsupportedClass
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
  | .object => return ⟨⟨heap.next⟩, name, moduleName, none, fields, method⟩
  | .linked identity => return ⟨⟨heap.next⟩, name, moduleName, some identity, fields, method⟩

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

/-- Class namespace lookup follows only live, earlier class definitions. -/
def lookupMember {α : Type} (heap : Heap) (select : LinkedClass → Option α) :
    Nat → LinkedClass → Except Failure (Option α)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition =>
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
    match definition.base with
    | none => .ok [definition.identity]
    | some base => do
      let parent ← checkedParent heap definition base
      let tail ← lineage heap fuel parent
      return definition.identity :: tail

def checkedLineage (heap : Heap) (definition : LinkedClass) : Except Failure (List CellId) :=
  if Heap.liveClass heap definition then lineage heap heap.next definition
  else .error .unsupportedClass

def linkedInstanceLineage (heap : Heap) (instanceValue : LinkedInstance) : Except Failure (List CellId) := do
  let (definition, _, _) ← instanceParts heap instanceValue
  checkedLineage heap definition

/-- Stock instance tests use live linked class identities or the ancestry
of a represented stock exception. Classinfo errors follow operand preparation. -/
def invokeStockIsinstance (heap : Heap) : List Value → Except Failure Value
  | [.linkedInstance instanceValue, .linkedClass expected] => do
    let actual ← linkedInstanceLineage heap instanceValue
    let _ ← checkedLineage heap expected
    return .bool (actual.contains expected.identity)
  | [.linkedInstance instanceValue, .stockObjectClass] =>
    (linkedInstanceLineage heap instanceValue).map fun _ => .bool true
  | [.exceptionInstance value, .exceptionClass expected] =>
    .ok (.bool (decide (expected.catches value.classify)))
  | [.exceptionInstance _, .stockObjectClass] => .ok (.bool true)
  | [.exceptionInstance _, .stockStrClass] | [.exceptionInstance _, .stockTypeClass] => .ok (.bool false)
  | [.exceptionInstance _, .int _] | [.exceptionInstance _, .bool _] | [.exceptionInstance _, .none]
  | [.exceptionInstance _, .float64 _] | [.exceptionInstance _, .text _]
  | [.linkedInstance _, .int _] | [.linkedInstance _, .bool _] | [.linkedInstance _, .none]
  | [.linkedInstance _, .float64 _] | [.linkedInstance _, .text _] =>
    .error (.defined (typeError "isinstance() arg 2 must be a type, a tuple of types, or a union"))
  | [_, _] => .error .unsupportedPreparedCall
  | arguments => .error (.defined (.positionalArity 2 arguments.length))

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
  | .nameError => "NameError"
  | .unboundLocalError => "UnboundLocalError"
  | .typeError => "TypeError"
  | .valueError => "ValueError"
  | .zeroDivisionError => "ZeroDivisionError"
  | .overflowError => "OverflowError"
  | .runtimeError => "RuntimeError"
  | .stopIteration => "StopIteration"

def valueTypeName (heap : Heap) : Value → Option String
  | .int _ => some "int"
  | .bool _ => some "bool"
  | .float64 _ => some "float"
  | .text _ => some "str"
  | .none => some "NoneType"
  | .function _ | .assertEqualHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .assertInHelper => some "function"
  | .boundMethod _ => some "method"
  | .boundIteratorNext _ => some "method-wrapper"
  | .boundDictionaryClear _ => some "builtin_function_or_method"
  | .assertRaisesHelper _ => some "function"
  | .tuple _ | .tupleObject _ => some "tuple"
  | .dictionary _ => some "dict"
  | .stockHasattr | .stockIsinstance | .stockIterator _ => some "builtin_function_or_method"
  | .tupleIterator _ => some "tuple_iterator"
  | .stockObject _ => some "object"
  | .stockObjectClass | .stockTypeClass | .stockStrClass | .linkedClass _ | .exceptionClass _ => some "type"
  | .linkedInstance instanceValue => (instanceParts heap instanceValue).toOption.map
      fun (definition, _, _) => definition.name
  | .exceptionInstance exception => some (exceptionTypeName exception.classify)
  | .dictionaryData _ | .linkedInstanceData .. | .tupleIteratorData _ => none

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

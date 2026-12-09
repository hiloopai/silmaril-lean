module

public import Silmaril.Languages.Python.Core.Binary64.Defs
public import Silmaril.Languages.Python.Core.Closure.Iterator.RangeCursor.Defs
public import Silmaril.Languages.Python.Core.Closure.Generator.Defs
public import Silmaril.Languages.Python.Core.Module.Dictionary.Defs
public import Silmaril.Languages.Python.Core.Module.ListObject.Defs
public import Silmaril.Languages.Python.Core.Module.StockSet.Defs
public import Silmaril.Languages.Python.Core.Text.Defs
public import Silmaril.Languages.Python.Core.EvalText.Defs
public import Mathlib.Data.Int.Bitwise

/-! # Slot and cell interfaces for lowered Python closures -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure

/-- Counts of direct locals, frame-owned cells and incoming captures. -/
structure Layout where
  locals : Nat
  owned : Nat
  captures : Nat
  deriving DecidableEq, Repr

inductive Slot (layout : Layout) where
  | local (index : Fin layout.locals)
  | owned (index : Fin layout.owned)
  | capture (index : Fin layout.captures)
  deriving DecidableEq, Repr

/-- Parameters initialize a direct local or a cell owned by the callee. -/
inductive ParameterSlot (layout : Layout) where
  | local (index : Fin layout.locals)
  | owned (index : Fin layout.owned)
  deriving DecidableEq, Repr

def ParameterSlot.slot {layout : Layout} : ParameterSlot layout → Slot layout
  | .local index => .local index
  | .owned index => .owned index

/-- Declaration order for the fixed positional profile. -/
structure Parameters (layout : Layout) where
  slots : List (ParameterSlot layout)
  distinct : slots.Nodup

inductive CaptureSlot (layout : Layout) where
  | owned (index : Fin layout.owned)
  | forwarded (index : Fin layout.captures)
  deriving DecidableEq, Repr

structure CellId where
  address : Nat
  deriving DecidableEq, Repr

/-- A code-table key records the layout expected by its frame. -/
structure CodeRef where
  key : Nat
  layout : Layout
  deriving DecidableEq, Repr

structure Function where
  code : CodeRef
  captures : Vector CellId code.layout.captures
  /-- Tuple installed at creation. Abstract functions supplied to the call
  interface need not carry an observable tuple. -/
  closureTuple : Option CellId := none
  /-- Private identity of the saved module attribute in the checked metadata profile. -/
  moduleSlot : Option CellId := none
  /-- Owned user attributes, separate from code, closure cells and metadata. -/
  attributeSlot : Option CellId := none
  deriving DecidableEq

private structure FunctionShape where
  code : CodeRef
  captures : Vector CellId code.layout.captures
  closureTuple : Option CellId
  deriving Repr

-- Keep the established observations of functions outside the metadata profile.
@[no_expose] instance : Repr Function where
  reprPrec fn prec :=
    let shape : FunctionShape := ⟨fn.code, fn.captures, fn.closureTuple⟩
    match fn.attributeSlot, fn.moduleSlot with
    | none, none => reprPrec shape prec
    | none, some slot => reprPrec (shape, slot) prec
    | some slot, moduleSlot => reprPrec (shape, moduleSlot, slot) prec

/-- A freshly allocated descriptor retaining the already constructed
linked function, including its cells and definition-time code reference. -/
structure ClassMethod where
  identity : CellId
  function : Function
  deriving DecidableEq, Repr

/-- Exact stock owner identities in the explicit classmethod binding profile. -/
inductive ClassMethodOwner where
  | int | float | object
  deriving DecidableEq, Repr

structure BoundClassMethod where
  identity : CellId
  function : Function
  owner : ClassMethodOwner
  deriving DecidableEq, Repr

inductive ClassMethodAccess where
  | getter (wrapper : ClassMethod)
  | bound (method : BoundClassMethod)
  deriving DecidableEq, Repr

/-- Import a compiler-produced capture list in its existing order. -/
def Function.ofCaptureList (code : CodeRef) (captures : List CellId)
    (size : captures.length = code.layout.captures) : Function :=
  ⟨code, ⟨captures.toArray, by simpa using size⟩, none, none, none⟩

inductive HookKind where
  | prepare | allocate | initialize
  deriving DecidableEq, Repr

def HookKind.name : HookKind → String
  | .prepare => "__prepare__"
  | .allocate => "__new__"
  | .initialize => "__init__"

structure RetainedFunction where
  function : Function
  keywordCollector : Option String
  /-- Only positional-or-keyword names, in declaration order. A keyword
  matching one of these would bind an already supplied positional slot. -/
  keywordFormals : List String := []
  deriving DecidableEq, Repr

/-- The private staticmethod wrapper has the identity of this owner's sole
`__new__` wrapper, disjoint from the function identities at that owner.
No callable or descriptor access follows from retaining either identity. -/
structure StaticNew where
  owner : CellId
  wrapped : RetainedFunction
  deriving DecidableEq, Repr

inductive HookBinding where
  | prepare (function : RetainedFunction)
  | staticNew (wrapper : StaticNew)
  | initialize (function : RetainedFunction)
  deriving DecidableEq, Repr

def HookBinding.kind : HookBinding → HookKind
  | .prepare _ => .prepare
  | .staticNew _ => .allocate
  | .initialize _ => .initialize

inductive ExceptionClass where
  | exception
  | assertionError
  | attributeError
  | keyError
  | indexError
  | importError
  | moduleNotFoundError
  | nameError
  | unboundLocalError
  | typeError
  | valueError
  | zeroDivisionError
  | overflowError
  | runtimeError
  | syntaxError
  | stopIteration
  deriving DecidableEq, Repr

/-- The ancestry relation of the represented stock classes. -/
def ExceptionClass.catches (expected actual : ExceptionClass) : Prop :=
  expected = .exception ∨ expected = actual ∨ (expected = .nameError ∧ actual = .unboundLocalError) ∨
    (expected = .importError ∧ actual = .moduleNotFoundError)

instance (expected actual : ExceptionClass) : Decidable (expected.catches actual) := by
  unfold ExceptionClass.catches
  infer_instance

def matchingExceptionClass (expected : List ExceptionClass) (actual : ExceptionClass) :
    Option ExceptionClass :=
  expected.find? fun kind => decide (kind.catches actual)

/-- Canonical class tokens admitted by the checked stock-class comparison. -/
inductive StockClass where
  | object
  | list
  deriving DecidableEq, Repr

/-- Additional stock builtin identities used by checked calls. -/
inductive StockBuiltin where
  | int
  | float
  | tuple
  | issubclass
  | len
  | eval
  | exec
  | super
  | range
  /-- Lookup can select the stock print callable before operand preparation.
  Its stream effects are outside the checked invocation profile. -/
  | print
  | bytes
  /-- Exact `PyGen_Type` identity; native invocation remains out of profile. -/
  | generatorType
  /-- Exact `PyCFunction_Type` identity, not a builtin function value. -/
  | builtinFunctionType
  /-- Ready `types` exports, not values or constructors of those types. -/
  | tracebackType | codeType | frameType | functionType | methodType
  /-- Exact builtin `PySlice_Type`; not a slice instance or constructor model. -/
  | slice
  /-- Exact `PyCell_Type`, not a constructor or an admissible base. -/
  | cellType
  /-- An explicitly supplied constructor capability; no namespace recipe installs it. -/
  | classMethod
  deriving DecidableEq, Repr

def stockScalarStr? : Core.Module.Value → Option Core.Text
  | .int value => Core.Text.decimal? value
  | .bool value => some (Core.Text.ofString (if value then "True" else "False"))
  | .none => some (Core.Text.ofString "None")

/-- A fresh tuple and its two list references, not snapshots of the lists. -/
structure ListPairTuple where
  identity : CellId
  left : CellId
  right : CellId
  deriving DecidableEq, Repr

/-- A copied instance reference carries only its stable identity and class. -/
structure LinkedInstance where
  identity : CellId
  classId : CellId
  deriving DecidableEq, Repr

/-- Elements of a checked object-tuple assertion message. -/
inductive AssertionTupleElement where
  | instanceRef (value : LinkedInstance)
  | classRef (identity : CellId)
  | integer (value : Int)
  | boolean (value : Bool)
  deriving DecidableEq, Repr

structure AssertionTuple where
  identity : CellId
  members : List AssertionTupleElement
  deriving DecidableEq, Repr

/-- Exact stock exception payloads for the checked raise forms. -/
inductive ExceptionInstance where
  | empty (kind : ExceptionClass)
  | text (message : Core.Text)
  | message (kind : ExceptionClass) (value : Core.Text)
  /-- Invalid syntax in eval's single-line text. Filename is <string>,
  line and end line are 1, and the end offset is one past the semicolon. -/
  | invalidEvalSyntax (text : Core.Text) (offset : Nat)
  /-- An AssertionError whose sole argument is a pair of exact strings. -/
  | assertionTextPair (left right : Core.Text)
  /-- A single actual scalar argument, including explicit `None`. -/
  | assertionScalar (argument : Core.Module.Value)
  | assertionBytes (contents : List UInt8)
  /-- A single live dictionary argument, not a snapshot of its entries. -/
  | assertionDictionary (receiver : Core.Module.Dictionary.Object)
  | assertionBooleanPair (left right : Bool)
  | assertionNumericPair (left right : Core.Binary64.NumericOperand)
  /-- One argument containing the witnessed fresh return and the closed
  literal expectation. The actual descriptor retains its heap identity. -/
  | assertionTuplePair (actual : Core.Module.TupleDispatch.Object) (expected : List Core.Module.TupleDispatch.Element)
  | assertionListPair (left right : CellId)
  /-- A single live list argument, with the value's original heap identity. -/
  | assertionList (receiver : CellId)
  /-- An explicitly constructed tuple, passed as the sole argument to `assert`. -/
  | assertionListTuple (argument : ListPairTuple)
  | assertionObjectTuple (argument : AssertionTuple)
  | assertionStockClassPair (left right : StockClass)
  | assertionSetPair (left right : CellId)
  /-- The pinned membership assertion retains the key and live receiver. -/
  | assertionDictionaryPair (key : Core.Module.Dictionary.Atom) (receiver : Core.Module.Dictionary.Object)
  /-- A fresh tuple-iterator exception with a witnessed absent context. The
  live heap slot is required to observe that context. -/
  | unchainedStopIteration (identity : CellId)
  deriving DecidableEq, Repr

def ExceptionInstance.classify : ExceptionInstance → ExceptionClass
  | .empty kind => kind
  | .text _ => .exception
  | .message kind _ => kind
  | .invalidEvalSyntax .. => .syntaxError
  | .assertionScalar _ | .assertionBytes _ | .assertionTextPair .. | .assertionDictionary .. | .assertionBooleanPair .. | .assertionNumericPair ..
  | .assertionTuplePair .. | .assertionListPair .. | .assertionList _ | .assertionListTuple _ | .assertionObjectTuple _
  | .assertionStockClassPair .. | .assertionSetPair .. | .assertionDictionaryPair .. =>
    .assertionError
  | .unchainedStopIteration _ => .stopIteration

/-- Exact BaseException string conversion for empty payloads and a single
string argument. KeyError and tuple arguments require Python repr. -/
def ExceptionInstance.stockStr? : ExceptionInstance → Option Core.Text
  | .empty _ | .unchainedStopIteration _ => some (Core.Text.ofString "")
  | .text payload => some payload
  | .invalidEvalSyntax .. => some (Core.Text.ofString "invalid syntax (<string>, line 1)")
  | .assertionScalar argument => stockScalarStr? argument
  | .message .keyError _ | .assertionBytes _ | .assertionTextPair .. | .assertionDictionary ..
  | .assertionBooleanPair .. | .assertionNumericPair .. | .assertionTuplePair .. | .assertionListPair ..
  | .assertionList _ | .assertionListTuple _ | .assertionObjectTuple _
  | .assertionStockClassPair .. | .assertionSetPair .. | .assertionDictionaryPair .. => none
  | .message _ payload => some payload

/-- Identities of the roots and heap-linked classes in a checked base vector. -/
inductive ClassIdentity where
  | object | type | int | list | str | linked (identity : CellId)
  deriving DecidableEq, Repr

/-- Checked direct bases, winning layout base and C3 tail (without the new class). -/
structure ClassHierarchy where
  bases : List ClassIdentity
  bestBase : ClassIdentity
  mro : List ClassIdentity
  deriving DecidableEq, Repr

structure CopiedClassNamespace where
  qualname : Core.Text
  /-- The checked ordered input keys surviving the copy, not a public
  type dictionary or mapping proxy. The qualname is held separately. -/
  entries : List Core.Module.Dictionary.NamespaceEntry
  /-- Live scalar updates to the class's own copy, not the original namespace.
  Only the reached heap witness is authoritative for these writes. -/
  ownedWrites : List (String × Core.Module.TupleDispatch.Element) := []
  deriving DecidableEq, Repr

/-- A checked suite can store real object handles as well as scalar fields.
A class handle is an identity into the live heap, not recursive metadata. -/
inductive SuiteField where
  | scalar (value : Core.Module.TupleDispatch.Element)
  | classRef (identity : CellId)
  | instanceRef (value : LinkedInstance)
  /-- A checked live class write retains its original slot as the alias witness. -/
  | replacedInstance (original : LinkedInstance) (value : Core.Module.TupleDispatch.Element)
  /-- A post-publication write on a class with no instance-valued suite.
  Its stable creation fields remain in `LinkedClass.attributes`. -/
  | ownScalarWrite (value : Core.Module.TupleDispatch.Element)
  deriving DecidableEq, Repr

/-- Class references carry stable creation metadata. Checked namespace
writes may change the overlays at the heap witness. -/
structure LinkedClass where
  identity : CellId
  name : String
  moduleName : Core.Text
  base : Option CellId
  attributes : List (String × Core.Module.TupleDispatch.Element)
  method : Option (String × Function) := none
  hierarchy : Option ClassHierarchy := none
  /-- `none` is exact stock `type`; a linked identity is distinct from the base. -/
  metaclass : Option CellId := none
  /-- Signature metadata for the retained, non-invocable `__prepare__` binding.
  Its function identity is at this class's one definition site. -/
  prepareKeywords : Option String := none
  /-- Ordered, private bindings on a direct stock `type` subclass. -/
  hooks : List HookBinding := []
  copiedNamespace : Option CopiedClassNamespace := none
  /-- Ordered own fields of an instance-valued stock suite, if used. Its
  scalar projection is also available through the existing scalar profile. -/
  suiteNamespace : Option (List (String × SuiteField)) := none
  deriving DecidableEq, Repr

/-- This native layout is admitted only with the exact stock `str` base.
Every allocated instance of this profile has immutable empty text as its
payload, independently of its instance dictionary. -/
def emptyStrHierarchy : ClassHierarchy := ⟨[.str], .str, [.str, .object]⟩

def LinkedClass.emptyStrProfile (cls : LinkedClass) : Bool :=
  cls.hierarchy == some emptyStrHierarchy && cls.base.isNone && cls.method.isNone &&
    cls.metaclass.isNone && cls.prepareKeywords.isNone && cls.hooks.isEmpty &&
    cls.copiedNamespace.isNone && cls.suiteNamespace.isNone &&
    cls.attributes.all (fun field => !field.1.startsWith "__")

/-- No ordinary scalar attribute path may treat an object-valued suite
field as missing, or bypass a possible descriptor via an instance entry. -/
def LinkedClass.blocksSuiteField (cls : LinkedClass) (key : Core.Text) : Bool :=
  match cls.suiteNamespace.bind (·.find? fun (name, _) => Core.Text.ofString name == key) with
  | some (_, .classRef _) | some (_, .instanceRef _) | some (_, .replacedInstance ..) => true
  | _ => false

/-- A genuine suite and an overlay of post-publication scalar writes are
separate profiles. In particular, a scalar in a real suite is not an overlay. -/
def LinkedClass.flatWrites? (cls : LinkedClass) :
    Option (List (String × Core.Module.TupleDispatch.Element)) :=
  match cls.suiteNamespace with
  | none => some []
  | some [] => none
  | some entries => entries.mapM fun
    | (name, .ownScalarWrite value) => some (name, value)
    | _ => none

/-- The stable part of the class witness, compared with every saved alias. -/
def LinkedClass.withoutOwnedWrites (cls : LinkedClass) : LinkedClass :=
  { cls with
    copiedNamespace := cls.copiedNamespace.map fun copy => { copy with ownedWrites := [] }
    suiteNamespace := if cls.flatWrites?.isSome then none else
      cls.suiteNamespace.map (List.map fun
        | (name, .replacedInstance original _) => (name, .instanceRef original)
        | entry => entry) }

/-- Observe the ordered surviving keys of the class-owned copy. This is not
an exposed mapping or a full stock type dictionary. -/
def CopiedClassNamespace.ownedEntries (copy : CopiedClassNamespace) :
    List Core.Module.Dictionary.NamespaceEntry :=
  copy.ownedWrites.foldl (fun entries (name, value) =>
    Core.Module.Dictionary.insertEntry (.text (Core.Text.ofString name), .atom value) entries) copy.entries

/-- A linked instance method retains the receiver selected at lookup and the
function's original capture cells. -/
structure BoundMethod where
  receiver : LinkedInstance
  function : Function
  deriving DecidableEq, Repr

inductive IteratorOperation where
  | iter
  | next
  deriving DecidableEq, Repr

inductive FlatListMethod where
  | append
  | extend

abbrev FlatList := Core.Module.ListObjectOf Core.Module.TupleDispatch.Element

/-- Items of an admitted list display with flat child displays. -/
inductive ListDisplayItem (α : Type) where
  | item (value : α)
  | child (items : List α)

def ListDisplayItem.map {α β : Type} (lower : α → β) : ListDisplayItem α → ListDisplayItem β
  | .item value => .item (lower value)
  | .child items => .child (items.map lower)

inductive ListMember where
  | atom (value : Core.Module.TupleDispatch.Element)
  | list (reference : FlatList)
  deriving DecidableEq, Repr

def ListMember.atom? : ListMember → Option Core.Module.TupleDispatch.Element
  | .atom value => some value
  | .list _ => none

/-- Keep the reached list identity and position until the first exhausted read. -/
inductive ListIteratorCursor where
  | active (receiver : FlatList) (index : Nat)
  | exhausted
  deriving DecidableEq, Repr

inductive ModuleProvenance where
  | local
  | stockTypes3135
  deriving DecidableEq, Repr

/-- One immutable module in a closed registry. Only a checked stock profile
can supply a native provenance; a same-named local module keeps local exports. -/
structure LocalModule where
  name : String
  origin : String
  exports : List (String × Core.Module.Dictionary.Atom)
  provenance : ModuleProvenance := .local
  deriving DecidableEq, Repr

def LocalModule.stockTypes3135 : LocalModule :=
  ⟨"types", "CPython 3.13.5 Lib/types.py", [], .stockTypes3135⟩

/-- Exact class references retained by a positional collector. Linked entries
carry only their identity, not a copy of their attributes or hooks. -/
inductive ClassReference where
  | linked (identity : CellId)
  | object | type | int | float | str | bool | list | dict | set | tuple | bytes | range | super
  | generator | builtinFunction | traceback | code | frame | method | slice | cell
  | exception (kind : ExceptionClass)
  deriving DecidableEq, Repr

inductive CollectedElement where
  | scalar (value : Core.Module.Value)
  | classRef (value : ClassReference)
  | emptyTuple
  | tupleRef (object : Core.Module.TupleDispatch.Object)
  | dictionaryRef (object : Core.Module.Dictionary.Object)
  deriving DecidableEq, Repr

/-- Nonempty tuple with checked reference members. Its allocation is
independent of the referenced cells. -/
structure CollectedTuple where
  identity : CellId
  first : CollectedElement
  rest : List CollectedElement
  deriving DecidableEq, Repr

/-- A stock cursor retains a suffix of immutable text without constructing
one-character objects until the cursor is read. -/
inductive LiveIteratorCursor where
  | text (rest : Core.Text)
  | dictionary (receiver : Core.Module.Dictionary.Object) (expectedSize index : Nat)
  | invalidDictionarySize (receiver : Core.Module.Dictionary.Object)
  /-- A suspended identity genexpr before its first pull, or just after
  yielding the retained local. The private `.0` is the reached range iterator. -/
  | rangeGenerator (iterator : CellId) (localAfterYield : Option Int)
  | functionGenerator (frame : Generator.Frame)
  | blockedGenerator
  | closedGenerator
  | exhausted
  deriving DecidableEq, Repr

inductive Value where
  | localModule (value : LocalModule)
  | none
  | int (value : Int)
  | bool (value : Bool)
  | float64 (value : Silmaril.Numeric.Ieee754.F64.Finite)
  | text (value : Core.Text)
  | bytes (contents : List UInt8)
  | exceptionClass (kind : ExceptionClass)
  | exceptionTypeTuple (classes : List ExceptionClass)
  | exceptionInstance (value : ExceptionInstance)
  | function (value : Function)
  | generatorFunction (definition : Generator.Definition)
  | tuple (items : List Core.Module.TupleDispatch.Element)
  /-- A nonempty homogeneous tuple retains each already evaluated callable. -/
  | functionTuple (first : Function) (rest : List Function)
  | tupleObject (object : Core.Module.TupleDispatch.Object)
  /-- Internal tuple witness for a reached list-pair assertion argument. -/
  | listPairTuple (object : ListPairTuple)
  | assertionTuple (object : AssertionTuple)
  | collectedTuple (object : CollectedTuple)
  | closureTuple (identity : CellId)
  /-- Exact cell reference from checked indexing or construction, independent of the payload. -/
  | closureCell (identity : CellId)
  /-- The immutable ordered cell addresses at a closure tuple's own slot. -/
  | closureTupleData (cells : List CellId)
  | dictionary (object : Core.Module.Dictionary.Object)
  | dictionaryData (entries : List Core.Module.Dictionary.Entry)
  | namespaceDictionaryData (entries : List Core.Module.Dictionary.NamespaceEntry)
  | flatList (object : FlatList)
  /-- A mutated slot validates the original witness and stores current contents. -/
  | flatListData (origin : FlatList) (contents : List Core.Module.TupleDispatch.Element)
  | nestedListData (origin : FlatList) (contents : List ListMember)
  | dictionaryView (identity : CellId)
  | dictionaryViewData (kind : Core.Module.Dictionary.ViewKind) (receiver : Core.Module.Dictionary.Object)
  | stockSet (identity : CellId)
  | stockSetData (members : List Core.Module.StockSet.Member)
  | updateSequence (value : Core.Module.Dictionary.UpdateSequence Core.Module.Dictionary.Atom)
  | stockObjectClass
  | stockTypeClass
  | stockObject (identity : CellId)
  | linkedClass (value : LinkedClass)
  | linkedInstance (value : LinkedInstance)
  | boundMethod (value : BoundMethod)
  | classMethod (value : ClassMethod)
  | classMethodAccess (access : ClassMethodAccess)
  /-- Stored only at the instance's identity. No dictionary denotes a lazy empty namespace. -/
  | linkedInstanceData (instanceValue : LinkedInstance) (dictionary : Option Core.Module.Dictionary.Object)
  | assertEqualHelper
  | assertIsHelper
  | assertIsNotHelper
  | assertRaisesHelper (onReturn : Option String)
  | assertTrueHelper
  | assertFalseHelper
  | assertFailHelper
  | stockHasattr
  | stockIsinstance
  | stockBuiltin (builtin : StockBuiltin)
  | stockStrClass
  | stockBoolClass
  | stockListClass
  | stockDictClass
  | stockSetClass
  | assertInHelper
  | assertNotInHelper
  | stockIterator (operation : IteratorOperation)
  | boundIteratorNext (receiver : CellId)
  | boundDictionary (method : Core.Module.Dictionary.Method) (receiver : Core.Module.Dictionary.Object)
  | tupleIterator (identity : CellId)
  | listIterator (identity : CellId)
  | rangeRef (kind : Iterator.RangeKind) (identity : CellId)
  | rangeState (kind : Iterator.RangeKind) (cursor : Iterator.RangeCursor)
  | liveIterator (identity : CellId)
  | liveIteratorData (cursor : LiveIteratorCursor)
  /-- Stored at the iterator's address. An exhausted cursor retains no receiver. -/
  | listIteratorData (cursor : ListIteratorCursor)
  /-- Remaining items, stored only in the iterator's heap slot. -/
  | tupleIteratorData (remaining : List Core.Module.TupleDispatch.Element)
  deriving Repr

inductive NativeCallable where
  | generatorFunction (definition : Generator.Definition)
  | linkedClass (value : LinkedClass)
  | linkedInstance (value : LinkedInstance)
  | boundMethod (value : BoundMethod)
  | classMethodAccess (access : ClassMethodAccess)
  | stockObject
  | stockType
  | assertEqual
  | assertIs
  | assertIsNot
  | assertRaises (onReturn : Option String)
  | assertTrue
  | assertFalse
  | assertFail
  | stockHasattr
  | stockIsinstance
  | stockBuiltin (builtin : StockBuiltin)
  | stockStr
  | stockBool
  | stockList
  | stockDict
  | stockSet
  | assertIn
  | assertNotIn
  | stockIterator (operation : IteratorOperation)
  | boundIteratorNext (receiver : CellId)
  | boundDictionary (method : Core.Module.Dictionary.Method) (receiver : Core.Module.Dictionary.Object)

def NativeCallable.value : NativeCallable → Value
  | .generatorFunction definition => .generatorFunction definition
  | .linkedClass value => .linkedClass value
  | .linkedInstance value => .linkedInstance value
  | .boundMethod value => .boundMethod value
  | .classMethodAccess access => .classMethodAccess access
  | .stockObject => .stockObjectClass
  | .stockType => .stockTypeClass
  | .assertEqual => .assertEqualHelper
  | .assertIs => .assertIsHelper
  | .assertIsNot => .assertIsNotHelper
  | .assertRaises onReturn => .assertRaisesHelper onReturn
  | .assertTrue => .assertTrueHelper
  | .assertFalse => .assertFalseHelper
  | .assertFail => .assertFailHelper
  | .stockHasattr => .stockHasattr
  | .stockIsinstance => .stockIsinstance
  | .stockBuiltin builtin => .stockBuiltin builtin
  | .stockStr => .stockStrClass
  | .stockBool => .stockBoolClass
  | .stockList => .stockListClass
  | .stockDict => .stockDictClass
  | .stockSet => .stockSetClass
  | .assertIn => .assertInHelper
  | .assertNotIn => .assertNotInHelper
  | .stockIterator operation => .stockIterator operation
  | .boundIteratorNext receiver => .boundIteratorNext receiver
  | .boundDictionary method receiver => .boundDictionary method receiver

def Value.nativeCallable? : Value → Option NativeCallable
  | .generatorFunction definition => some (.generatorFunction definition)
  | .linkedClass value => some (.linkedClass value)
  | .linkedInstance value => some (.linkedInstance value)
  | .boundMethod value => some (.boundMethod value)
  | .classMethodAccess access => some (.classMethodAccess access)
  | .stockObjectClass => some .stockObject
  | .stockTypeClass => some .stockType
  | .assertEqualHelper => some .assertEqual
  | .assertIsHelper => some .assertIs
  | .assertIsNotHelper => some .assertIsNot
  | .assertRaisesHelper onReturn => some (.assertRaises onReturn)
  | .assertTrueHelper => some .assertTrue
  | .assertFalseHelper => some .assertFalse
  | .assertFailHelper => some .assertFail
  | .stockHasattr => some .stockHasattr
  | .stockIsinstance => some .stockIsinstance
  | .stockBuiltin builtin => some (.stockBuiltin builtin)
  | .stockStrClass => some .stockStr
  | .stockBoolClass => some .stockBool
  | .stockListClass => some .stockList
  | .stockDictClass => some .stockDict
  | .stockSetClass => some .stockSet
  | .assertInHelper => some .assertIn
  | .assertNotInHelper => some .assertNotIn
  | .stockIterator operation => some (.stockIterator operation)
  | .boundIteratorNext receiver => some (.boundIteratorNext receiver)
  | .boundDictionary method receiver => some (.boundDictionary method receiver)
  | _ => Option.none

@[match_pattern] abbrev Value.stockException : Value := .exceptionClass .exception

def Value.scalar? : Value → Option Core.Module.Value
  | .int value => some (.int value)
  | .bool value => some (.bool value)
  | .none => some .none
  | .closureTuple _ | .closureCell _ | .closureTupleData _ | .listPairTuple _ | .assertionTuple _ => Option.none
  | .localModule _ | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _
  | .rangeRef .. | .rangeState .. | .liveIterator _ | .liveIteratorData _ => Option.none
  | .generatorFunction _ | .classMethod _ | .classMethodAccess _
  | .float64 _ | .text _ | .bytes _ | .exceptionClass _ | .exceptionTypeTuple _ | .updateSequence _ | .flatList _ | .flatListData .. | .nestedListData .. | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _ | .exceptionInstance _ | .function _ | .tuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _
  | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => Option.none

def Value.ofScalar : Core.Module.Value → Value
  | .int value => .int value
  | .bool value => .bool value
  | .none => .none

def Value.tupleElement? : Value → Option Core.Module.TupleDispatch.Element
  | .text value => some (.text value)
  | value => value.scalar?.map .scalar

def Value.function? : Value → Option Function
  | .function value => some value
  | _ => Option.none

def Value.functionTuple? : List Value → Option Value
  | .function first :: rest => (rest.mapM Value.function?).map (.functionTuple first)
  | _ => Option.none

def Value.exceptionClass? : Value → Option ExceptionClass
  | .exceptionClass kind => some kind
  | _ => Option.none

def Value.exceptionTargets? : Value → Option (List ExceptionClass)
  | .exceptionClass kind => some [kind]
  | .exceptionTypeTuple classes => some classes
  | .tuple [] => some []
  | _ => Option.none

def Value.dictionaryRead : Value → Core.Module.Dictionary.ReadValue
  | .dictionary object => .object object
  | value => (value.tupleElement?).elim .unsupported .atom

def Value.ofTupleElement : Core.Module.TupleDispatch.Element → Value
  | .scalar value => Value.ofScalar value
  | .text value => .text value
  | .intTuple Option.none values => .tuple (values.map Core.Module.TupleDispatch.Element.int)
  | .intTuple (some address) values => .tupleObject ⟨some address, values.map Core.Module.TupleDispatch.Element.int⟩

/-- Only the canonical empty tuple and tuples allocated by the checked
module path expose an identity. An address refers to the originating run. -/
def Value.tupleObject? : Value → Option Core.Module.TupleDispatch.Object
  | .tuple [] => some ⟨Option.none, []⟩
  | .tupleObject object => some object
  | _ => Option.none

/-- The checked items of a tuple display, evaluated in source order. -/
inductive TupleItem (layout : Layout) where
  | literal (value : Core.Module.TupleDispatch.Element)
  | read (slot : Slot layout)
  | global (name : String)
  deriving Repr

/-- A module tuple has scalar literals and live global reads. Its frame
has no local, owned, or captured slots. -/
abbrev GlobalTupleItem := TupleItem ⟨0, 0, 0⟩

def GlobalTupleItem.lower {layout : Layout} : GlobalTupleItem → TupleItem layout
  | .literal value => .literal value
  | .global name => .global name
  | .read (.local slot) | .read (.owned slot) | .read (.capture slot) => Fin.elim0 slot

def GlobalTupleItem.isRead : GlobalTupleItem → Bool
  | .global _ => true
  | _ => false

/-- Complete the ordered reads before checking that every reached value
can be retained as an exact scalar item. -/
def assembleFlatTuple {Item Payload Element Error : Type} (read : Item → Except Error Payload)
    (scalar : Payload → Option Element) (unsupported : Error)
    (items : List Item) : Except Error (List Element) :=
  (items.mapM read).bind fun values =>
    match values.mapM scalar with
    | some checked => .ok checked
    | none => .error unsupported

/-- Python-level errors carried across frames. An unbound incoming capture
corresponds to `NameError`; an unbound local or owned cell to `UnboundLocalError`. -/
inductive RuntimeError where
  | unboundLocal (slot : Nat)
  | unboundOwned (slot : Nat)
  | unboundCapture (slot : Nat)
  | nameError (name : String)
  | positionalArity (expected actual : Nat)
  | typeArity (actual : Nat)
  | integerAttributeName
  | notCallable
  | tupleArgumentNotIterable
  /-- The checked function and actual noniterable scalar, before call entry.
  The live function's `__module__` and `__qualname__` rendering is not modeled. -/
  | starredArgumentNotIterable (callee : Function) (argument : Core.Module.Value)
  /-- Pre-entry failure on the selected function, without a rendered message. -/
  | unexpectedKeyword (callee : Function) (keyword : String)
  | zeroSliceStep
  | additionTypeError
  | multiplicationTypeError
  | assertionError
  | assertionBoolean (value : Bool)
  | unequalIntegers (left right : Int)
  | unequalDictionaries (left right : List Core.Module.Dictionary.Entry)
  | missingBuildClass
  | missingDictionaryKey (key : Core.Module.Dictionary.Atom)
  | raisedInstance (value : ExceptionInstance)
  | invalidRaiseOperand
  | invalidHandlerClass
  | noActiveException
  | arithmetic (error : Exception)
  | overflowError
  deriving DecidableEq, Repr

@[match_pattern] abbrev RuntimeError.explicitException (message : Core.Text) : RuntimeError :=
  .raisedInstance (.text message)

@[simp] def RuntimeError.classify : RuntimeError → ExceptionClass
  | .assertionError | .assertionBoolean _ | .unequalIntegers .. | .unequalDictionaries .. => .assertionError
  | .unboundLocal _ | .unboundOwned _ => .unboundLocalError
  | .unboundCapture _ | .nameError _ | .missingBuildClass => .nameError
  | .missingDictionaryKey _ => .keyError
  | .positionalArity .. | .typeArity _ | .integerAttributeName | .notCallable | .additionTypeError | .multiplicationTypeError
  | .tupleArgumentNotIterable | .starredArgumentNotIterable .. | .unexpectedKeyword ..
  | .invalidHandlerClass | .invalidRaiseOperand => .typeError
  | .zeroSliceStep => .valueError
  | .arithmetic .zeroDivisionError => .zeroDivisionError
  | .overflowError => .overflowError
  | .raisedInstance instanceValue => instanceValue.classify
  | .noActiveException => .runtimeError

/-- Materialize a handler target when the exact stock payload is known. -/
def RuntimeError.handlerInstance? : RuntimeError → Option ExceptionInstance
  | .raisedInstance value => some value
  | .assertionError => some (.empty .assertionError)
  | .noActiveException => some (.message .runtimeError (Core.Text.ofString "No active exception to reraise"))
  | .nameError name => some (.message .nameError (Core.Text.ofString s!"name '{name}' is not defined"))
  | _ => none

/-- Invalid runtime references are distinct from defined Python exceptions. -/
inductive Failure where
  | defined (error : RuntimeError)
  | danglingCell (identity : CellId)
  | unsupportedTupleElement
  | unsupportedFloatOperand
  | unsupportedDictionaryOperand
  | unsupportedStockClassReceiver
  | unsupportedClosureReceiver
  | invalidClosureTuple
  | unsupportedEqualityOperands
  | unsupportedStockComparisonOperands
  | unsupportedAugmentedAssignment
  | unsupportedPreparedCall
  | unsupportedExceptionContext
  | unsupportedHandlerFilter
  | unsupportedStockAttributeStore
  | unsupportedAssertionMessage
  | unsupportedCallable
  | unsupportedClass
  deriving DecidableEq, Repr

/-- Check a flat, unstarred unpack after acquiring all RHS values, and
before writing any target. Shared by materialized and private displays. -/
def checkUnpackArity (expected actual : Nat) : Except Failure Unit := do
  let arityError (message : String) := Failure.defined (.raisedInstance
    (.message .valueError (Core.Text.ofString message)))
  if actual < expected then
    throw (arityError s!"not enough values to unpack (expected {expected}, got {actual})")
  if expected < actual then
    throw (arityError s!"too many values to unpack (expected {expected})")

/-- Construct a checked tuple after all positional item reads succeed. -/
def Value.preparedTuple (values : List Value) : Except Failure Value :=
  match values.mapM Value.tupleElement? with
  | some items => .ok (.tuple items)
  | Option.none =>
    (values.mapM Value.exceptionClass?).elim (.error .unsupportedTupleElement)
      (fun classes => .ok (.exceptionTypeTuple classes))

/-- Integer-like values in the closed closure value profile. -/
def Value.asInt? : Value → Option Int
  | .int value => some value
  | .bool false => some 0
  | .bool true => some 1
  | .closureTuple _ | .closureCell _ | .closureTupleData _ | .listPairTuple _ | .assertionTuple _ => Option.none
  | .localModule _ | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _
  | .rangeRef .. | .rangeState .. | .liveIterator _ | .liveIteratorData _ => Option.none
  | .generatorFunction _ | .classMethod _ | .classMethodAccess _
  | .none | .float64 _ | .text _ | .bytes _ | .exceptionClass _ | .exceptionTypeTuple _ | .updateSequence _ | .flatList _ | .flatListData .. | .nestedListData .. | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _ | .exceptionInstance _ | .function _ | .tuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _
  | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => Option.none

/-- Integer equality is checked before a comparison can consume a float. -/
def Value.equalInt : Value → Int → Except Failure Value
  | .float64 _, _ => .error .unsupportedFloatOperand
  | .int value, right => .ok (.bool (decide (value = right)))
  | .bool false, right => .ok (.bool (decide (0 = right)))
  | .bool true, right => .ok (.bool (decide (1 = right)))
  | .closureTuple _, _ | .closureCell _, _ | .closureTupleData _, _
  | .generatorFunction _, _
  | .localModule _, _ | .none, _ | .text _, _ | .bytes _, _ | .exceptionClass _, _ | .exceptionTypeTuple _, _ | .updateSequence _, _ | .flatList _, _ | .flatListData .., _ | .nestedListData .., _ | .dictionaryView _, _ | .dictionaryViewData .., _ | .stockSet _, _ | .stockSetData _, _ | .exceptionInstance _, _ | .function _, _ | .tuple _, _ | .functionTuple .., _ | .tupleObject _, _ | .collectedTuple _, _
  | .dictionary _, _ | .dictionaryData _, _ | .namespaceDictionaryData _, _ | .stockObjectClass, _ | .stockTypeClass, _
  | .stockObject _, _ | .linkedClass _, _ | .linkedInstance _, _ | .boundMethod _, _ | .classMethod _, _
  | .linkedInstanceData .., _ | .classMethodAccess _, _
  | .assertEqualHelper, _ | .assertIsHelper, _ | .assertIsNotHelper, _ | .assertTrueHelper, _ | .assertFalseHelper, _ | .assertFailHelper, _ | .stockHasattr, _ | .stockIsinstance, _ | .stockBuiltin _, _ | .stockStrClass, _ | .stockBoolClass, _ | .stockListClass, _ | .stockDictClass, _ | .stockSetClass, _ | .assertInHelper, _ | .assertNotInHelper, _
  | .stockIterator _, _ | .boundIteratorNext _, _ | .boundDictionary .., _ | .assertRaisesHelper _, _ | .tupleIterator _, _ | .listIterator _, _ | .tupleIteratorData _, _ | .listIteratorData _, _ | .listPairTuple _, _ | .assertionTuple _, _
  | .rangeRef .., _ | .rangeState .., _ | .liveIterator _, _ | .liveIteratorData _, _ => .ok (.bool false)

/-- Equality reuses the exact flat scalar and text comparison. Evaluate the
two operands before checking their representations. -/
def Value.compareScalar (left right : Value) : Except Failure Value := do
  let some first := left.tupleElement? | throw .unsupportedEqualityOperands
  let some second := right.tupleElement? | throw .unsupportedEqualityOperands
  return .bool (first.equal second)

inductive IntegerOp where
  | add
  | mul
  deriving DecidableEq, Repr

def IntegerOp.eval : IntegerOp → Int → Int → Int
  | .add, lhs, rhs => lhs + rhs
  | .mul, lhs, rhs => lhs * rhs

def IntegerOp.typeError : IntegerOp → RuntimeError
  | .add => .additionTypeError
  | .mul => .multiplicationTypeError

/-- Apply exact integer arithmetic after both operands have been read.
The other modeled values include None, functions and flat tuples. -/
def Value.binaryInt (op : IntegerOp) (left right : Value) : Except Failure Value :=
  match left, right with
  | .float64 _, _ | _, .float64 _ => .error .unsupportedFloatOperand
  | _, _ =>
    match left.asInt?, right.asInt? with
    | some lhs, some rhs => .ok (.int (op.eval lhs rhs))
    | _, _ => .error (.defined op.typeError)

abbrev Value.addInt := Value.binaryInt .add

abbrev Result := Except RuntimeError Value

/-- Exact integer floor division and its matching divisor-signed remainder. -/
inductive IntDivModOp where
  | floorDiv
  | modulo

def IntDivModOp.eval (op : IntDivModOp) (numerator divisor : Int) : Except RuntimeError Int :=
  if divisor = 0 then .error (.arithmetic .zeroDivisionError)
  else .ok (match op with
    | .floorDiv => numerator.fdiv divisor
    | .modulo => numerator.fmod divisor)

def trueDivideInt (numerator divisor : Int) : Except RuntimeError Silmaril.Numeric.Ieee754.F64.Finite :=
  (Core.Binary64.trueDivide numerator divisor).mapError fun
    | .zeroDivisionError => .arithmetic .zeroDivisionError
    | .overflowError => .overflowError

/-- Arithmetic used by an augmented assignment after both exact integer
operands have been saved. The divisor and shift errors retain their stock payloads. -/
inductive IntegerAugment where
  | add | sub | mul | trueDiv | floorDiv | modulo | pow
  | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  deriving Repr

def IntegerAugment.eval (op : IntegerAugment) (left right : Value) : Except Failure Value := do
  let .int lhs := left | throw .unsupportedAugmentedAssignment
  let .int rhs := right | throw .unsupportedAugmentedAssignment
  match op with
  | .add => return .int (IntegerOp.add.eval lhs rhs)
  | .sub => return .int (lhs - rhs)
  | .mul => return .int (IntegerOp.mul.eval lhs rhs)
  | .trueDiv =>
    (trueDivideInt lhs rhs).map .float64 |>.mapError fun
      | .arithmetic .zeroDivisionError => error .zeroDivisionError "division by zero"
      | .overflowError => error .overflowError "integer division result too large for a float"
      | other => .defined other
  | .floorDiv => divide .floorDiv "integer division or modulo by zero" lhs rhs
  | .modulo => divide .modulo "integer modulo by zero" lhs rhs
  | .bitAnd => return .int (Int.land lhs rhs)
  | .bitOr => return .int (Int.lor lhs rhs)
  | .bitXor => return .int (Int.xor lhs rhs)
  | .pow =>
    unless 0 ≤ rhs ∧ (lhs.natAbs.log2 + 1) * rhs.toNat ≤ 4096 do throw .unsupportedAugmentedAssignment
    return .int (lhs ^ rhs.toNat)
  | .shiftLeft | .shiftRight =>
    if rhs < 0 then throw (error .valueError "negative shift count")
    unless rhs ≤ 4096 do throw .unsupportedAugmentedAssignment
    return .int (match op with
      | .shiftLeft => lhs <<< rhs.toNat
      | _ => lhs >>> rhs.toNat)
where
  error (cls : ExceptionClass) (message : String) : Failure :=
    .defined (.raisedInstance (.message cls (Core.Text.ofString message)))
  divide (op : IntDivModOp) (message : String) (lhs rhs : Int) : Except Failure Value :=
    (op.eval lhs rhs).map .int |>.mapError fun _ => error .zeroDivisionError message

def floatDivisionResult
    (result : Except Core.Binary64.FloatDivisionError Silmaril.Numeric.Ieee754.F64.Finite) :
    Except Failure Silmaril.Numeric.Ieee754.F64.Finite :=
  result.mapError fun
    | .conversionOverflow => .defined .overflowError
    | .zeroDivisionError => .defined (.arithmetic .zeroDivisionError)
    | .nonfiniteResult => .unsupportedFloatOperand

def trueDivideFloat (operands : Core.Binary64.FloatOperands) : Except Failure Silmaril.Numeric.Ieee754.F64.Finite :=
  floatDivisionResult (Core.Binary64.divideFloat operands)

def floatDivMod (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands) :
    Except Failure Silmaril.Numeric.Ieee754.F64.Finite :=
  floatDivisionResult (op.eval operands)

def floatArithmeticResult
    (result : Except Core.Binary64.FloatArithmeticError Silmaril.Numeric.Ieee754.F64.Finite) :
    Except Failure Value :=
  result.map .float64 |>.mapError fun
    | .conversionOverflow => .defined .overflowError
    | .nonfiniteResult => .unsupportedFloatOperand

def mixedAdd (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite) : Except Failure Value :=
  floatArithmeticResult (Core.Binary64.mixedAdd integer floating)

def floatAdd (left right : Silmaril.Numeric.Ieee754.F64.Finite) : Except Failure Value :=
  (Core.Binary64.addFinite? left right).elim (.error .unsupportedFloatOperand) (.ok ∘ Value.float64)

def floatSub (operands : Core.Binary64.FloatOperands) : Except Failure Value :=
  floatArithmeticResult (Core.Binary64.subtract operands)

def floatMul (operands : Core.Binary64.FloatOperands) : Except Failure Value :=
  floatArithmeticResult (Core.Binary64.multiply operands)

/-- A shared heap with monotone cell allocation. Only addresses below
`next` denote allocated cells. An allocated cell may be unbound. -/
structure Heap where
  next : Nat
  contents : Nat → Option Value
  /-- Writes in the current module invocation, newest first. They share
  the reached state across frames without occupying heap addresses. -/
  globalWrites : List (String × Value)
  /-- Definition-time module prefixes of checked module keyword collectors.
  `none` records an unrepresented module name; `some ""` omits the prefix.
  These code rows are published only once per module execution. -/
  keywordOwners : List (CodeRef × Option String) := []

def Heap.empty : Heap := ⟨0, fun _ => none, [], []⟩

def Heap.writeGlobal (heap : Heap) (name : String) (value : Value) : Heap :=
  { heap with globalWrites := (name, value) :: heap.globalWrites }

def Heap.clearGlobalWrites (heap : Heap) : Heap := { heap with globalWrites := [] }

def Heap.lookupGlobal (heap : Heap) (base : String → Option Value) (name : String) : Option Value :=
  (heap.globalWrites.findSome? fun (key, value) => if name = key then some value else none).orElse (fun _ => base name)

def Heap.lookup (heap : Heap) (identity : CellId) : Option (Option Value) :=
  if identity.address < heap.next then some (heap.contents identity.address) else none

def Heap.reserve (heap : Heap) (count : Nat) : Heap :=
  { heap with next := heap.next + count, contents := fun address =>
      if address < heap.next then heap.contents address else none }

def Heap.write (heap : Heap) (identity : CellId) (value : Value) : Option Heap :=
  if identity.address < heap.next then
    some { heap with contents := fun address => if address = identity.address then some value else heap.contents address }
  else none

/-- Append one initialized slot using the same monotone frontier as
owned cells. The previous slots retain their contents and addresses. -/
def Heap.allocate (heap : Heap) (value : Value) : CellId × Heap :=
  let identity : CellId := ⟨heap.next⟩
  let reached := heap.reserve 1
  (identity, { reached with contents := fun address =>
    if address = identity.address then some value else reached.contents address })

/-- Allocate the reference and its witness in the existing heap. A copy of a
reference to another cell does not make that cell an instance. -/
def Heap.materializeStockObject (heap : Heap) : CellId × Heap :=
  heap.allocate (.stockObject ⟨heap.next⟩)

/-- Resolve stable class identity at its live cell. A saved alias may carry
an older overlay, but must agree on all creation metadata and hooks. -/
def Heap.liveClassDefinition (heap : Heap) (definition : LinkedClass) : Option LinkedClass :=
  match heap.lookup definition.identity with
  | some (some (.linkedClass stored)) =>
    if stored.withoutOwnedWrites = definition.withoutOwnedWrites then some stored else none
  | _ => none

/-- Observe the actual tuple payload, without reading or copying cell contents.
An allocated but unbound cell is still an exact member. -/
def Heap.closureCells? (heap : Heap) (identity : CellId) : Option (List CellId) := do
  let some (some (.closureTupleData cells)) := heap.lookup identity | none
  if !cells.isEmpty && cells.all (fun cell => decide (cell.address < heap.next)) then some cells else none

def Heap.hasAssertionTuple (heap : Heap) (actual : AssertionTuple) : Bool :=
  match heap.lookup actual.identity with
  | some (some (.assertionTuple stored)) => stored == actual
  | _ => false

def Heap.hasCollectedTuple (heap : Heap) (tuple : CollectedTuple) : Bool :=
  match heap.lookup tuple.identity with
  | some (some (.collectedTuple stored)) => stored == tuple
  | _ => false

def Heap.hasStockObject (heap : Heap) (identity : CellId) : Bool :=
  match heap.lookup identity with
  | some (some (.stockObject stored)) => decide (identity = stored)
  | _ => false

/-- Only the exact stock object and live cell witnesses are admitted. -/
def Value.readStockClass (heap : Heap) : Value → Except Failure Value
  | .stockObject identity =>
    if heap.hasStockObject identity then .ok .stockObjectClass else .error .unsupportedStockClassReceiver
  | .closureCell identity =>
    if identity.address < heap.next then .ok (.stockBuiltin .cellType) else .error .invalidClosureTuple
  | _ => .error .unsupportedStockClassReceiver

/-- Default inequality for two live exact stock instances. Subclass and
other rich comparisons are outside this operation's profile. -/
def Value.stockObjectNe (heap : Heap) : Value → Value → Except Failure Value
  | .stockObject left, .stockObject right =>
    if heap.hasStockObject left && heap.hasStockObject right then .ok (.bool (decide (left ≠ right)))
    else .error .unsupportedStockComparisonOperands
  | _, _ => .error .unsupportedStockComparisonOperands

/-- Only the nullary constructor allocates. The error retains the reached heap. -/
def Heap.callStockObject (heap : Heap) (arity : Nat) : Except RuntimeError Value × Heap :=
  match arity with
  | 0 =>
    let (identity, reached) := heap.materializeStockObject
    (.ok (.stockObject identity), reached)
  | count + 1 => (.error (.positionalArity 0 (count + 1)), heap)

/-- The namespace carries an address. Only the allocated slot carries the
entries, so rebinding or copying a handle does not copy the dictionary. -/
def Heap.materializeDictionary (heap : Heap) (display : List Core.Module.Dictionary.Entry) :
    Core.Module.Dictionary.Object × Heap :=
  let (cell, reached) := heap.allocate (.dictionaryData (Core.Module.Dictionary.build display))
  (⟨cell.address⟩, reached)

def Heap.dictionaryEntries? (heap : Heap) (object : Core.Module.Dictionary.Object) :
    Option (List Core.Module.Dictionary.Entry) :=
  match heap.lookup ⟨object.address⟩ with
  | some (some (.dictionaryData entries)) => some entries
  | _ => none

/-- Namespace lookup accepts both exact dictionary storage profiles.
Scalar-only operations still require the existing atom representation. -/
def Heap.namespaceDictionaryEntries? (heap : Heap) (object : Core.Module.Dictionary.Object) :
    Option (List Core.Module.Dictionary.NamespaceEntry) :=
  match heap.lookup ⟨object.address⟩ with
  | some (some (.namespaceDictionaryData entries)) => some entries
  | some (some (.dictionaryData entries)) => some (entries.map fun (key, value) => (key, .atom value))
  | _ => none

def Heap.readNamespaceValue (heap : Heap) : Core.Module.Dictionary.NamespaceValue → Except Failure Value
  | .atom value => .ok (Value.ofTupleElement value)
  | .dictionary object => .ok (.dictionary object)
  | .linkedClass address =>
    match heap.lookup ⟨address⟩ with
    | some (some (.linkedClass definition)) =>
      if definition.identity.address = address then .ok (.linkedClass definition)
      else .error .unsupportedClass
    | _ => .error .unsupportedClass
  | .emptyTuple => .ok (.tuple [])
  | .buildClass => .error .unsupportedClass

/-- Keep the scalar-only heap representation whenever all values fit it. -/
def namespaceDictionaryData (entries : List Core.Module.Dictionary.NamespaceEntry) : Value :=
  match entries.mapM (fun (key, value) => (value.atom?).map (key, ·)) with
  | some entries => .dictionaryData entries
  | none => .namespaceDictionaryData entries

/-- Validate the original allocation witness and read the current flat list.
Aliased names keep the same witness after a write. -/
def Heap.flatListContents? (heap : Heap) (object : FlatList) :
    Option (List Core.Module.TupleDispatch.Element) :=
  match heap.lookup ⟨object.address⟩ with
  | some (some (.flatList stored)) =>
    if stored = object then some stored.contents else none
  | some (some (.flatListData origin contents)) =>
    if origin = object then some contents else none
  | _ => none

/-- Read current list contents without replacing a saved child reference by
a snapshot. Mutations keep the original allocation witness at the same address. -/
def Heap.listMembers? (heap : Heap) (object : FlatList) : Option (List ListMember) :=
  match heap.lookup ⟨object.address⟩ with
  | some (some (.nestedListData origin contents)) =>
    if origin = object then some contents else none
  | _ => (heap.flatListContents? object).map (List.map .atom)

def ListMember.value : ListMember → Value
  | .atom item => Value.ofTupleElement item
  | .list child => .flatList child

def listData (origin : FlatList) (members : List ListMember) : Value :=
  match members.mapM ListMember.atom? with
  | some atoms => .flatListData origin atoms
  | none => .nestedListData origin members

def Heap.dictionaryView? (heap : Heap) (identity : CellId) :
    Option (Core.Module.Dictionary.ViewKind × Core.Module.Dictionary.Object) :=
  match heap.lookup identity with
  | some (some (.dictionaryViewData kind receiver)) => some (kind, receiver)
  | _ => none

/-- A view stores its kind and receiver. Its elements come from the
dictionary entries in the reached heap. -/
def Heap.dictionaryViewMembers? (heap : Heap) (identity : CellId) :
    Option (List Core.Module.StockSet.Member) := do
  let (kind, receiver) ← heap.dictionaryView? identity
  let entries ← heap.dictionaryEntries? receiver
  return entries.map fun (key, value) =>
    match kind with
    | .keys => .atom key
    | .values => .atom value
    | .items => .tuple [key, value]

/-- Keys and items views have set equality over the current entries. -/
def Heap.dictionarySetMembers? (heap : Heap) (identity : CellId) :
    Option (List Core.Module.StockSet.Member) := do
  let (kind, _) ← heap.dictionaryView? identity
  match kind with
  | .keys | .items => heap.dictionaryViewMembers? identity
  | .values => none

def Heap.stockSetMembers? (heap : Heap) (identity : CellId) :
    Option (List Core.Module.StockSet.Member) :=
  match heap.lookup identity with
  | some (some (.stockSetData members)) => some members
  | _ => none

/-- Validate the live handle before testing emptiness. -/
def Heap.dictionaryTruth? (heap : Heap) (object : Core.Module.Dictionary.Object) : Option Bool :=
  ((heap.dictionaryEntries? object).map (!·.isEmpty)).orElse fun _ =>
    (heap.namespaceDictionaryEntries? object).map (!·.isEmpty)

/-- The only native string-subclass allocation currently admitted carries
empty text. Check the original class and object identities before exposing
this implied immutable payload; the mutable dictionary is separate. -/
def Heap.emptyStrPayload? (heap : Heap) (handle : LinkedInstance) : Option Core.Text := do
  let some (.linkedInstanceData live _) ← heap.lookup handle.identity | none
  let some (.linkedClass owner) ← heap.lookup handle.classId | none
  if live == handle && owner.identity == handle.classId && owner.emptyStrProfile then
    some (Core.Text.ofString "") else none

def Value.checkedStockTruth (heap : Heap) : Value → Except Failure Bool
  | .dictionary object =>
    (heap.dictionaryTruth? object).elim (.error .unsupportedDictionaryOperand) .ok
  | .text contents => .ok contents.truth
  | .bytes contents => .ok (!contents.isEmpty)
  | .linkedInstance handle => ((heap.emptyStrPayload? handle).map Core.Text.truth).elim
      (.error .unsupportedPreparedCall) .ok
  | value => (value.scalar?.map Core.Module.Value.truth).elim (.error .unsupportedPreparedCall) .ok

def invokeStockBool {Input : Type} (heap : Heap) (project : Input → Option Value)
    (arguments : List Input) : Except Failure Value :=
  match arguments with
  | [] => .ok (.bool false)
  | [input] =>
    match project input with
    | some value => (value.checkedStockTruth heap).map .bool
    | none => .error .unsupportedPreparedCall
  | _ =>
    .error (.defined (.raisedInstance (.message .typeError
      (Core.Text.ofString s!"bool expected at most 1 argument, got {arguments.length}"))))

/-- Membership uses the same flat-key projection and equality as indexed
reads and writes. A live exact dictionary key has a defined TypeError. -/
def Heap.dictionaryMembership (heap : Heap) (object : Core.Module.Dictionary.Object)
    (key : Value) : Except Failure (Core.Module.Dictionary.Atom × Bool) := do
  let some entries := heap.dictionaryEntries? object | throw .unsupportedDictionaryOperand
  match key.tupleElement? with
  | some atom => return (atom, (Core.Module.Dictionary.lookup entries atom).isSome)
  | none =>
    match key with
    | .dictionary keyObject =>
      if (heap.dictionaryEntries? keyObject).isSome then
        throw (.defined (.raisedInstance (.message .typeError (Core.Text.ofString "unhashable type: 'dict'"))))
      else throw .unsupportedDictionaryOperand
    | _ => throw .unsupportedDictionaryOperand

def evalDictionaryMembership (heap : Heap) (negated : Bool) (key receiver : Value) :
    Except Failure Value := do
  let .dictionary object := receiver | throw .unsupportedDictionaryOperand
  let (_, found) ← heap.dictionaryMembership object key
  return .bool (found != negated)

def assertDictionaryMembership (heap : Heap) (expected : Bool)
    (key : Value) (object : Core.Module.Dictionary.Object) : Except Failure Value := do
  let (atom, found) ← heap.dictionaryMembership object key
  if found = expected then return .none
  else throw (.defined (.raisedInstance (.assertionDictionaryPair atom object)))

/-- Compare the live dictionary payloads through the common dictionary rule. -/
def Heap.compareDictionaries (heap : Heap) (left right : Core.Module.Dictionary.Object) :
    Except Failure Unit :=
  match heap.dictionaryEntries? left, heap.dictionaryEntries? right with
  | some lhs, some rhs =>
    if Core.Module.Dictionary.equalContents lhs rhs then .ok ()
    else .error (.defined (.unequalDictionaries lhs rhs))
  | _, _ => .error .unsupportedEqualityOperands

/-- The linked equality helper admits the stock class pair and the existing
exact integer comparison. The result is shared with the seeded helper. -/
def assertEqualIntegers (left right : Int) : Except RuntimeError Unit :=
  if left = right then .ok () else .error (.unequalIntegers left right)

def assertEqualStockClass : Except RuntimeError Unit := .ok ()

def Value.stockClass? : Value → Option StockClass
  | .stockObjectClass => some .object
  | .stockListClass => some .list
  | _ => Option.none

def assertEqualStockClasses (left right : StockClass) : Except Failure Value :=
  if left = right then .ok .none
  else .error (.defined (.raisedInstance (.assertionStockClassPair left right)))

/-- Compare reached children by identity or by their live flat contents.
Comparisons between distinct deeper children are outside this profile. -/
def Heap.listMemberEqual (heap : Heap) : ListMember → ListMember → Except Failure Bool
  | .atom lhs, .atom rhs => .ok (lhs.equal rhs)
  | .list lhs, .list rhs => do
    if lhs = rhs then
      if (heap.listMembers? lhs).isSome then return true else throw .unsupportedEqualityOperands
    let some left := heap.flatListContents? lhs | throw .unsupportedEqualityOperands
    let some right := heap.flatListContents? rhs | throw .unsupportedEqualityOperands
    return left.isEqv right Core.Module.TupleDispatch.Element.equal
  | _, _ => .ok false

def Heap.compareListMembers (heap : Heap) : List ListMember → List ListMember → Except Failure Bool
  | [], [] => .ok true
  | left :: ls, right :: rs => do
    if ← heap.listMemberEqual left right then heap.compareListMembers ls rs else pure false
  | _, _ => .ok false

def Heap.listEqual (heap : Heap) (left right : FlatList) : Except Failure Bool := do
  let some lhs := heap.listMembers? left | throw .unsupportedEqualityOperands
  let some rhs := heap.listMembers? right | throw .unsupportedEqualityOperands
  if left = right then return true
  if lhs.length != rhs.length then return false
  heap.compareListMembers lhs rhs

def Heap.compareFlatLists (heap : Heap) (left right : FlatList) : Except Failure Unit := do
  if ← heap.listEqual left right then return ()
  else throw (.defined (.raisedInstance (.assertionListPair ⟨left.address⟩ ⟨right.address⟩)))

def assertEqualSetMembers (left right : CellId)
    (first second : Option (List Core.Module.StockSet.Member)) : Except Failure Value := do
  let some lhs := first | throw .unsupportedEqualityOperands
  let some rhs := second | throw .unsupportedEqualityOperands
  if Core.Module.StockSet.equalContents lhs rhs then return .none
  else throw (.defined (.raisedInstance (.assertionSetPair left right)))

def assertEqualNumeric (left right : Core.Binary64.NumericOperand) : Except Failure Value :=
  if left.equal right then .ok .none
  else .error (.defined (.raisedInstance (.assertionNumericPair left right)))

def invokeAssertEqual (heap : Heap) (arguments : List Value) : Except Failure Value :=
  match arguments with
  | [.int left, .int right] =>
    (assertEqualIntegers left right).map (fun _ => Value.none) |>.mapError .defined
  | [.float64 left, .float64 right] => assertEqualNumeric (.float64 left) (.float64 right)
  | [.float64 left, .int right] => assertEqualNumeric (.float64 left) (.integer right)
  | [.int left, .float64 right] => assertEqualNumeric (.integer left) (.float64 right)
  | [.dictionary left, .dictionary right] => (heap.compareDictionaries left right).map fun _ => .none
  | [.flatList left, .flatList right] => (heap.compareFlatLists left right).map fun _ => .none
  | [.stockSet left, .stockSet right] =>
    assertEqualSetMembers left right (heap.stockSetMembers? left) (heap.stockSetMembers? right)
  | [.dictionaryView left, .stockSet right] =>
    assertEqualSetMembers left right (heap.dictionarySetMembers? left) (heap.stockSetMembers? right)
  | [.stockSet left, .dictionaryView right] =>
    assertEqualSetMembers left right (heap.stockSetMembers? left) (heap.dictionarySetMembers? right)
  | [left, right] =>
    match left.stockClass?, right.stockClass? with
    | some lhs, some rhs => assertEqualStockClasses lhs rhs
    | _, _ => .error .unsupportedEqualityOperands
  | _ => .error (.defined (.positionalArity 2 arguments.length))

/-- The pinned truth helpers use the Boolean itself as their assertion payload. -/
def assertBoolean (expected value : Bool) : Except RuntimeError Unit :=
  if value = expected then .ok () else .error (.assertionBoolean value)

def invokeAssertBoolean (heap : Heap) (expected : Bool) (arguments : List Value) : Except Failure Value :=
  match arguments with
  | [.bool value] => (assertBoolean expected value).map (fun _ => Value.none) |>.mapError .defined
  | [.dictionary object] => do
    let truth ← (Value.dictionary object).checkedStockTruth heap
    if truth = expected then return .none
    else throw (.defined (.raisedInstance (.assertionDictionary object)))
  | [_] => .error .unsupportedPreparedCall
  | _ => .error (.defined (.positionalArity 1 arguments.length))

/-- The unary stock query recognizes a live exact object or flat list.
The three argument constructor is outside this profile. -/
def invokeStockType {Input : Type} (heap : Heap) (project : Input → Option Value)
    (arguments : List Input) : Except Failure Value :=
  match arguments with
  | [value] =>
    match project value with
    | some (.stockObject identity) =>
      if heap.hasStockObject identity then .ok .stockObjectClass else .error .unsupportedPreparedCall
    | some (.flatList object) =>
      if (heap.listMembers? object).isSome then .ok .stockListClass else .error .unsupportedPreparedCall
    | some (.bytes _) => .ok (.stockBuiltin .bytes)
    | _ => .error .unsupportedPreparedCall
  | [_, _, _] => .error .unsupportedPreparedCall
  | _ => .error (.defined (.typeArity arguments.length))

/-- CPython 3.13.5's exact stock object has no instance dictionary and all
of its stock attributes start with two underscores. This profile checks
the stock class attribute and recognizes missing names outside that prefix. -/
def stockHasattrName (name : Core.Text) : Option Bool :=
  if name = Core.Text.ofString "__class__" then some true
  else if [95, 95].isPrefixOf name.points then none
  else some false

def stockMissingAttributeMessage (name : String) : Core.Text :=
  Core.Text.ofString s!"'object' object has no attribute '{name}' and no __dict__ for setting new attributes"

/-- Delay the profile check until both assignment operands have resolved.
For a live exact stock object, a checked missing attribute cannot be added. -/
def Value.rejectStockAttributeStore (heap : Heap) (name : String) : Value → Failure
  | .stockObject identity =>
    if heap.hasStockObject identity && stockHasattrName (Core.Text.ofString name) == some false then
      .defined (.raisedInstance (.message .attributeError (stockMissingAttributeMessage name)))
    else .unsupportedStockAttributeStore
  | _ => .unsupportedStockAttributeStore

/-- A live exact stock object also lacks an instance dictionary. -/
def stockHasattrQuery (name : Core.Text) : Option Bool :=
  if name = Core.Text.ofString "__dict__" then some false else stockHasattrName name

/-- Argument evaluation has already completed. CPython validates the name
before querying the receiver. Exact integer names have a defined TypeError. -/
def invokeStockHasattr (heap : Heap) (arguments : List Value) : Except Failure Value :=
  match arguments with
  | [_, .int _] => .error (.defined .integerAttributeName)
  | [.stockObject identity, .text name] =>
    if heap.hasStockObject identity then
      (stockHasattrQuery name).elim (.error .unsupportedPreparedCall) (fun result => .ok (.bool result))
    else .error .unsupportedPreparedCall
  | [_, _] => .error .unsupportedPreparedCall
  | _ => .error (.defined (.positionalArity 2 arguments.length))

def assertFailError (message : Core.Text) : RuntimeError :=
  .raisedInstance (.message .assertionError message)

/-- The checked stock string conversion is shared by the closure and seeded paths. -/
def Value.stockStr? : Value → Option Core.Text
  | .text value => some value
  | .exceptionInstance value => value.stockStr?
  | value => value.scalar?.bind stockScalarStr?

/-- Retain a reached assertion message in the existing value profile. Scalars
keep their exact tags, and a checked dictionary keeps its live reference.
Unsupported objects are not stringified or admitted as exceptions. -/
def Value.assertionArgument? (heap : Heap) : Value → Option ExceptionInstance
  | .text message => some (.message .assertionError message)
  | .dictionary object => (heap.dictionaryEntries? object).map fun _ => .assertionDictionary object
  | value => value.scalar?.map ExceptionInstance.assertionScalar

def assertTextContains (needle haystack : Core.Text) : Except RuntimeError Unit :=
  if needle.points <:+: haystack.points then .ok ()
  else .error (.raisedInstance (.assertionTextPair needle haystack))

/-- The Boolean encodings are exact. This profile observes float values
and cross-type identity without assigning a float object identity. -/
def floatOfBool (value : Bool) : Silmaril.Numeric.Ieee754.F64.Finite :=
  if value then ⟨Silmaril.Numeric.Ieee754.F64.one, by decide⟩
  else ⟨Silmaril.Numeric.Ieee754.F64.zero, by decide⟩

def invokeStockFloat {Input : Type} (project : Input → Option Value) :
    List Input → Except Failure Value
  | [] => .ok (.float64 (floatOfBool false))
  | [input] =>
    match project input with
    | some (.bool value) => .ok (.float64 (floatOfBool value))
    | some .none => .error (.defined (.raisedInstance (.message .typeError
        (Core.Text.ofString "float() argument must be a string or a real number, not 'NoneType'"))))
    | _ => .error .unsupportedPreparedCall
  | arguments => .error (.defined (.raisedInstance (.message .typeError
      (Core.Text.ofString s!"float expected at most 1 argument, got {arguments.length}"))))

/-- Distinct exact tags suffice for these identity tests, even when the
objects compare equal numerically. -/
def invokeAssertIsNot : List Value → Except Failure Value
  | [.float64 _, .bool _] | [.bool _, .float64 _]
  | [.int _, .bool _] | [.bool _, .int _] => .ok .none
  | _ => .error .unsupportedPreparedCall

/-- Evaluate one already-prepared input in the closed text profile. The
admitted text has no namespace reads or writes. -/
def invokeStockEval {Input : Type} (project : Input → Option Value)
    (arguments : List Input) : Except Failure Value :=
  let typeError (message : String) := Failure.defined
    (.raisedInstance (.message .typeError (Core.Text.ofString message)))
  match arguments with
  | [] => .error (typeError "eval() takes at least 1 positional argument (0 given)")
  | [source] =>
    match project source with
    | some (.text text) =>
      match Core.EvalText.check text with
      | some (.integer value) => .ok (.int (Int.ofNat value))
      | some (.invalidSemicolon line offset) => .error (.defined (.raisedInstance (.invalidEvalSyntax line offset)))
      | none => .error .unsupportedPreparedCall
    | some (.int _) | some (.bool _) | some (.float64 _) | some .none =>
      .error (typeError "eval() arg 1 must be a string, bytes or code object")
    | _ => .error .unsupportedPreparedCall
  | _ =>
    if arguments.length > 3 then
      .error (typeError s!"eval() takes at most 3 arguments ({arguments.length} given)")
    else .error .unsupportedPreparedCall

/-- Exact ready CPython 3.13.5 class tokens with stock metatype `type`
and no `tp_new`, in the checked nullary call profile. This witness is
independent of base eligibility and never consults a receiver's name. -/
def StockBuiltin.nullaryInstantiationError? (builtin : StockBuiltin) : Option RuntimeError :=
  let noNew (name : String) := RuntimeError.raisedInstance
    (.message .typeError (Core.Text.ofString s!"cannot create '{name}' instances"))
  match builtin with
  | .generatorType => some (noNew "generator")
  | .builtinFunctionType => some (noNew "builtin_function_or_method")
  | .frameType => some (noNew "frame")
  | _ => none

/-- Exact nullary failures of reached CPython 3.13.5 constructor wrappers.
The argument parser rejects before any conversion or native instance allocation;
this is not the metatype's missing-`tp_new` check. -/
def StockBuiltin.nullarySignatureError? (builtin : StockBuiltin) : Option RuntimeError :=
  let message := match builtin with
    | .tracebackType => some "traceback() missing required argument 'tb_next' (pos 1)"
    | .functionType => some "function() missing required argument 'code' (pos 1)"
    | .methodType => some "method expected 2 arguments, got 0"
    | _ => none
  message.map fun text => .raisedInstance (.message .typeError (Core.Text.ofString text))

/-- Native callable operations that read the heap without changing it. -/
def NativeCallable.invokePure (heap : Heap) (arguments : List Value) : NativeCallable → Except Failure Value
  | .stockType => invokeStockType heap some arguments
  | .assertEqual => invokeAssertEqual heap arguments
  | .assertIs =>
    match arguments with
    | [.none, .none] => .ok .none
    | [.bool left, .bool right] =>
      if left = right then .ok .none
      else .error (.defined (.raisedInstance (.assertionBooleanPair left right)))
    | _ => .error .unsupportedPreparedCall
  | .assertIsNot => invokeAssertIsNot arguments
  | .assertTrue => invokeAssertBoolean heap true arguments
  | .assertFalse => invokeAssertBoolean heap false arguments
  | .assertFail =>
    match arguments with
    | [] => .error (.defined (assertFailError (Core.Text.ofString "")))
    | [.text message] => .error (.defined (assertFailError message))
    | _ => .error .unsupportedPreparedCall
  | .stockHasattr => invokeStockHasattr heap arguments
  | .stockBool => invokeStockBool heap some arguments
  | .stockStr =>
    match arguments with
    | [] => .ok (.text (Core.Text.ofString ""))
    | [value] => value.stockStr?.elim (.error .unsupportedPreparedCall) (fun text => .ok (.text text))
    | _ => .error .unsupportedPreparedCall
  | .assertIn =>
    match arguments with
    | [key, .dictionary object] => assertDictionaryMembership heap true key object
    | [.text needle, .text haystack] =>
      (assertTextContains needle haystack).map (fun _ => Value.none) |>.mapError .defined
    | _ => .error .unsupportedPreparedCall
  | .assertNotIn =>
    match arguments with
    | [key, .dictionary object] => assertDictionaryMembership heap false key object
    | _ => .error .unsupportedPreparedCall
  | .stockBuiltin .float => invokeStockFloat some arguments
  | .stockBuiltin .eval => invokeStockEval some arguments
  | .stockBuiltin builtin =>
    match arguments with
    | [] => match builtin.nullaryInstantiationError?.orElse (fun _ => builtin.nullarySignatureError?) with
      | some error => .error (.defined error)
      | none => .error .unsupportedPreparedCall
    | _ :: _ => .error .unsupportedPreparedCall
  | .generatorFunction _ | .stockObject | .stockIsinstance | .stockList | .stockDict | .stockSet | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaises _ | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .classMethodAccess _ => .error .unsupportedPreparedCall

def Value.truth (value : Value) (heap : Heap) : Bool :=
  match value with
  | .none => false
  | .int value => decide (value ≠ 0)
  | .bool value => value
  | .float64 value => !value.val.isZero
  | .text value => value.truth
  | .bytes contents => !contents.isEmpty
  | .linkedInstance handle => ((heap.emptyStrPayload? handle).map Core.Text.truth).getD true
  | .localModule _ | .exceptionClass _ | .exceptionInstance _ | .function _ | .generatorFunction _ | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _
  | .classMethod _ | .classMethodAccess _ | .boundMethod _ | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => true
  | .tuple items => !items.isEmpty
  | .functionTuple .. => true
  | .tupleObject object => !object.contents.isEmpty
  | .collectedTuple _ | .listPairTuple _ => true
  | .assertionTuple actual => !actual.members.isEmpty
  | .closureTuple identity => (heap.closureCells? identity).isSome
  | .closureCell identity => decide (identity.address < heap.next)
  | .closureTupleData _ => false
  | .dictionary object => (heap.dictionaryTruth? object).getD false
  | .tupleIterator _ | .listIterator _ | .rangeRef .iterator _ | .liveIterator _ => true
  | .rangeRef .value identity =>
    match heap.contents identity.address with
    | some (.rangeState .value cursor) => cursor.advance.isSome
    | _ => false
  | .exceptionTypeTuple classes => !classes.isEmpty
  | .updateSequence value => !value.items.isEmpty
  | .flatList object => (heap.listMembers? object).any (!·.isEmpty)
  | .flatListData .. | .nestedListData .. => false
  | .dictionaryView identity => (heap.dictionaryViewMembers? identity).any (!·.isEmpty)
  | .stockSet identity => (heap.stockSetMembers? identity).any (!·.isEmpty)
  | .dictionaryViewData .. | .stockSetData _ | .dictionaryData .. | .namespaceDictionaryData _ | .linkedInstanceData .. | .tupleIteratorData _ | .listIteratorData _ | .rangeState .. | .liveIteratorData _ => false

def dictionaryFailure : Core.Module.Dictionary.Failure → Failure
  | .missingName name => .defined (.nameError name)
  | .clearArity actual => .defined (.positionalArity 0 actual)
  | .unsupported => .unsupportedDictionaryOperand

def evalDictionaryGet (heap : Heap) (globals : String → Option Value)
    (test : Core.Module.Dictionary.Get) : Except Failure Value :=
  (test.eval (fun name => (globals name).map Value.dictionaryRead) heap.dictionaryEntries?).map
    Value.ofTupleElement |>.mapError dictionaryFailure

/-- A compact entry spine has no tombstones. Deletion while a key
cursor is attached is outside its profile, even if the key is reinserted
later at the same apparent position. -/
def Heap.hasAttachedKeyCursor (heap : Heap) (object : Core.Module.Dictionary.Object) : Bool :=
  (List.range heap.next).any fun address =>
    match heap.contents address with
    | some (.liveIteratorData (.dictionary receiver _ _)) => decide (receiver = object)
    | _ => false

def clearDictionary (heap : Heap) (globals : String → Option Core.Module.Dictionary.ReadValue)
    (call : Core.Module.Dictionary.Clear) : Except Core.Module.Dictionary.Failure Heap := do
  let object ← call.prepare globals heap.dictionaryEntries?
  if (heap.dictionaryEntries? object).any (!·.isEmpty) && heap.hasAttachedKeyCursor object then
    throw .unsupported
  let some reached := heap.write ⟨object.address⟩ (.dictionaryData []) | throw .unsupported
  return reached

inductive TupleWitness where
  | allocated
  | origin
  deriving DecidableEq

/-- Validate the contents of a nonempty tuple descriptor against either
kind of slot used by module tuple preparation. -/
def Heap.tupleWitness? (heap : Heap) : Core.Module.TupleDispatch.Object → Option TupleWitness
  | descriptor@⟨some address, first :: rest⟩ =>
    match heap.lookup ⟨address⟩ with
    | some (some (.tuple stored)) => if stored = first :: rest then some .allocated else none
    | some (some (.tupleObject saved)) => if saved = descriptor then some .origin else none
    | _ => none
  | _ => none

/-- Read exact flat tuple contents. Heap-backed descriptors require their
witness, and the canonical empty tuple needs no allocation. -/
def Heap.flatTupleContents? (heap : Heap) (value : Value) : Option (List Core.Module.TupleDispatch.Element) := do
  let contents ← match value with
    | .tuple contents => some contents
    | .tupleObject ⟨none, []⟩ => some []
    | .tupleObject object => (heap.tupleWitness? object).map fun _ => object.contents
    | _ => none
  if contents.any (fun | .intTuple .. => true | _ => false) then none else some contents

/-- Save a positive witness for the evaluated constant. Its heap slot
records the descriptor itself, so it is distinct from a fresh-object slot
holding a tuple payload. Two such witnesses may refer to one Python constant. -/
def Heap.saveTupleOrigin (heap : Heap) (head : Core.Module.TupleDispatch.Element) (tail : List Core.Module.TupleDispatch.Element) :
    Core.Module.TupleDispatch.Object × Heap :=
  let descriptor : Core.Module.TupleDispatch.Object := ⟨some heap.next, head :: tail⟩
  (descriptor, (heap.allocate (.tupleObject descriptor)).2)

/-- Materialize a new exact tuple. The empty tuple keeps its canonical
representation and needs no allocation. -/
def Heap.materializeFreshTuple (heap : Heap) (contents : List Core.Module.TupleDispatch.Element) : Value × Heap :=
  match contents with
  | [] => (.tuple [], heap)
  | _ :: _ =>
    let (reference, reached) := heap.allocate (.tuple contents)
    (.tupleObject ⟨some reference.address, contents⟩, reached)

/-- A display with a live item read builds a fresh object. A closed
nonempty display can save its origin when identity is observed. Empty
tuples need no heap slot. -/
def Heap.materializeModuleTuple (heap : Heap) (items : List GlobalTupleItem)
    (contents : List Core.Module.TupleDispatch.Element) (trackClosed : Bool := false) : Value × Heap :=
  match contents with
  | [] => (.tuple [], heap)
  | head :: tail =>
    if items.any GlobalTupleItem.isRead then heap.materializeFreshTuple contents
    else if trackClosed then
      let (descriptor, reached) := heap.saveTupleOrigin head tail
      (.tupleObject descriptor, reached)
    else (.tuple contents, heap)

structure Frame (layout : Layout) where
  locals : Fin layout.locals → Option Value
  owned : Fin layout.owned → CellId
  captures : Fin layout.captures → CellId

variable {layout : Layout}

/-- Allocate owned cells in slot order. Incoming captures keep their identities. -/
def Frame.fresh (heap : Heap) (captures : Fin layout.captures → CellId) : Heap × Frame layout :=
  (heap.reserve layout.owned,
    ⟨fun _ => none, fun slot => ⟨heap.next + slot.val⟩, captures⟩)

def Function.freshFrame (fn : Function) (heap : Heap) : Heap × Frame fn.code.layout :=
  Frame.fresh heap fn.captures.get

def Frame.captureCell (frame : Frame layout) : CaptureSlot layout → CellId
  | .owned index => frame.owned index
  | .forwarded index => frame.captures index

/-- Use the child's index order and retain each selected parent identity. -/
def Frame.closure (frame : Frame layout) (code : CodeRef)
    (select : Fin code.layout.captures → CaptureSlot layout) : Function :=
  ⟨code, Vector.ofFn (frame.captureCell ∘ select), none, none, none⟩

def Heap.read (heap : Heap) (identity : CellId) (unbound : RuntimeError) : Except Failure Value :=
  match heap.lookup identity with
  | none => .error (.danglingCell identity)
  | some none => .error (.defined unbound)
  | some (some value) => .ok value

def Frame.read (frame : Frame layout) (heap : Heap) : Slot layout → Except Failure Value
  | .local index =>
    match frame.locals index with
    | none => .error (.defined (.unboundLocal index.val))
    | some value => .ok value
  | .owned index => heap.read (frame.owned index) (.unboundOwned index.val)
  | .capture index => heap.read (frame.captures index) (.unboundCapture index.val)

def Frame.writeCell (frame : Frame layout) (heap : Heap) (identity : CellId)
    (value : Value) : Except Failure (Heap × Frame layout) :=
  match heap.write identity value with
  | none => .error (.danglingCell identity)
  | some heap' => .ok (heap', frame)

def Frame.write (frame : Frame layout) (heap : Heap) (slot : Slot layout)
    (value : Value) : Except Failure (Heap × Frame layout) :=
  match slot with
  | .local index =>
    .ok (heap, { frame with locals := fun slot => if slot = index then some value else frame.locals slot })
  | .owned index => frame.writeCell heap (frame.owned index) value
  | .capture index => frame.writeCell heap (frame.captures index) value

end Silmaril.Languages.Python.Core.Closure

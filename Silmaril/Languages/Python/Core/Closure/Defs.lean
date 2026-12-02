module

public import Silmaril.Languages.Python.Core.Binary64.Defs
public import Silmaril.Languages.Python.Core.Module.Dictionary.Defs
public import Silmaril.Languages.Python.Core.Text.Defs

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
  deriving DecidableEq, Repr

/-- Import a compiler-produced capture list in its existing order. -/
def Function.ofCaptureList (code : CodeRef) (captures : List CellId)
    (size : captures.length = code.layout.captures) : Function :=
  ⟨code, ⟨captures.toArray, by simpa using size⟩⟩

inductive ExceptionClass where
  | exception
  | assertionError
  | attributeError
  | keyError
  | nameError
  | unboundLocalError
  | typeError
  | valueError
  | zeroDivisionError
  | overflowError
  | runtimeError
  | stopIteration
  deriving DecidableEq, Repr

/-- The ancestry relation of the represented stock classes. -/
def ExceptionClass.catches (expected actual : ExceptionClass) : Prop :=
  expected = .exception ∨ expected = actual ∨ (expected = .nameError ∧ actual = .unboundLocalError)

instance (expected actual : ExceptionClass) : Decidable (expected.catches actual) := by
  unfold ExceptionClass.catches
  infer_instance

/-- Exact stock exception payloads for the checked raise forms. -/
inductive ExceptionInstance where
  | empty (kind : ExceptionClass)
  | text (message : Core.Text)
  | message (kind : ExceptionClass) (value : Core.Text)
  /-- An AssertionError whose sole argument is a pair of exact strings. -/
  | assertionTextPair (left right : Core.Text)
  /-- A fresh tuple-iterator exception with a witnessed absent context. The
  live heap slot is required to observe that context. -/
  | unchainedStopIteration (identity : CellId)
  deriving DecidableEq, Repr

def ExceptionInstance.classify : ExceptionInstance → ExceptionClass
  | .empty kind => kind
  | .text _ => .exception
  | .message kind _ => kind
  | .assertionTextPair .. => .assertionError
  | .unchainedStopIteration _ => .stopIteration

/-- Exact BaseException string conversion for empty payloads and a single
string argument. KeyError and tuple arguments require Python repr. -/
def ExceptionInstance.stockStr? : ExceptionInstance → Option Core.Text
  | .empty _ | .unchainedStopIteration _ => some (Core.Text.ofString "")
  | .text payload => some payload
  | .message .keyError _ | .assertionTextPair .. => none
  | .message _ payload => some payload

/-- Immutable class data for the ordinary linked class profile. The heap
contains the same value at its identity while references can be copied. -/
structure LinkedClass where
  identity : CellId
  name : String
  moduleName : Core.Text
  base : Option CellId
  attributes : List (String × Core.Module.TupleDispatch.Element)
  method : Option (String × Function) := none
  deriving DecidableEq, Repr

/-- A copied instance reference carries only its stable identity and class. -/
structure LinkedInstance where
  identity : CellId
  classId : CellId
  deriving DecidableEq, Repr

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

inductive Value where
  | none
  | int (value : Int)
  | bool (value : Bool)
  | float64 (value : Silmaril.Numeric.Ieee754.F64.Finite)
  | text (value : Core.Text)
  | exceptionClass (kind : ExceptionClass)
  | exceptionInstance (value : ExceptionInstance)
  | function (value : Function)
  | tuple (items : List Core.Module.TupleDispatch.Element)
  | tupleObject (object : Core.Module.TupleDispatch.Object)
  | dictionary (object : Core.Module.Dictionary.Object)
  | dictionaryData (entries : List Core.Module.Dictionary.Entry)
  | stockObjectClass
  | stockTypeClass
  | stockObject (identity : CellId)
  | linkedClass (value : LinkedClass)
  | linkedInstance (value : LinkedInstance)
  | boundMethod (value : BoundMethod)
  /-- Stored only at the instance's identity. No dictionary denotes a lazy empty namespace. -/
  | linkedInstanceData (instanceValue : LinkedInstance) (dictionary : Option Core.Module.Dictionary.Object)
  | assertEqualHelper
  | assertRaisesHelper (onReturn : Option String)
  | assertTrueHelper
  | assertFalseHelper
  | assertFailHelper
  | stockHasattr
  | stockIsinstance
  | stockStrClass
  | assertInHelper
  | stockIterator (operation : IteratorOperation)
  | boundIteratorNext (receiver : CellId)
  | boundDictionaryClear (receiver : Core.Module.Dictionary.Object)
  | tupleIterator (identity : CellId)
  /-- Remaining items, stored only in the iterator's heap slot. -/
  | tupleIteratorData (remaining : List Core.Module.TupleDispatch.Element)
  deriving Repr

inductive NativeCallable where
  | linkedClass (value : LinkedClass)
  | linkedInstance (value : LinkedInstance)
  | boundMethod (value : BoundMethod)
  | stockObject
  | stockType
  | assertEqual
  | assertRaises (onReturn : Option String)
  | assertTrue
  | assertFalse
  | assertFail
  | stockHasattr
  | stockIsinstance
  | stockStr
  | assertIn
  | stockIterator (operation : IteratorOperation)
  | boundIteratorNext (receiver : CellId)
  | boundDictionaryClear (receiver : Core.Module.Dictionary.Object)

def NativeCallable.value : NativeCallable → Value
  | .linkedClass value => .linkedClass value
  | .linkedInstance value => .linkedInstance value
  | .boundMethod value => .boundMethod value
  | .stockObject => .stockObjectClass
  | .stockType => .stockTypeClass
  | .assertEqual => .assertEqualHelper
  | .assertRaises onReturn => .assertRaisesHelper onReturn
  | .assertTrue => .assertTrueHelper
  | .assertFalse => .assertFalseHelper
  | .assertFail => .assertFailHelper
  | .stockHasattr => .stockHasattr
  | .stockIsinstance => .stockIsinstance
  | .stockStr => .stockStrClass
  | .assertIn => .assertInHelper
  | .stockIterator operation => .stockIterator operation
  | .boundIteratorNext receiver => .boundIteratorNext receiver
  | .boundDictionaryClear receiver => .boundDictionaryClear receiver

def Value.nativeCallable? : Value → Option NativeCallable
  | .linkedClass value => some (.linkedClass value)
  | .linkedInstance value => some (.linkedInstance value)
  | .boundMethod value => some (.boundMethod value)
  | .stockObjectClass => some .stockObject
  | .stockTypeClass => some .stockType
  | .assertEqualHelper => some .assertEqual
  | .assertRaisesHelper onReturn => some (.assertRaises onReturn)
  | .assertTrueHelper => some .assertTrue
  | .assertFalseHelper => some .assertFalse
  | .assertFailHelper => some .assertFail
  | .stockHasattr => some .stockHasattr
  | .stockIsinstance => some .stockIsinstance
  | .stockStrClass => some .stockStr
  | .assertInHelper => some .assertIn
  | .stockIterator operation => some (.stockIterator operation)
  | .boundIteratorNext receiver => some (.boundIteratorNext receiver)
  | .boundDictionaryClear receiver => some (.boundDictionaryClear receiver)
  | _ => Option.none

@[match_pattern] abbrev Value.stockException : Value := .exceptionClass .exception

def Value.scalar? : Value → Option Core.Module.Value
  | .int value => some (.int value)
  | .bool value => some (.bool value)
  | .none => some .none
  | .tupleIterator _ | .tupleIteratorData _ => Option.none
  | .float64 _ | .text _ | .exceptionClass _ | .exceptionInstance _ | .function _ | .tuple _ | .tupleObject _
  | .dictionary _ | .dictionaryData _ | .linkedInstanceData .. | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .assertEqualHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockStrClass | .assertInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionaryClear _ | .assertRaisesHelper _ => Option.none

def Value.ofScalar : Core.Module.Value → Value
  | .int value => .int value
  | .bool value => .bool value
  | .none => .none

def Value.tupleElement? : Value → Option Core.Module.TupleDispatch.Element
  | .text value => some (.text value)
  | value => value.scalar?.map .scalar

def Value.dictionaryRead : Value → Core.Module.Dictionary.ReadValue
  | .dictionary object => .object object
  | value => (value.tupleElement?).elim .unsupported .atom

def Value.ofTupleElement : Core.Module.TupleDispatch.Element → Value
  | .scalar value => Value.ofScalar value
  | .text value => .text value

/-- Only the canonical empty tuple and tuples allocated by the checked
module path expose an identity. An address refers to the originating run. -/
def Value.tupleObject? : Value → Option Core.Module.TupleDispatch.Object
  | .tuple [] => some ⟨Option.none, []⟩
  | .tupleObject object => some object
  | _ => Option.none

/-- The checked items of a flat tuple return. -/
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
  | .tupleArgumentNotIterable | .invalidHandlerClass | .invalidRaiseOperand => .typeError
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
  | unsupportedEqualityOperands
  | unsupportedStockComparisonOperands
  | unsupportedPreparedCall
  | unsupportedExceptionContext
  | unsupportedHandlerFilter
  | unsupportedStockAttributeStore
  | unsupportedAssertionMessage
  | unsupportedCallable
  | unsupportedClass
  deriving DecidableEq, Repr

/-- Integer-like values in the closed closure value profile. -/
def Value.asInt? : Value → Option Int
  | .int value => some value
  | .bool false => some 0
  | .bool true => some 1
  | .tupleIterator _ | .tupleIteratorData _ => Option.none
  | .none | .float64 _ | .text _ | .exceptionClass _ | .exceptionInstance _ | .function _ | .tuple _ | .tupleObject _
  | .dictionary _ | .dictionaryData _ | .linkedInstanceData .. | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _ | .linkedInstance _ | .boundMethod _ | .assertEqualHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockStrClass | .assertInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionaryClear _ | .assertRaisesHelper _ => Option.none

/-- Integer equality is checked before a comparison can consume a float. -/
def Value.equalInt : Value → Int → Except Failure Value
  | .float64 _, _ => .error .unsupportedFloatOperand
  | .int value, right => .ok (.bool (decide (value = right)))
  | .bool false, right => .ok (.bool (decide (0 = right)))
  | .bool true, right => .ok (.bool (decide (1 = right)))
  | .none, _ | .text _, _ | .exceptionClass _, _ | .exceptionInstance _, _ | .function _, _ | .tuple _, _ | .tupleObject _, _
  | .dictionary _, _ | .dictionaryData _, _ | .stockObjectClass, _ | .stockTypeClass, _
  | .stockObject _, _ | .linkedClass _, _ | .linkedInstance _, _ | .boundMethod _, _ | .linkedInstanceData .., _
  | .assertEqualHelper, _ | .assertTrueHelper, _ | .assertFalseHelper, _ | .assertFailHelper, _ | .stockHasattr, _ | .stockIsinstance, _ | .stockStrClass, _ | .assertInHelper, _
  | .stockIterator _, _ | .boundIteratorNext _, _ | .boundDictionaryClear _, _ | .assertRaisesHelper _, _ | .tupleIterator _, _ | .tupleIteratorData _, _ => .ok (.bool false)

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

def Heap.empty : Heap := ⟨0, fun _ => none⟩

def Heap.lookup (heap : Heap) (identity : CellId) : Option (Option Value) :=
  if identity.address < heap.next then some (heap.contents identity.address) else none

def Heap.reserve (heap : Heap) (count : Nat) : Heap :=
  ⟨heap.next + count, fun address => if address < heap.next then heap.contents address else none⟩

def Heap.write (heap : Heap) (identity : CellId) (value : Value) : Option Heap :=
  if identity.address < heap.next then
    some ⟨heap.next, fun address => if address = identity.address then some value else heap.contents address⟩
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

def Heap.hasStockObject (heap : Heap) (identity : CellId) : Bool :=
  match heap.lookup identity with
  | some (some (.stockObject stored)) => decide (identity = stored)
  | _ => false

/-- This attribute read is defined for the exact stock instance witness. -/
def Value.readStockClass (heap : Heap) : Value → Except Failure Value
  | .stockObject identity =>
    if heap.hasStockObject identity then .ok .stockObjectClass else .error .unsupportedStockClassReceiver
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

def invokeAssertEqual (heap : Heap) (arguments : List Value) : Except Failure Value :=
  match arguments with
  | [.int left, .int right] =>
    (assertEqualIntegers left right).map (fun _ => Value.none) |>.mapError .defined
  | [.dictionary left, .dictionary right] => (heap.compareDictionaries left right).map fun _ => .none
  | [.stockObjectClass, .stockObjectClass] =>
    assertEqualStockClass.map (fun _ => Value.none) |>.mapError .defined
  | [_, _] => .error .unsupportedEqualityOperands
  | _ => .error (.defined (.positionalArity 2 arguments.length))

/-- The pinned truth helpers use the Boolean itself as their assertion payload. -/
def assertBoolean (expected value : Bool) : Except RuntimeError Unit :=
  if value = expected then .ok () else .error (.assertionBoolean value)

def invokeAssertBoolean (expected : Bool) (arguments : List Value) : Except Failure Value :=
  match arguments with
  | [.bool value] => (assertBoolean expected value).map (fun _ => Value.none) |>.mapError .defined
  | [_] => .error .unsupportedPreparedCall
  | _ => .error (.defined (.positionalArity 1 arguments.length))

/-- The unary stock type query recognizes a live exact object. The three
argument constructor and other unary receivers are outside this profile. -/
def invokeStockType {Input : Type} (heap : Heap) (objectIdentity : Input → Option CellId)
    (arguments : List Input) : Except Failure Value :=
  match arguments with
  | [value] =>
    if (objectIdentity value).any heap.hasStockObject then .ok .stockObjectClass
    else .error .unsupportedPreparedCall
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
  | .int value => Core.Text.decimal? value
  | .bool value => some (Core.Text.ofString (if value then "True" else "False"))
  | .text value => some value
  | .none => some (Core.Text.ofString "None")
  | .exceptionInstance value => value.stockStr?
  | _ => Option.none

def assertTextContains (needle haystack : Core.Text) : Except RuntimeError Unit :=
  if needle.points <:+: haystack.points then .ok ()
  else .error (.raisedInstance (.assertionTextPair needle haystack))

/-- Native callable operations that read the heap without changing it. -/
def NativeCallable.invokePure (heap : Heap) (arguments : List Value) : NativeCallable → Except Failure Value
  | .stockType =>
    invokeStockType heap (fun | .stockObject identity => some identity | _ => none) arguments
  | .assertEqual => invokeAssertEqual heap arguments
  | .assertTrue => invokeAssertBoolean true arguments
  | .assertFalse => invokeAssertBoolean false arguments
  | .assertFail =>
    match arguments with
    | [] => .error (.defined (assertFailError (Core.Text.ofString "")))
    | [.text message] => .error (.defined (assertFailError message))
    | _ => .error .unsupportedPreparedCall
  | .stockHasattr => invokeStockHasattr heap arguments
  | .stockStr =>
    match arguments with
    | [] => .ok (.text (Core.Text.ofString ""))
    | [value] => value.stockStr?.elim (.error .unsupportedPreparedCall) (fun text => .ok (.text text))
    | _ => .error .unsupportedPreparedCall
  | .assertIn =>
    match arguments with
    | [.text needle, .text haystack] =>
      (assertTextContains needle haystack).map (fun _ => Value.none) |>.mapError .defined
    | _ => .error .unsupportedPreparedCall
  | .stockObject | .stockIsinstance | .stockIterator _ | .boundIteratorNext _ | .boundDictionaryClear _ | .assertRaises _ | .linkedClass _ | .linkedInstance _ | .boundMethod _ => .error .unsupportedPreparedCall

def Value.truth (value : Value) (heap : Heap) : Bool :=
  match value with
  | .none => false
  | .int value => decide (value ≠ 0)
  | .bool value => value
  | .float64 value => !value.val.isZero
  | .text value => value.truth
  | .exceptionClass _ | .exceptionInstance _ | .function _ | .stockObjectClass | .stockTypeClass | .stockObject _ | .linkedClass _ | .linkedInstance _
  | .boundMethod _ | .assertEqualHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockStrClass | .assertInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionaryClear _ | .assertRaisesHelper _ => true
  | .tuple items => !items.isEmpty
  | .tupleObject object => !object.contents.isEmpty
  | .dictionary object => (heap.dictionaryEntries? object).any (!·.isEmpty)
  | .tupleIterator _ => true
  | .dictionaryData .. | .linkedInstanceData .. | .tupleIteratorData _ => false

def dictionaryFailure : Core.Module.Dictionary.Failure → Failure
  | .missingName name => .defined (.nameError name)
  | .clearArity actual => .defined (.positionalArity 0 actual)
  | .unsupported => .unsupportedDictionaryOperand

def evalDictionaryGet (heap : Heap) (globals : String → Option Value)
    (test : Core.Module.Dictionary.Get) : Except Failure Value :=
  (test.eval (fun name => (globals name).map Value.dictionaryRead) heap.dictionaryEntries?).map
    Value.ofTupleElement |>.mapError dictionaryFailure

def clearDictionary (heap : Heap) (globals : String → Option Core.Module.Dictionary.ReadValue)
    (call : Core.Module.Dictionary.Clear) : Except Core.Module.Dictionary.Failure Heap := do
  let object ← call.prepare globals heap.dictionaryEntries?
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
  ⟨code, Vector.ofFn (frame.captureCell ∘ select)⟩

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

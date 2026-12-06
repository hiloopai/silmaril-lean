module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

/-! # Stock tuple and list iterator protocol

A fresh iterator gets one heap slot. Tuple slots hold remaining immutable
items. List slots hold the live receiver and the next index until an attempted
read reaches the end. A bound wrapper and iterator aliases share the slot.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Iterator

abbrev Elements := List Core.Module.TupleDispatch.Element

inductive Action where
  | allocate (items : Elements)
  | reuse (identity : CellId)
  | advance (identity : CellId) (first : Core.Module.TupleDispatch.Element) (rest : Elements)
  | allocateList (receiver : FlatList)
  | reuseList (identity : CellId)
  | advanceList (identity : CellId) (cursor : ListIteratorCursor) (item : Option ListMember)
  | allocateRange (cursor : RangeCursor)
  | reuseRange (identity : CellId)
  | advanceRange (identity : CellId) (item : Int) (cursor : RangeCursor)
  deriving DecidableEq, Repr

def remaining? (heap : Heap) (identity : CellId) : Option Elements :=
  match heap.lookup identity with
  | some (some (.tupleIteratorData items)) => some items
  | _ => none

def listCursor? (heap : Heap) (identity : CellId) : Option ListIteratorCursor :=
  match heap.lookup identity with
  | some (some (.listIteratorData cursor)) => some cursor
  | _ => none

/-- Use the reached cell and check its kind; a range is not its iterator. -/
def rangeCursor? (heap : Heap) (kind : RangeKind) (identity : CellId) : Option RangeCursor := do
  let some (.rangeState stored cursor) ← heap.lookup identity | none
  if stored == kind then some cursor else none

def operationName : IteratorOperation → String
  | .iter => "iter"
  | .next => "next"

def nonIterableType? (heap : Heap) (value : Value) : Option String :=
  match value with
  | .int _ | .bool _ | .none | .float64 _ | .function _ | .exceptionInstance _ =>
    Class.valueTypeName heap value
  | .stockObject identity => if heap.hasStockObject identity then some "object" else none
  | _ => none

def nextAttribute : String := "__next__"

/-- Resolve the stock method wrapper against the receiver at lookup time. The
saved handle still selects the live cursor when the call later executes. -/
def bindNext (heap : Heap) (receiver : Value) : Except Failure Value :=
  match receiver with
  | .tupleIterator identity =>
    if (remaining? heap identity).isSome then .ok (.boundIteratorNext identity)
    else .error .unsupportedPreparedCall
  | .listIterator identity =>
    if (listCursor? heap identity).isSome then .ok (.boundIteratorNext identity)
    else .error .unsupportedPreparedCall
  | .rangeRef .iterator identity =>
    if (rangeCursor? heap .iterator identity).isSome then .ok (.boundIteratorNext identity)
    else .error .unsupportedPreparedCall
  | .rangeRef .value identity =>
    if (rangeCursor? heap .value identity).isSome then .error (Class.missingAttribute "range" nextAttribute)
    else .error .unsupportedPreparedCall
  | value =>
    let exactType := match value with
      | .tuple _ | .tupleObject ⟨none, []⟩ => some "tuple"
      | .tupleObject descriptor => (heap.tupleWitness? descriptor).map fun _ => "tuple"
      | .text _ => some "str"
      | .flatList receiver => (heap.listMembers? receiver).map fun _ => "list"
      | _ => nonIterableType? heap value
    exactType.elim (.error .unsupportedClass) (fun name => .error (Class.missingAttribute name nextAttribute))

def acquire (heap : Heap) (value : Value) : Except Failure Action :=
  match value with
  | .tuple items => .ok (.allocate items)
  | .tupleObject ⟨none, []⟩ => .ok (.allocate [])
  | .tupleObject descriptor =>
    if (heap.tupleWitness? descriptor).isSome then .ok (.allocate descriptor.contents)
    else .error .unsupportedPreparedCall
  | .tupleIterator identity =>
    if (remaining? heap identity).isSome then .ok (.reuse identity)
    else .error .unsupportedPreparedCall
  | .flatList receiver =>
    if (heap.listMembers? receiver).isSome then .ok (.allocateList receiver)
    else .error .unsupportedPreparedCall
  | .listIterator identity =>
    if (listCursor? heap identity).isSome then .ok (.reuseList identity)
    else .error .unsupportedPreparedCall
  | .rangeRef .value identity =>
    (rangeCursor? heap .value identity).elim (.error .unsupportedPreparedCall) (fun cursor => .ok (.allocateRange cursor))
  | .rangeRef .iterator identity =>
    if (rangeCursor? heap .iterator identity).isSome then .ok (.reuseRange identity)
    else .error .unsupportedPreparedCall
  | value =>
    match nonIterableType? heap value with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not iterable"))
    | none => .error .unsupportedPreparedCall

/-- The first failed bounds check detaches the receiver. An unsupported
heap witness leaves the active cursor untouched. -/
def advanceList (heap : Heap) (identity : CellId) : Except Failure Action := do
  match listCursor? heap identity with
  | none => throw .unsupportedPreparedCall
  | some .exhausted => throw (.defined (.raisedInstance (.empty .stopIteration)))
  | some (.active receiver index) =>
    let some items := heap.listMembers? receiver | throw .unsupportedPreparedCall
    match items[index]? with
    | some item => return .advanceList identity (.active receiver (index + 1)) (some item)
    | none => return .advanceList identity .exhausted none

/-- Read one reached position. Exhaustion does not write or reinitialize it. -/
def advanceRange (heap : Heap) (identity : CellId) : Except Failure Action := do
  let some cursor := rangeCursor? heap .iterator identity | throw .unsupportedPreparedCall
  let some (item, next) := cursor.advance | throw (.defined (.raisedInstance (.empty .stopIteration)))
  return .advanceRange identity item next

def advance (heap : Heap) (value : Value) : Except Failure Action :=
  match value with
  | .tupleIterator identity =>
    match remaining? heap identity with
    | some (first :: rest) => .ok (.advance identity first rest)
    | some [] => .error (.defined (.raisedInstance (.empty .stopIteration)))
    | none => .error .unsupportedPreparedCall
  | .listIterator identity => advanceList heap identity
  | .rangeRef .iterator identity => advanceRange heap identity
  | .rangeRef .value identity =>
    if (rangeCursor? heap .value identity).isSome then .error (.defined (Class.typeError "'range' object is not an iterator"))
    else .error .unsupportedPreparedCall
  | value =>
    let typeName? := match value with
      | .tuple _ | .tupleObject ⟨none, []⟩ => some "tuple"
      | .tupleObject descriptor => (heap.tupleWitness? descriptor).map fun _ => "tuple"
      | .flatList receiver => (heap.listMembers? receiver).map fun _ => "list"
      | _ => nonIterableType? heap value
    match typeName? with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not an iterator"))
    | none => .error .unsupportedPreparedCall

def prepareBoundNext (heap : Heap) (receiver : CellId) (arguments : List Value) : Except Failure Action :=
  if arguments.isEmpty then
    if (listCursor? heap receiver).isSome then advanceList heap receiver
    else if (rangeCursor? heap .iterator receiver).isSome then advanceRange heap receiver
    else advance heap (.tupleIterator receiver)
  else .error (.defined (Class.typeError s!"expected 0 arguments, got {arguments.length}"))

/-- Check arity after operand preparation. The two-argument protocols are
outside this one-argument iterator profile. -/
def prepare (heap : Heap) (operation : IteratorOperation) (arguments : List Value) : Except Failure Action :=
  match arguments with
  | [value] => match operation with
    | .iter => acquire heap value
    | .next => advance heap value
  | [] => .error (.defined (Class.typeError s!"{operationName operation} expected at least 1 argument, got 0"))
  | [_, _] => .error .unsupportedPreparedCall
  | _ :: _ :: _ :: _ =>
    .error (.defined (Class.typeError s!"{operationName operation} expected at most 2 arguments, got {arguments.length}"))

end Silmaril.Languages.Python.Core.Closure.Iterator

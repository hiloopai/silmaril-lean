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
  | allocateLive (cursor : LiveIteratorCursor)
  | reuseLive (identity : CellId)
  | advanceLive (identity : CellId) (cursor : LiveIteratorCursor) (item : Option Core.Module.TupleDispatch.Element)
  | failLive (identity : CellId) (cursor : LiveIteratorCursor) (error : RuntimeError)
  | allocateRangeGenerator (cursor : RangeCursor)
  | yieldRangeGenerator (generator iterator : CellId) (next : RangeCursor) (value : Int)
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

def liveCursor? (heap : Heap) (identity : CellId) : Option LiveIteratorCursor :=
  match heap.lookup identity with
  | some (some (.liveIteratorData cursor)) => some cursor
  | _ => none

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
  | .liveIterator identity =>
    if (liveCursor? heap identity).isSome then .ok (.boundIteratorNext identity)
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

def acquireDictionaryKeys (heap : Heap) (receiver : Core.Module.Dictionary.Object) : Except Failure Action := do
  let some entries := heap.dictionaryEntries? receiver | throw .unsupportedDictionaryOperand
  return .allocateLive (.dictionary receiver entries.length 0)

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
  | .text value => .ok (.allocateLive (.text value))
  | .dictionary receiver => acquireDictionaryKeys heap receiver
  | .dictionaryView id =>
    match heap.dictionaryView? id with
    | some (.keys, receiver) => acquireDictionaryKeys heap receiver
    | _ => .error .unsupportedPreparedCall
  | .liveIterator identity =>
    if (liveCursor? heap identity).isSome then .ok (.reuseLive identity)
    else .error .unsupportedPreparedCall
  | value =>
    match nonIterableType? heap value with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not iterable"))
    | none => .error .unsupportedPreparedCall

/-- A checked outer acquisition, not a call to the global name `iter`.
Only a fresh exact stock range iterator can initialize this frame. -/
def prepareIdentityGenerator (heap : Heap) (source : Value) : Except Failure Action := do
  let .allocateRange cursor ← acquire heap source | throw .unsupportedPreparedCall
  return .allocateRangeGenerator cursor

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

/-- Extract one validated code point; both the singleton and the suffix
reuse the source's bounds proof without scanning or UTF-8 conversion. -/
def advanceText (identity : CellId) (text : Core.Text) : Action :=
  match points : text.points with
  | [] => .advanceLive identity .exhausted none
  | point :: rest =>
    have valid : (point :: rest).all (fun p => p.toNat < 0x110000) = true := points ▸ text.valid
    let first : Core.Text := ⟨[point], by
      exact List.all_eq_true.mpr (fun p member => List.all_eq_true.mp valid p (by simp_all))⟩
    let suffix : Core.Text := ⟨rest, List.all_eq_true.mpr
      (fun p member => List.all_eq_true.mp valid p (List.mem_cons_of_mem _ member))⟩
    .advanceLive identity (.text suffix) (some (.text first))

/-- The genexpr's outer `GET_ITER` has already acquired the cursor.
The first resume reuses that exact iterator (the inner `GET_ITER`), then
pulls one value, binds the private local and yields it. Later resumes skip
the first-resume prologue and continue after the preceding yield. -/
def resumeRangeGenerator (heap : Heap) (identity source : CellId) (localAfterYield : Option Int) :
    Except Failure Action := do
  let iterator ← match localAfterYield with
    | none => do
      let .reuseRange reached ← acquire heap (.rangeRef .iterator source) | throw .unsupportedPreparedCall
      pure reached
    | some _ => pure source
  let some current := rangeCursor? heap .iterator iterator | throw .unsupportedPreparedCall
  match current.advance with
  | none => return .advanceLive identity .closedGenerator none
  | some (value, next) => return .yieldRangeGenerator identity iterator next value

def changedDictionarySize : RuntimeError :=
  .raisedInstance (.message .runtimeError (Core.Text.ofString "dictionary changed size during iteration"))

/-- Read directly from the reached dictionary, with no key snapshot.
Value updates keep their original key position; removal while attached is
outside the compact-entry profile. A size error sticks to this cursor. -/
def advanceLive (heap : Heap) (identity : CellId) : Except Failure Action := do
  match liveCursor? heap identity with
  | none => throw .unsupportedPreparedCall
  | some .exhausted | some .closedGenerator => throw (.defined (.raisedInstance (.empty .stopIteration)))
  | some (.rangeGenerator iterator localAfterYield) => resumeRangeGenerator heap identity iterator localAfterYield
  -- Function frames require the executor's live global lookup and operations.
  | some (.functionGenerator _) | some .blockedGenerator => throw .unsupportedPreparedCall
  | some (.text text) => return advanceText identity text
  | some (.invalidDictionarySize _) => throw (.defined changedDictionarySize)
  | some (.dictionary receiver expectedSize index) =>
    let some current := heap.dictionaryEntries? receiver | throw .unsupportedDictionaryOperand
    if current.length != expectedSize then
      return .failLive identity (.invalidDictionarySize receiver) changedDictionarySize
    match current[index]? with
    | some (key, _) => return .advanceLive identity (.dictionary receiver expectedSize (index + 1)) (some key)
    | none => return .advanceLive identity .exhausted none

def advance (heap : Heap) (value : Value) : Except Failure Action :=
  match value with
  | .tupleIterator identity =>
    match remaining? heap identity with
    | some (first :: rest) => .ok (.advance identity first rest)
    | some [] => .error (.defined (.raisedInstance (.empty .stopIteration)))
    | none => .error .unsupportedPreparedCall
  | .listIterator identity => advanceList heap identity
  | .liveIterator identity => advanceLive heap identity
  | .rangeRef .iterator identity => advanceRange heap identity
  | .rangeRef .value identity =>
    if (rangeCursor? heap .value identity).isSome then .error (.defined (Class.typeError "'range' object is not an iterator"))
    else .error .unsupportedPreparedCall
  | value =>
    let typeName? := match value with
      | .tuple _ | .tupleObject ⟨none, []⟩ => some "tuple"
      | .tupleObject descriptor => (heap.tupleWitness? descriptor).map fun _ => "tuple"
      | .flatList receiver => (heap.listMembers? receiver).map fun _ => "list"
      | .text _ => some "str"
      | .dictionary receiver => (heap.dictionaryEntries? receiver).map fun _ => "dict"
      | .dictionaryView id => match heap.dictionaryView? id with
        | some (.keys, _) => some "dict_keys"
        | _ => none
      | _ => nonIterableType? heap value
    match typeName? with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not an iterator"))
    | none => .error .unsupportedPreparedCall

def prepareBoundNext (heap : Heap) (receiver : CellId) (arguments : List Value) : Except Failure Action :=
  if arguments.isEmpty then
    if (listCursor? heap receiver).isSome then advanceList heap receiver
    else if (rangeCursor? heap .iterator receiver).isSome then advanceRange heap receiver
    else if (liveCursor? heap receiver).isSome then advanceLive heap receiver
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

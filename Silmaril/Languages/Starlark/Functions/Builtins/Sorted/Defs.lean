module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Defs
public import Silmaril.Languages.Starlark.Lists.StableSort.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor SequentialCursor isIterable acquireIterator enterIterator restoreIterators)

/-- Select only the two immutable codepoint views. Acquisition owns no heap
iterator and starts at byte zero, without decoding or counting any runes. -/
def sortRuneSource : Lists.Value → Option SequentialCursor
  | .stringCodepoints ordinal bytes => some (.runes ordinal ⟨⟨bytes⟩, 0⟩)
  | _ => none

inductive SortParameter where
  | iterable | key | reverse
  deriving DecidableEq

def SortParameter.ofName : String → Option SortParameter
  | "iterable" => some .iterable
  | "key" => some .key
  | "reverse" => some .reverse
  | _ => none

structure SortSlots where
  source : Option Lists.Value := none
  key : Option Lists.Value := none
  reverse : Option Bool := none

def SortSlots.has (slots : SortSlots) : SortParameter → Bool
  | .iterable => slots.source.isSome
  | .key => slots.key.isSome
  | .reverse => slots.reverse.isSome

def SortSlots.set (slots : SortSlots) (parameter : SortParameter) (value : Lists.Value) : Except Error SortSlots :=
  match parameter, value with
  | .iterable, value =>
    if isIterable value || (sortRuneSource value).isSome then .ok { slots with source := some value }
    else .error (.builtinType .sorted value)
  | .key, value@(.function _) | .key, value@(.builtin _) => .ok { slots with key := some value }
  | .key, value => .error (.sortedKeyType value)
  | .reverse, .scalar (.bool flag) => .ok { slots with reverse := some flag }
  | .reverse, value => .error (.sortedReverseType value)

def SortSlots.keyword (slots : SortSlots) (entry : String × Lists.Value) : Except Error SortSlots := do
  let (name, value) := entry
  let some parameter := SortParameter.ofName name | throw (.unexpectedKeyword name)
  if slots.has parameter then throw (.multipleArgumentValues name)
  slots.set parameter value

/-- Like Go's typed unpacking, validate positional parameters first (after
checking for too many), then keywords in call order, then required slots. -/
def unpackSorted (actual : Actual) : Except Error (Lists.Value × Option Lists.Value × Bool) := do
  if actual.positional.length > 3 then throw (.builtinArity .sorted 1 3 actual.positional.length)
  let fields := ([.iterable, .key, .reverse] : List SortParameter).zip actual.positional
  let slots ← fields.foldlM (fun slots (parameter, value) => slots.set parameter value) ({} : SortSlots)
  let slots ← actual.keywords.foldlM SortSlots.keyword slots
  let some source := slots.source | throw (.missingArguments ["iterable"])
  return (source, slots.key, slots.reverse.getD false)

/-- The primitive builtin dispatcher has no callable interpreter. It still
refuses supplied keys; ordinary language dispatch uses `unpackSorted`. -/
def sortedArgs (actual : Actual) : Except Error (Lists.Value × Bool) := do
  let (source, key, reverse) ← unpackSorted actual
  if key.isSome then throw .sortedKeyUnsupported
  return (source, reverse)

/-- Select the callback path only after full argument validation. -/
def keyedSortArgs : Builtin → Actual → Option (Lists.Value × Lists.Value × Bool)
  | .sorted, actual =>
    match unpackSorted actual with
    | .ok (source, some key, reverse) => some (source, key, reverse)
    | _ => none
  | _, _ => none

/-- The pinned Go stable-sort implementation uses adjacent insertion for
at most 20 elements. The cap makes its observable comparison-fault order
part of this slice without also modeling its merge schedule. -/
def sortedLimit : Nat := 20

def sortedBefore (heap : Heap) (reverse : Bool) (left right : Lists.Value) : Except Error Bool :=
  if reverse then Comparison.orderedAt heap .lt Comparison.defaultDepth right left
  else Comparison.orderedAt heap .lt Comparison.defaultDepth left right

def sortedItems (reverse : Bool) (items : List Lists.Value) : Meaning Lists.Value := fun state =>
  match StableSort.sort (sortedBefore state.heap reverse) items with
  | (_, some error) => .error error state
  | (values, none) => allocate values state

def sortedCursor (reverse : Bool) (cursor : Cursor) : Meaning Lists.Value := fun state =>
  if cursor.remaining ≤ sortedLimit then sortedItems reverse cursor.collect state
  else .error (.sortedWorkLimit cursor.remaining) state

/-- The unknown-length path does not start the continuation before EOF.
At the limit a live frontier cuts off without decoding another item. -/
def withSortRunes {α : Type} (cursor : SequentialCursor) (use : List Lists.Value → Meaning α) : Meaning α :=
  fun state =>
    let (items, tail) := cursor.boundedPrefix sortedLimit
    if tail.exhausted then restoreIterators state.iterators (use items state)
    else .error (.sortedSequentialLimit sortedLimit) state

/-- A counted guard is held through collection and ordering. Both paths
restore the incoming stack on success and all faults. -/
def sortedAt (source : Lists.Value) (reverse : Bool) : Meaning Lists.Value :=
  match sortRuneSource source with
  | some cursor => withSortRunes cursor (sortedItems reverse)
  | none => do
    let (guard, cursor) ← acquireIterator source
    fun state => restoreIterators state.iterators (sortedCursor reverse cursor (enterIterator state guard))

def sortedCall (actual : Actual) : Meaning Lists.Value :=
  match sortedArgs actual with
  | .error error => throw error
  | .ok (source, reverse) => sortedAt source reverse

end Silmaril.Languages.Starlark.Functions.Builtins

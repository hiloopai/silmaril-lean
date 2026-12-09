module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor SequentialCursor acquireIterator enterIterator isIterable liftCounted restoreIterators)

/-- Allocate tuple rows in order using the ordinary tuple allocator. This
copies field references, not the objects they designate. -/
def allocateTupleRows : List (List Lists.Value) → Meaning (List Lists.Value)
  | [] => pure []
  | row :: rows => do
    let ref ← allocateTuple row
    let refs ← allocateTupleRows rows
    pure (ref :: refs)

/-- Pinned Go counts in a signed native 64-bit integer, including wraparound. -/
def indexedRows (index : Int64) : List Lists.Value → List (List Lists.Value)
  | [] => []
  | value :: values => [.scalar (.int index.toInt), value] :: indexedRows (index + 1) values

theorem indexedRows_length (index : Int64) (values : List Lists.Value) :
    (indexedRows index values).length = values.length := by
  induction values generalizing index <;> simp [indexedRows, *]

/-- The references produced by consecutive row allocation at `base`. -/
def tupleRowRefs (base : Address) : List (List Lists.Value) → List Lists.Value
  | [] => []
  | _ :: rows => .tuple base :: tupleRowRefs (base + 1) rows

/-- The shallow fields of each allocated row, at consecutive addresses. -/
def tupleRowFields (heap : Heap) (base : Address) : List (List Lists.Value) → Prop
  | [] => True
  | row :: rows => heap.tupleFields base = .ok row ∧ tupleRowFields heap (base + 1) rows

def enumerateStart : Option Lists.Value → Except Error Int64
  | none => .ok 0
  | some value => Int64.ofInt <$> checkedNativeMethodInt .enumerateStartType .enumerateStartOverflow value

/-- Bound the eagerly materialized result, not the input integer range.
In particular a huge lazy range is refused without collecting any items. -/
def enumerateLimit : Nat := 1024

def enumerateCursor (index : Int64) (cursor : Cursor) : Meaning Lists.Value :=
  if cursor.remaining ≤ enumerateLimit then
    allocateTupleRows (indexedRows index cursor.collect) >>= allocate
  else throw (.enumerateWorkLimit cursor.remaining)

def enumerateIterable : Lists.Value → Bool
  | .stringCodepoints _ _ => true
  | value => isIterable value

def acquireEnumerate : Lists.Value → Meaning (Option Address × SequentialCursor)
  | .stringCodepoints ordinal bytes => pure (none, .runes ordinal ⟨⟨bytes⟩, 0⟩)
  | value => liftCounted <$> acquireIterator value

/-- The counted path still preflights its exact size. For an unknown-length
input, take only the permitted prefix and test its frontier without
stepping the omitted item. No row is allocated on either cutoff. -/
def enumerateSequential (index : Int64) : SequentialCursor → Meaning Lists.Value
  | .counted cursor => enumerateCursor index cursor
  | cursor@(.runes ..) =>
    let (values, tail) := cursor.boundedPrefix enumerateLimit
    if tail.exhausted then allocateTupleRows (indexedRows index values) >>= allocate
    else throw (.enumerateSequentialLimit enumerateLimit)

/-- First check the carrier, then the supplied start, then acquire and
materialize the cursor. Restore the exact enclosing iterator stack no
matter how the acquired cursor exits. No user callback is run. -/
def enumerateAt (source : Lists.Value) (start : Option Lists.Value) : Meaning Lists.Value :=
  if enumerateIterable source then
    match enumerateStart start with
    | .error error => throw error
    | .ok index => do
      let (guard, cursor) ← acquireEnumerate source
      fun next => restoreIterators next.iterators (enumerateSequential index cursor (enterIterator next guard))
  else throw (.builtinType .enumerate source)

end Silmaril.Languages.Starlark.Functions.Builtins

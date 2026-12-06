module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator isIterable restoreIterators)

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

/-- First check the carrier, then the supplied start, then acquire and
materialize the cursor. Restore the exact enclosing iterator stack no
matter how the acquired cursor exits. No user callback is run. -/
def enumerateAt (source : Lists.Value) (start : Option Lists.Value) : Meaning Lists.Value :=
  if isIterable source then
    match enumerateStart start with
    | .error error => throw error
    | .ok index => do
      let (guard, cursor) ← acquireIterator source
      fun next => restoreIterators next.iterators (enumerateCursor index cursor (enterIterator next guard))
  else throw (.builtinType .enumerate source)

end Silmaril.Languages.Starlark.Functions.Builtins

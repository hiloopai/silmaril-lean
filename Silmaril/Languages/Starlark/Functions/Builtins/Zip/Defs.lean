module

public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Sequential.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration

def zipIterable : Lists.Value → Bool
  | .stringCodepoints .. => true
  | value => isIterable value

def acquireZipColumn : Lists.Value → Meaning (Option Address × SequentialCursor)
  | .stringCodepoints ordinal bytes => pure (none, .runes ordinal ⟨⟨bytes⟩, 0⟩)
  | value => liftCounted <$> acquireIterator value

/-- Acquire all columns left to right before considering their lengths. The
running state owns one guard per guarded occurrence, even for aliases. -/
def zipAcquire : Nat → List Lists.Value → Meaning (List SequentialCursor)
  | _, [] => pure []
  | position, value :: rest =>
    if zipIterable value then do
      let (guard, cursor) ← acquireZipColumn value
      let cursors ← fun state => zipAcquire (position + 1) rest (enterIterator state guard)
      pure (cursor :: cursors)
    else throw (.zipIterable position value)

/-- This caps result rows, not any individual input or the number of columns. -/
def zipLimit : Nat := 1024

def zipRows (cursors : List Cursor) : Meaning Lists.Value :=
  let count := commonRemaining cursors
  if count ≤ zipLimit then
    allocateTupleRows (synchronizedRows count cursors) >>= allocate
  else throw (.zipWorkLimit count)

/-- A sizing hint is available only if every acquired column is counted.
No rune count or exhaustion test is used to choose the schedule. -/
def zipCountedColumns : List SequentialCursor → Option (List Cursor)
  | [] => some []
  | .counted cursor :: rest => (zipCountedColumns rest).map (cursor :: ·)
  | .runes .. :: _ => none

def zipSequentialRows (columns : List SequentialCursor) : Meaning Lists.Value :=
  match zipCountedColumns columns with
  | some counted => zipRows counted
  | none =>
    let (rows, stop) := scanSequentialRows zipLimit columns
    match stop with
    | .limit _ => throw (.zipSequentialLimit zipLimit)
    | .eof .. | .empty => allocateTupleRows rows >>= allocate

/-- No callbacks run between setup and retirement. Restore the incoming
stack both after materialization and after a partial setup or cutoff. -/
def zipAt (values : List Lists.Value) : Meaning Lists.Value := fun state =>
  restoreIterators state.iterators ((zipAcquire 1 values >>= zipSequentialRows) state)

end Silmaril.Languages.Starlark.Functions.Builtins

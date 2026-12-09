module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration

/-- Bound eager materialization as for `enumerate` and `zip`. -/
def reversedLimit : Nat := 1024

/-- Keep dictionary keys as a projection of the existing ordered entry
spine. In particular, setup and a size refusal need not copy the keys. -/
def acquireReversed : Lists.Value → Meaning (Option Address × Cursor)
  | .dict address => (fun rows => (some address, .dictKeys rows)) <$> dictEntries address
  | source => acquireIterator source

/-- This length is the exact remaining yield count of an admitted cursor,
not a hint from a host iterator. No value is collected on refusal. -/
def reverseCursor (cursor : Cursor) : Meaning Lists.Value :=
  if cursor.remaining ≤ reversedLimit then allocate cursor.collect.reverse
  else throw (.reversedWorkLimit cursor.remaining)

def reversedIterable : Lists.Value → Bool
  | .stringCodepoints .. => true
  | source => isIterable source

/-- Only the immutable codepoint views select the unknown-length branch. -/
def acquireReversedSequential : Lists.Value → Meaning (Option Address × SequentialCursor)
  | .stringCodepoints ordinal bytes => pure (none, .runes ordinal ⟨⟨bytes⟩, 0⟩)
  | source => liftCounted <$> acquireReversed source

/-- Collect in forward yield order. An unknown-length cursor at the bound
checks only EOF; a live frontier is not stepped and no result is allocated. -/
def reverseSequential : SequentialCursor → Meaning Lists.Value
  | .counted cursor => reverseCursor cursor
  | cursor@(.runes ..) =>
    let (values, tail) := cursor.boundedPrefix reversedLimit
    if tail.exhausted then allocate values.reverse
    else throw (.reversedSequentialLimit reversedLimit)

/-- Validate before acquisition. Collect, reverse the saved references, and
allocate the fresh list before retiring the cursor's guard (as with Go's
`defer Done`). Preserve the exact stack of enclosing iterators. -/
def reversedAt (source : Lists.Value) : Meaning Lists.Value :=
  if reversedIterable source then do
    let (guard, cursor) ← acquireReversedSequential source
    fun next => restoreIterators next.iterators (reverseSequential cursor (enterIterator next guard))
  else throw (.builtinType .reversed source)

end Silmaril.Languages.Starlark.Functions.Builtins

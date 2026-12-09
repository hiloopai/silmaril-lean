module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- All checked materialization cursors give an exact remaining length.
Empty input has zero rows, not an unbounded stream of empty tuples. -/
def commonRemaining : List Cursor → Nat
  | [] => 0
  | [cursor] => cursor.remaining
  | cursor :: next :: rest => min cursor.remaining (commonRemaining (next :: rest))

/-- Advance each column once in argument order. This does not collect any
column's tail and returns the advanced cursors in the same order. -/
def advanceRow : List Cursor → Option (List Value × List Cursor)
  | [] => some ([], [])
  | cursor :: rest => do
    let (value, next) ← cursor.advance
    let (row, cursors) ← advanceRow rest
    return (value :: row, next :: cursors)

/-- Request at most `count` complete rows, with no final speculative advance.
At or below `commonRemaining`, every requested row is complete. -/
def synchronizedRows : Nat → List Cursor → List (List Value)
  | 0, _ => []
  | count + 1, cursors =>
    match advanceRow cursors with
    | none => []
    | some (row, next) => row :: synchronizedRows count next

end Silmaril.Languages.Starlark.Lists.Iteration

module

public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- Advance precisely one cell per column, left to right, retaining the
original yielded values. A missing cell stops that row. -/
inductive StepsRow : List Cursor → Option (List Value × List Cursor) → Prop where
  | empty : StepsRow [] (some ([], []))
  | endColumn {cursor : Cursor} {rest : List Cursor} :
      cursor.advance = none → StepsRow (cursor :: rest) none
  | endTail {cursor next : Cursor} {value : Value} {rest : List Cursor} :
      cursor.advance = some (value, next) → StepsRow rest none → StepsRow (cursor :: rest) none
  | cell {cursor next : Cursor} {value : Value} {rest cursors : List Cursor} {row : List Value} :
      cursor.advance = some (value, next) → StepsRow rest (some (row, cursors)) →
      StepsRow (cursor :: rest) (some (value :: row, next :: cursors))

inductive CollectsRows : Nat → List Cursor → List (List Value) → Prop where
  | done (cursors : List Cursor) : CollectsRows 0 cursors []
  | short {count : Nat} {cursors : List Cursor} : StepsRow cursors none → CollectsRows (count + 1) cursors []
  | step {count : Nat} {cursors next : List Cursor} {row : List Value} {rest : List (List Value)} :
      StepsRow cursors (some (row, next)) → CollectsRows count next rest →
      CollectsRows (count + 1) cursors (row :: rest)

end Silmaril.Languages.Starlark.Lists.Iteration

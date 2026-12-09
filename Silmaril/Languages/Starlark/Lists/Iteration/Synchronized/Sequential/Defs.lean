module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- A row records each reached yield and the corresponding advanced cursor.
A short row also records the first EOF cursor and the untouched suffix. -/
inductive SequentialRow where
  | full (cells : List (Value × SequentialCursor))
  | short (cells : List (Value × SequentialCursor)) (ended : SequentialCursor) (unread : List SequentialCursor)

/-- Step columns left to right, with no access to the suffix after EOF. -/
def stepSequentialRow : List SequentialCursor → SequentialRow
  | [] => .full []
  | cursor :: rest =>
    match cursor.advance with
    | none => .short [] cursor rest
    | some cell =>
      match stepSequentialRow rest with
      | .full cells => .full (cell :: cells)
      | .short cells ended unread => .short (cell :: cells) ended unread

def rowHasEnd (columns : List SequentialCursor) : Bool := columns.any SequentialCursor.exhausted

inductive SequentialRowSteps : List SequentialCursor → SequentialRow → Prop where
  | empty : SequentialRowSteps [] (.full [])
  | endHere {cursor rest} : SequentialSteps cursor none → SequentialRowSteps (cursor :: rest) (.short [] cursor rest)
  | full {cursor rest item next cells} : SequentialSteps cursor (some (item, next)) →
      SequentialRowSteps rest (.full cells) → SequentialRowSteps (cursor :: rest) (.full ((item, next) :: cells))
  | short {cursor rest item next cells ended unread} : SequentialSteps cursor (some (item, next)) →
      SequentialRowSteps rest (.short cells ended unread) →
      SequentialRowSteps (cursor :: rest) (.short ((item, next) :: cells) ended unread)

inductive SequentialRowsStop where
  | empty
  | eof (discarded : List (Value × SequentialCursor)) (ended : SequentialCursor) (unread : List SequentialCursor)
  | limit (unvisited : List SequentialCursor)

/-- At the complete-row limit, a live frontier is rejected without stepping.
If some column is exhausted, replay the ordinary final *short* row, decoding
at most one item of each column strictly to its left. -/
def scanSequentialRows : Nat → List SequentialCursor → List (List Value) × SequentialRowsStop
  | _, [] => ([], .empty)
  | 0, columns@(_ :: _) =>
    if rowHasEnd columns then
      match stepSequentialRow columns with
      | .short discarded ended unread => ([], .eof discarded ended unread)
      | .full _ => ([], .limit columns)
    else ([], .limit columns)
  | fuel + 1, columns@(_ :: _) =>
    match stepSequentialRow columns with
    | .short discarded ended unread => ([], .eof discarded ended unread)
    | .full cells =>
      let (rows, stop) := scanSequentialRows fuel (cells.map Prod.snd)
      (cells.map Prod.fst :: rows, stop)

/-- Evidence for the ordered published candidates and exact stop trace.
Only a *complete* row costs fuel. Final partial steps also take place at the
bound, but no next-row step is admitted for an all-live limit frontier. -/
inductive ScansSequentialRows : Nat → List SequentialCursor → List (List Value) → SequentialRowsStop → Prop where
  | empty (fuel : Nat) : ScansSequentialRows fuel [] [] .empty
  | cutoff {columns : List SequentialCursor} : (∀ column ∈ columns, ¬ SequentialSteps column none) →
      columns ≠ [] → ScansSequentialRows 0 columns [] (.limit columns)
  | eof {fuel : Nat} {columns} {cells ended unread} :
      SequentialRowSteps columns (.short cells ended unread) →
      ScansSequentialRows fuel columns [] (.eof cells ended unread)
  | row {fuel : Nat} {column columns cells rows stop} : SequentialRowSteps (column :: columns) (.full cells) →
      ScansSequentialRows fuel (cells.map Prod.snd) rows stop →
      ScansSequentialRows (fuel + 1) (column :: columns) (cells.map Prod.fst :: rows) stop

end Silmaril.Languages.Starlark.Lists.Iteration

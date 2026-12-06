module

public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor CursorCollects acquireIterator enterIterator isIterable restoreIterators)

/-- Allocate each row at the next address before continuing. -/
inductive AllocatesTupleRows : State → List (List Lists.Value) → List Lists.Value → State → Prop where
  | empty (state : State) : AllocatesTupleRows state [] [] state
  | step {state next final : State} {row : List Lists.Value} {rows : List (List Lists.Value)}
      {refs : List Lists.Value} :
      allocateTuple row state = .ok (.tuple state.heap.size) next →
      AllocatesTupleRows next rows refs final →
      AllocatesTupleRows state (row :: rows) (.tuple state.heap.size :: refs) final

/-- Cursor steps determine row order. The outer list is allocated after the
pairs, and exceeding the materialization bound allocates nothing. -/
inductive EnumeratesCursor (index : Int64) (cursor : Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : enumerateLimit < cursor.remaining →
      EnumeratesCursor index cursor state (.error (.enumerateWorkLimit cursor.remaining) state)
  | rows {values refs : List Lists.Value} {next : State} :
      cursor.remaining ≤ enumerateLimit → CursorCollects cursor values →
      AllocatesTupleRows state (indexedRows index values) refs next →
      EnumeratesCursor index cursor state (allocate refs next)

/-- The start is examined only for an admitted iterable carrier. Acquisition
follows validation and the cursor always returns to the same iterator stack. -/
inductive Enumerates (state : State) (source : Lists.Value) (start : Option Lists.Value) : Outcome Lists.Value → Prop where
  | carrier : isIterable source = false → Enumerates state source start (.error (.builtinType .enumerate source) state)
  | startError {error : Error} : isIterable source = true → enumerateStart start = .error error →
      Enumerates state source start (.error error state)
  | acquireError {index : Int64} {error : Error} {next : State} :
      isIterable source = true → enumerateStart start = .ok index → acquireIterator source state = .error error next →
      Enumerates state source start (.error error next)
  | run {index : Int64} {guard : Option Address} {cursor : Cursor} {next : State} {out : Outcome Lists.Value} :
      isIterable source = true → enumerateStart start = .ok index → acquireIterator source state = .ok (guard, cursor) next →
      EnumeratesCursor index cursor (enterIterator next guard) out →
      Enumerates state source start (restoreIterators next.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins

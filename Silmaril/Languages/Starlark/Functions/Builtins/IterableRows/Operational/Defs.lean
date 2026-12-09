module

public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor CursorCollects RuneCursor SequentialCursor SequentialSteps BoundedPrefix enterIterator restoreIterators)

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

/-- The unknown-length branch visits a bounded prefix. A live frontier
is a cutoff without allocating public rows or advancing that frontier. -/
inductive EnumeratesSequential (index : Int64) : SequentialCursor → State → Outcome Lists.Value → Prop where
  | counted {cursor : Cursor} {state : State} {out : Outcome Lists.Value} :
      EnumeratesCursor index cursor state out → EnumeratesSequential index (.counted cursor) state out
  | cutoff {cursor : RuneCursor} {ordinal : Bool} {state : State} {values : List Lists.Value} {tail : SequentialCursor} :
      BoundedPrefix enumerateLimit (.runes ordinal cursor) values tail → ¬ SequentialSteps tail none →
      EnumeratesSequential index (.runes ordinal cursor) state (.error (.enumerateSequentialLimit enumerateLimit) state)
  | rows {cursor : RuneCursor} {ordinal : Bool} {state next : State} {values refs : List Lists.Value} {tail : SequentialCursor} :
      BoundedPrefix enumerateLimit (.runes ordinal cursor) values tail → SequentialSteps tail none →
      AllocatesTupleRows state (indexedRows index values) refs next →
      EnumeratesSequential index (.runes ordinal cursor) state (allocate refs next)

/-- The start is examined only for an admitted iterable carrier. Acquisition
follows validation and the cursor always returns to the same iterator stack. -/
inductive Enumerates (state : State) (source : Lists.Value) (start : Option Lists.Value) : Outcome Lists.Value → Prop where
  | carrier : enumerateIterable source = false → Enumerates state source start (.error (.builtinType .enumerate source) state)
  | startError {error : Error} : enumerateIterable source = true → enumerateStart start = .error error →
      Enumerates state source start (.error error state)
  | acquireError {index : Int64} {error : Error} {next : State} :
      enumerateIterable source = true → enumerateStart start = .ok index → acquireEnumerate source state = .error error next →
      Enumerates state source start (.error error next)
  | run {index : Int64} {guard : Option Address} {cursor : SequentialCursor} {next : State} {out : Outcome Lists.Value} :
      enumerateIterable source = true → enumerateStart start = .ok index → acquireEnumerate source state = .ok (guard, cursor) next →
      EnumeratesSequential index cursor (enterIterator next guard) out →
      Enumerates state source start (restoreIterators next.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins

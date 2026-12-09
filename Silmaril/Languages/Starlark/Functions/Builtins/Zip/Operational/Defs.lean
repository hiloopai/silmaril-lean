module

public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration

/-- Setup validates even to the right of an empty column, and records each
acquired guard in argument order, including repeated aliases. It stops at
its first carrier or read error, before requesting any row. -/
inductive AcquiresZip : Nat → List Lists.Value → State → Outcome (List SequentialCursor) → List Address → Prop where
  | empty (position : Nat) (state : State) : AcquiresZip position [] state (.ok [] state) []
  | carrier {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state : State} :
      zipIterable value = false → AcquiresZip position (value :: rest) state (.error (.zipIterable position value) state) []
  | readError {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state next : State} {error : Error} :
      zipIterable value = true → acquireZipColumn value state = .error error next →
      AcquiresZip position (value :: rest) state (.error error next) []
  | tailError {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state next final : State}
      {guard : Option Address} {cursor : SequentialCursor} {error : Error} {guards : List Address} :
      zipIterable value = true → acquireZipColumn value state = .ok (guard, cursor) next →
      AcquiresZip (position + 1) rest (enterIterator next guard) (.error error final) guards →
      AcquiresZip position (value :: rest) state (.error error final) (guard.toList ++ guards)
  | column {position : Nat} {value : Lists.Value} {rest : List Lists.Value} {state next final : State}
      {guard : Option Address} {cursor : SequentialCursor} {cursors : List SequentialCursor} {guards : List Address} :
      zipIterable value = true → acquireZipColumn value state = .ok (guard, cursor) next →
      AcquiresZip (position + 1) rest (enterIterator next guard) (.ok cursors final) guards →
      AcquiresZip position (value :: rest) state (.ok (cursor :: cursors) final) (guard.toList ++ guards)

inductive ZipsRows (cursors : List Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : zipLimit < commonRemaining cursors →
      ZipsRows cursors state (.error (.zipWorkLimit (commonRemaining cursors)) state)
  | rows {rows : List (List Lists.Value)} {refs : List Lists.Value} {next : State} :
      commonRemaining cursors ≤ zipLimit → CollectsRows (commonRemaining cursors) cursors rows →
      AllocatesTupleRows state rows refs next → ZipsRows cursors state (allocate refs next)

/-- A known schedule exists only for all-counted columns. One rune cursor
selects the sequential schedule, including when other columns are empty. -/
inductive ZipColumns : List SequentialCursor → Option (List Cursor) → Prop where
  | empty : ZipColumns [] (some [])
  | unknown (ordinal : Bool) (cursor : RuneCursor) (rest : List SequentialCursor) :
      ZipColumns (.runes ordinal cursor :: rest) none
  | counted {rest : List SequentialCursor} {result : Option (List Cursor)} (cursor : Cursor) :
      ZipColumns rest result → ZipColumns (.counted cursor :: rest) (result.map (cursor :: ·))

inductive ZipsSequentialRows (columns : List SequentialCursor) (state : State) : Outcome Lists.Value → Prop where
  | counted {cursors : List Cursor} {out : Outcome Lists.Value} :
      ZipColumns columns (some cursors) → ZipsRows cursors state out → ZipsSequentialRows columns state out
  | cutoff {rows : List (List Lists.Value)} {frontier : List SequentialCursor} :
      ZipColumns columns none → ScansSequentialRows zipLimit columns rows (.limit frontier) →
      ZipsSequentialRows columns state (.error (.zipSequentialLimit zipLimit) state)
  | rows {rows : List (List Lists.Value)} {stop : SequentialRowsStop} {refs : List Lists.Value} {next : State} :
      ZipColumns columns none → ScansSequentialRows zipLimit columns rows stop →
      (match stop with | .limit _ => False | _ => True) →
      AllocatesTupleRows state rows refs next → ZipsSequentialRows columns state (allocate refs next)

inductive Zips (state : State) (values : List Lists.Value) : Outcome Lists.Value → Prop where
  | setupError {error : Error} {next : State} {guards : List Address} :
      AcquiresZip 1 values state (.error error next) guards →
      Zips state values (.error error { next with iterators := state.iterators })
  | run {cursors : List SequentialCursor} {next : State} {out : Outcome Lists.Value} {guards : List Address} :
      AcquiresZip 1 values state (.ok cursors next) guards → ZipsSequentialRows cursors next out →
      Zips state values (restoreIterators state.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins

module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.StableSort.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor CursorCollects SequentialCursor SequentialSteps BoundedPrefix
  acquireIterator enterIterator restoreIterators)

@[expose] def SortedBefore (heap : Heap) (reverse : Bool) (left right : Lists.Value) (out : Except Error Bool) : Prop :=
  if reverse then Comparison.OrderedAt heap .lt Comparison.defaultDepth right left out
  else Comparison.OrderedAt heap .lt Comparison.defaultDepth left right out

inductive SortsItems (reverse : Bool) (items : List Lists.Value) (state : State) : Outcome Lists.Value → Prop where
  | comparisonFault {ordered : List Lists.Value} {error : Error} :
      StableSort.Runs (SortedBefore state.heap reverse) items [] none (ordered, some error) →
      SortsItems reverse items state (.error error state)
  | result {ordered : List Lists.Value} :
      StableSort.Runs (SortedBefore state.heap reverse) items [] none (ordered, none) →
      SortsItems reverse items state (.ok (.list state.heap.size)
        { state with heap := state.heap.push ⟨.list ordered, false⟩ })

/-- No continuation premise on a live cutoff. On EOF the continuation
gets the complete sequence on the incoming stack (a rune view owns no guard). -/
inductive WithSortRunes {α : Type} (cursor : SequentialCursor)
    (uses : List Lists.Value → State → Outcome α → Prop) (state : State) : Outcome α → Prop where
  | cutoff {items tail} : BoundedPrefix sortedLimit cursor items tail → ¬ SequentialSteps tail none →
      WithSortRunes cursor uses state (.error (.sortedSequentialLimit sortedLimit) state)
  | reached {items tail out} : BoundedPrefix sortedLimit cursor items tail → SequentialSteps tail none →
      uses items state out → WithSortRunes cursor uses state (restoreIterators state.iterators out)

inductive SortsCursor (reverse : Bool) (cursor : Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : sortedLimit < cursor.remaining →
      SortsCursor reverse cursor state (.error (.sortedWorkLimit cursor.remaining) state)
  | comparisonFault {values ordered : List Lists.Value} {error : Error} :
      cursor.remaining ≤ sortedLimit → CursorCollects cursor values →
      StableSort.Runs (SortedBefore state.heap reverse) values [] none (ordered, some error) →
      SortsCursor reverse cursor state (.error error state)
  | result {values ordered : List Lists.Value} :
      cursor.remaining ≤ sortedLimit → CursorCollects cursor values →
      StableSort.Runs (SortedBefore state.heap reverse) values [] none (ordered, none) →
      SortsCursor reverse cursor state (allocate ordered state)

/-- Typed unpacking precedes acquisition, so parameter faults and unsupported
keys have no cursor effects. Sorting holds the guard until retirement. -/
inductive Sorts (state : State) (actual : Actual) : Outcome Lists.Value → Prop where
  | arguments {error : Error} : sortedArgs actual = .error error → Sorts state actual (.error error state)
  | readError {source : Lists.Value} {reverse : Bool} {error : Error} {next : State} :
      sortedArgs actual = .ok (source, reverse) → sortRuneSource source = none →
      acquireIterator source state = .error error next →
      Sorts state actual (.error error next)
  | result {source : Lists.Value} {reverse : Bool} {guard : Option Address} {cursor : Cursor}
      {next : State} {out : Outcome Lists.Value} :
      sortedArgs actual = .ok (source, reverse) → sortRuneSource source = none →
      acquireIterator source state = .ok (guard, cursor) next →
      SortsCursor reverse cursor (enterIterator next guard) out →
      Sorts state actual (restoreIterators next.iterators out)
  | runes {source : Lists.Value} {reverse : Bool} {cursor : SequentialCursor} {out : Outcome Lists.Value} :
      sortedArgs actual = .ok (source, reverse) → sortRuneSource source = some cursor →
      WithSortRunes cursor (SortsItems reverse) state out → Sorts state actual out

end Silmaril.Languages.Starlark.Functions.Builtins

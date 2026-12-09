module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Key.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Decorate.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Decorates WithCollected)

abbrev KeyBefore (heap : Heap) (reverse : Bool) (a b : Lists.Value × Lists.Value) :=
  SortedBefore heap reverse a.2 b.2

inductive SortsDecorated (reverse : Bool) (pairs : List (Lists.Value × Lists.Value))
    (state : State) : Outcome Lists.Value → Prop where
  | comparisonError {sorted : List (Lists.Value × Lists.Value)} {error : Error} : StableSort.Runs (KeyBefore state.heap reverse) pairs [] none (sorted, some error) →
      SortsDecorated reverse pairs state (.error error state)
  | success {sorted : List (Lists.Value × Lists.Value)} : StableSort.Runs (KeyBefore state.heap reverse) pairs [] none (sorted, none) →
      SortsDecorated reverse pairs state (allocate (sorted.map Prod.fst) state)

inductive SortsKeyItems (calls : Lists.Value → State → Outcome Lists.Value → Prop) (reverse : Bool)
    (items : List Lists.Value) (state : State) : Outcome Lists.Value → Prop where
  | keyError {error : Error} {reached : State} : Decorates calls items state (.error error reached) →
      SortsKeyItems calls reverse items state (.error error reached)
  | sorted {pairs : List (Lists.Value × Lists.Value)} {reached : State} {out : Outcome Lists.Value} : Decorates calls items state (.ok pairs reached) → SortsDecorated reverse pairs reached out →
      SortsKeyItems calls reverse items state out

abbrev SortsKeyAt (calls : Lists.Value → State → Outcome Lists.Value → Prop) (source : Lists.Value)
    (reverse : Bool) : State → Outcome Lists.Value → Prop :=
  match sortRuneSource source with
  | some cursor => WithSortRunes cursor (SortsKeyItems calls reverse)
  | none => WithCollected sortedLimit Error.sortedWorkLimit source (SortsKeyItems calls reverse)

end Silmaril.Languages.Starlark.Functions.Builtins

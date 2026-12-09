module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem sortedBefore_iff (heap : Heap) (reverse : Bool) (a b : Lists.Value) (out : Except Error Bool) :
    SortedBefore heap reverse a b out ↔ sortedBefore heap reverse a b = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.before_iff heap reverse a b out

theorem sortsItems_iff (reverse : Bool) (items : List Lists.Value) (state : State) (out : Outcome Lists.Value) :
    SortsItems reverse items state out ↔ sortedItems reverse items state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.items_iff reverse items state out

theorem sortRuneSource_codepoints (ordinal : Bool) (bytes : Array UInt8) :
    sortRuneSource (.stringCodepoints ordinal bytes) = some (.runes ordinal ⟨⟨bytes⟩, 0⟩) := rfl

/-- No-key sorting publishes one new mutable cell with the original
items, and changes no other state. -/
theorem sortsItems_layout {reverse : Bool} {items : List Lists.Value} {state final : State} {value : Lists.Value}
    (ran : SortsItems reverse items state (.ok value final)) :
    ∃ ordered, StableSort.Runs (SortedBefore state.heap reverse) items [] none (ordered, none) ∧
      ordered.Perm items ∧ value = .list state.heap.size ∧
      final = { state with heap := state.heap.push ⟨.list ordered, false⟩ } :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.items_layout ran

theorem withSortRunes_iff {α : Type} {use : List Lists.Value → Meaning α}
    {uses : List Lists.Value → State → Outcome α → Prop}
    (agree : ∀ items s o, uses items s o ↔ use items s = o)
    (cursor : SequentialCursor) (state : State) (out : Outcome α) :
    WithSortRunes cursor uses state out ↔ withSortRunes cursor use state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.withSortRunes_iff agree cursor state out

/-- A live frontier witnesses exactly the permitted visits and no change to
state. At EOF the continuation receives the complete saved sequence. -/
theorem withSortRunes_trace {α : Type} {cursor : SequentialCursor}
    {uses : List Lists.Value → State → Outcome α → Prop} {state : State} {out : Outcome α}
    (ran : WithSortRunes cursor uses state out) :
    ∃ items tail, BoundedPrefix sortedLimit cursor items tail ∧
      ((¬ SequentialSteps tail none ∧ items.length = sortedLimit ∧ out = .error (.sortedSequentialLimit sortedLimit) state) ∨
       (SequentialSteps tail none ∧ items = cursor.collect ∧ items.length ≤ sortedLimit ∧
        ∃ reached, uses items state reached ∧ out = restoreIterators state.iterators reached)) :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.withSortRunes_trace ran

theorem withSortRunes_iterators {α : Type} (cursor : SequentialCursor) (use : List Lists.Value → Meaning α) (s : State) :
    (finishState (withSortRunes cursor use s)).iterators = s.iterators :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.withSortRunes_iterators cursor use s

theorem sortsCursor_iff (reverse : Bool) (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    SortsCursor reverse cursor state out ↔ sortedCursor reverse cursor state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.cursor_iff reverse cursor state out

/-- Argument, acquisition, comparison and allocation phases agree on their
complete reached state. Comparison faults return the last reached error. -/
theorem sorts_iff (state : State) (actual : Actual) (out : Outcome Lists.Value) :
    Sorts state actual out ↔ sortedCall actual state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.sorted_iff state actual out

/-- No result allocation or heap write survives a fault or work cutoff. -/
theorem sorts_error_preserves {state final : State} {actual : Actual} {error : Error}
    (ran : Sorts state actual (.error error final)) : final = state :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.errors_preserve ran

theorem sorted_iterators (state : State) (actual : Actual) :
    (finishState (sortedCall actual state)).iterators = state.iterators :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.restores state actual

/-- The entire old heap is preserved; only one fresh mutable list is
allocated. Its fields permute the exact yielded objects and its run supplies
the stable tie-subsequence law `StableSort.runs_ties`. -/
theorem sortsCursor_layout {reverse : Bool} {cursor : Cursor} {state final : State} {value : Lists.Value}
    (ran : SortsCursor reverse cursor state (.ok value final)) :
    ∃ values, value = .list state.heap.size ∧ final.heap = state.heap.push ⟨.list values, false⟩ ∧
      StableSort.Runs (SortedBefore state.heap reverse) cursor.collect [] none (values, none) ∧
      values.Perm cursor.collect :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted.cursor_layout ran

end Silmaril.Languages.Starlark.Functions.Builtins

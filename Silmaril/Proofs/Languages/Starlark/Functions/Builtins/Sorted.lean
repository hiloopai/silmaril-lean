module

public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Comparison.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Thms
import Silmaril.Languages.Starlark.Lists.StableSort.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins

theorem before_iff (heap : Heap) (reverse : Bool) (a b : Value) (out : Except Error Bool) :
    SortedBefore heap reverse a b out ↔ sortedBefore heap reverse a b = out := by
  cases reverse with
  | false => exact Comparison.orderedAt_iff heap .lt Comparison.defaultDepth a b out
  | true => exact Comparison.orderedAt_iff heap .lt Comparison.defaultDepth b a out

theorem items_iff (reverse : Bool) (items : List Value) (state : State) (out : Outcome Value) :
    SortsItems reverse items state out ↔ sortedItems reverse items state = out := by
  have order := StableSort.runs_iff (before_iff state.heap reverse) items [] none
  constructor
  · intro ran
    cases ran with
    | comparisonFault h => simp only [sortedItems, StableSort.sort, (order _).mp h]
    | result h => simp only [sortedItems, StableSort.sort, (order _).mp h]; rfl
  · rintro rfl
    unfold sortedItems
    split
    · rename_i sorted error h
      exact .comparisonFault ((order (sorted, some error)).mpr h)
    · rename_i sorted h
      exact .result ((order (sorted, none)).mpr h)

theorem items_layout {reverse : Bool} {items : List Value} {state final : State} {value : Value}
    (ran : SortsItems reverse items state (.ok value final)) :
    ∃ ordered, StableSort.Runs (SortedBefore state.heap reverse) items [] none (ordered, none) ∧
      ordered.Perm items ∧ value = .list state.heap.size ∧
      final = { state with heap := state.heap.push ⟨.list ordered, false⟩ } := by
  cases ran with
  | result order => exact ⟨_, order, StableSort.runs_perm order, rfl, rfl⟩

theorem withSortRunes_iff {α : Type} {use : List Value → Meaning α}
    {uses : List Value → State → Outcome α → Prop}
    (agree : ∀ items s o, uses items s o ↔ use items s = o)
    (cursor : SequentialCursor) (state : State) (out : Outcome α) :
    WithSortRunes cursor uses state out ↔ withSortRunes cursor use state = out := by
  constructor
  · intro ran
    cases ran with
    | @cutoff items tail read live =>
      have openTail : tail.exhausted = false := Bool.eq_false_iff.mpr fun h => live ((sequentialExhausted_iff _).mp h)
      simp only [withSortRunes, (boundedPrefix_iff ..).mp read, openTail, Bool.false_eq_true, ite_false]
    | reached read done called =>
      simp only [withSortRunes, (boundedPrefix_iff ..).mp read, (sequentialExhausted_iff _).mpr done,
        ite_true, (agree ..).mp called]
  · rintro rfl
    rcases scan : cursor.boundedPrefix sortedLimit with ⟨items, tail⟩
    have read := (boundedPrefix_iff ..).mpr scan
    cases ended : tail.exhausted with
    | false =>
      simp only [withSortRunes, scan, ended, Bool.false_eq_true, ite_false]
      exact .cutoff read fun h => Bool.noConfusion (ended.symm.trans ((sequentialExhausted_iff _).mpr h))
    | true =>
      simp only [withSortRunes, scan, ended, ite_true]
      exact .reached read ((sequentialExhausted_iff _).mp ended) ((agree ..).mpr rfl)

theorem withSortRunes_trace {α : Type} {cursor : SequentialCursor}
    {uses : List Value → State → Outcome α → Prop} {state : State} {out : Outcome α}
    (ran : WithSortRunes cursor uses state out) :
    ∃ items tail, BoundedPrefix sortedLimit cursor items tail ∧
      ((¬ SequentialSteps tail none ∧ items.length = sortedLimit ∧ out = .error (.sortedSequentialLimit sortedLimit) state) ∨
       (SequentialSteps tail none ∧ items = cursor.collect ∧ items.length ≤ sortedLimit ∧
        ∃ reached, uses items state reached ∧ out = restoreIterators state.iterators reached)) := by
  cases ran with
  | cutoff read live => exact ⟨_, _, read, .inl ⟨live, (boundedPrefix_length read).2 live, rfl⟩⟩
  | reached read ended called =>
    have full := boundedPrefix_collect read
    rw [sequential_collect_end ended, List.append_nil] at full
    exact ⟨_, _, read, .inr ⟨ended, full.symm, (boundedPrefix_length read).1, _, called, rfl⟩⟩

theorem withSortRunes_iterators {α : Type} (cursor : SequentialCursor) (use : List Value → Meaning α) (s : State) :
    (finishState (withSortRunes cursor use s)).iterators = s.iterators := by
  rcases scan : cursor.boundedPrefix sortedLimit with ⟨items, tail⟩
  simp only [withSortRunes, scan]
  split
  · cases use items s <;> rfl
  · rfl

theorem cursor_iff (reverse : Bool) (cursor : Cursor) (state : State) (out : Outcome Value) :
    SortsCursor reverse cursor state out ↔ sortedCursor reverse cursor state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff limit => simp [sortedCursor, Nat.not_le.mpr limit]
    | comparisonFault limit collected ordered | result limit collected ordered =>
      simp [sortedCursor, sortedItems, limit, StableSort.sort, (cursorCollects_iff_collect ..).mp collected,
        (StableSort.runs_iff (before_iff state.heap reverse) ..).mp ordered]
  · rintro rfl
    by_cases limit : cursor.remaining ≤ sortedLimit
    · have collected := (cursorCollects_iff_collect cursor cursor.collect).mpr rfl
      cases order : StableSort.sort (sortedBefore state.heap reverse) cursor.collect with
      | mk values fault =>
        have sorted := (StableSort.runs_iff (before_iff state.heap reverse) ..).mpr order
        cases fault with
        | none => simpa [sortedCursor, sortedItems, limit, order] using SortsCursor.result limit collected sorted
        | some => simpa [sortedCursor, sortedItems, limit, order] using SortsCursor.comparisonFault limit collected sorted
    · simpa [sortedCursor, limit] using (SortsCursor.cutoff (reverse := reverse) (state := state) (Nat.lt_of_not_ge limit))

theorem sorted_iff (state : State) (actual : Actual) (out : Outcome Value) :
    Sorts state actual out ↔ sortedCall actual state = out := by
  constructor
  · intro ran
    cases ran with
    | arguments checked => simp [sortedCall, checked]; rfl
    | readError checked counted read => simp [sortedCall, checked, sortedAt, counted, bind, EStateM.bind, read]
    | result checked counted read sorted =>
      simp [sortedCall, checked, sortedAt, counted, bind, EStateM.bind, read, (cursor_iff ..).mp sorted]
    | runes checked setup sorted =>
      simp only [sortedCall, checked, sortedAt, setup, (withSortRunes_iff (items_iff _) ..).mp sorted]
  · rintro rfl
    cases checked : sortedArgs actual with
    | error =>
      rw [sortedCall, checked]
      exact .arguments checked
    | ok pair =>
      obtain ⟨source, reverse⟩ := pair
      cases setup : sortRuneSource source with
      | some cursor =>
        simpa only [sortedCall, checked, sortedAt, setup] using
          Sorts.runes checked setup ((withSortRunes_iff (items_iff reverse) cursor state _).mpr rfl)
      | none =>
        cases read : acquireIterator source state with
        | error => simpa [sortedCall, checked, sortedAt, setup, bind, EStateM.bind, read] using Sorts.readError checked setup read
        | ok pair next =>
          obtain ⟨guard, cursor⟩ := pair
          simpa [sortedCall, checked, sortedAt, setup, bind, EStateM.bind, read] using Sorts.result checked setup read
            ((cursor_iff reverse cursor (enterIterator next guard) _).mpr rfl)

theorem errors_preserve {state final : State} {actual : Actual} {error : Error}
    (ran : Sorts state actual (.error error final)) : final = state := by
  suffices ∀ out, Sorts state actual out →
      match out with | .ok _ _ => True | .error _ final => final = state from this _ ran
  intro out ran
  cases ran with
  | arguments => rfl
  | @readError source _ _ _ _ _ read =>
    simpa only [read, finishState] using acquireIterator_finishState source state
  | @result source _ guard _ _ _ _ _ read sorted =>
    have same := acquireIterator_finishState source state
    simp only [read, finishState] at same
    cases sorted with
    | cutoff | comparisonFault => cases guard <;> exact same
    | result => trivial
  | runes _ _ ran =>
    cases ran with
    | cutoff => rfl
    | reached _ _ sorted =>
      cases sorted with
      | comparisonFault => rfl
      | result => trivial

theorem restores (state : State) (actual : Actual) :
    (finishState (sortedCall actual state)).iterators = state.iterators := by
  suffices ∀ out, Sorts state actual out → (finishState out).iterators = state.iterators from
    this _ ((sorted_iff state actual _).mpr rfl)
  intro out ran
  cases ran with
  | arguments => rfl
  | @readError source _ _ _ _ _ read =>
    simpa only [read, finishState] using congrArg State.iterators (acquireIterator_finishState source state)
  | @result source _ _ _ _ out _ _ read _ =>
    have same := congrArg State.iterators (acquireIterator_finishState source state)
    simp only [read, finishState] at same
    cases out <;> exact same
  | runes _ _ ran =>
    cases ran with
    | cutoff => rfl
    | @reached _ _ out _ _ _ => cases out <;> rfl

theorem cursor_layout {reverse : Bool} {cursor : Cursor} {state final : State} {value : Value}
    (ran : SortsCursor reverse cursor state (.ok value final)) :
    ∃ values, value = .list state.heap.size ∧ final.heap = state.heap.push ⟨.list values, false⟩ ∧
      StableSort.Runs (SortedBefore state.heap reverse) cursor.collect [] none (values, none) ∧
      values.Perm cursor.collect := by
  cases ran with
  | result _ collected sorted =>
    rw [(cursorCollects_iff_collect ..).mp collected]
    exact ⟨_, rfl, rfl, sorted, StableSort.runs_perm sorted⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Sorted

module

public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration

/-- A cutoff has no cursor-step or allocation premise. A successful step
sequence saves the actual references and appends exactly one mutable cell. -/
inductive ReversesCursor (cursor : Cursor) (state : State) : Outcome Lists.Value → Prop where
  | cutoff : reversedLimit < cursor.remaining →
      ReversesCursor cursor state (.error (.reversedWorkLimit cursor.remaining) state)
  | result {values : List Lists.Value} :
      cursor.remaining ≤ reversedLimit → CursorCollects cursor values →
      ReversesCursor cursor state (.ok (.list state.heap.size)
        { state with heap := state.heap.push ⟨.list values.reverse, false⟩ })

/-- Keep the counted preflight, or record the exact reached codepoint
prefix and its frontier. On EOF reverse only that full materialization. -/
inductive ReversesSequential (state : State) : SequentialCursor → Outcome Lists.Value → Prop where
  | counted {cursor : Cursor} {out : Outcome Lists.Value} :
      ReversesCursor cursor state out → ReversesSequential state (.counted cursor) out
  | cutoff {ordinal : Bool} {cursor : RuneCursor} {values : List Lists.Value} {tail : SequentialCursor} :
      BoundedPrefix reversedLimit (.runes ordinal cursor) values tail → ¬ SequentialSteps tail none →
      ReversesSequential state (.runes ordinal cursor) (.error (.reversedSequentialLimit reversedLimit) state)
  | result {ordinal : Bool} {cursor : RuneCursor} {values : List Lists.Value} {tail : SequentialCursor} :
      BoundedPrefix reversedLimit (.runes ordinal cursor) values tail → SequentialSteps tail none →
      ReversesSequential state (.runes ordinal cursor) (.ok (.list state.heap.size)
        { state with heap := state.heap.push ⟨.list values.reverse, false⟩ })

inductive Reverses (source : Lists.Value) (state : State) : Outcome Lists.Value → Prop where
  | carrier : reversedIterable source = false → Reverses source state (.error (.builtinType .reversed source) state)
  | readError {error : Error} {next : State} :
      reversedIterable source = true → acquireReversedSequential source state = .error error next →
      Reverses source state (.error error next)
  | reached {guard : Option Address} {cursor : SequentialCursor} {next : State} {out : Outcome Lists.Value} :
      reversedIterable source = true → acquireReversedSequential source state = .ok (guard, cursor) next →
      ReversesSequential (enterIterator next guard) cursor out →
      Reverses source state (restoreIterators next.iterators out)

end Silmaril.Languages.Starlark.Functions.Builtins

module

public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Reversed

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem reversesCursor_iff (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    ReversesCursor cursor state out ↔ reverseCursor cursor state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.reversesCursor_iff cursor state out

theorem acquireReversedSequential_runes (ordinal : Bool) (bytes : Array UInt8) (state : State) :
    acquireReversedSequential (.stringCodepoints ordinal bytes) state =
      .ok (none, .runes ordinal ⟨⟨bytes⟩, 0⟩) state := rfl

theorem reverseSequential_counted (cursor : Cursor) : reverseSequential (.counted cursor) = reverseCursor cursor := rfl

theorem reversesSequential_iff (cursor : SequentialCursor) (state : State) (out : Outcome Lists.Value) :
    ReversesSequential state cursor out ↔ reverseSequential cursor state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.reversesSequential_iff cursor state out

/-- Successful reversal requires a complete forward traversal; a live
frontier records exactly the allowed visits and no result allocation. -/
theorem reversesRune_trace {ordinal : Bool} {cursor : RuneCursor} {state : State} {out : Outcome Lists.Value}
    (ran : ReversesSequential state (.runes ordinal cursor) out) :
    ∃ values tail, BoundedPrefix reversedLimit (.runes ordinal cursor) values tail ∧
      match out with
      | .error error reached => ¬ SequentialSteps tail none ∧ values.length = reversedLimit ∧
          error = .reversedSequentialLimit reversedLimit ∧ reached = state
      | .ok result reached => SequentialSteps tail none ∧ values.length ≤ reversedLimit ∧
          result = .list state.heap.size ∧ reached = { state with heap := state.heap.push ⟨.list values.reverse, false⟩ } :=
  Proofs.Languages.Starlark.Functions.Builtins.reversesRune_trace ran

theorem reverses_iff (source : Lists.Value) (state : State) (out : Outcome Lists.Value) :
    Reverses source state out ↔ reversedAt source state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.reverses_iff source state out

/-- On failure the entire reached state is unchanged. On success only one
fresh mutable list is appended, containing the original references. -/
theorem reverses_exact {source : Lists.Value} {state : State} {out : Outcome Lists.Value}
    (ran : Reverses source state out) :
    match out with
    | .error _ reached => reached = state
    | .ok result reached => ∃ guard cursor,
        acquireReversedSequential source state = .ok (guard, cursor) state ∧
        cursor.collect.length ≤ reversedLimit ∧ result = .list state.heap.size ∧
        reached = { state with heap := state.heap.push ⟨.list cursor.collect.reverse, false⟩ } :=
  Proofs.Languages.Starlark.Functions.Builtins.reverses_exact ran

theorem reversed_iterators (source : Lists.Value) (state : State) :
    (finishState (reversedAt source state)).iterators = state.iterators :=
  Proofs.Languages.Starlark.Functions.Builtins.reversed_iterators source state

end Silmaril.Languages.Starlark.Functions.Builtins

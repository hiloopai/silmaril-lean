module

public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem acquireReversed_state (source : Value) (state : State) :
    finishState (acquireReversed source state) = state := by
  cases source <;> simp only [acquireReversed.eq_def]
  all_goals try exact acquireIterator_finishState _ _
  rw [map_finishState]
  exact projectCell_finishState _ _ _

theorem reversesCursor_iff (cursor : Cursor) (state : State) (out : Outcome Value) :
    ReversesCursor cursor state out ↔ reverseCursor cursor state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff large => simp only [reverseCursor, Nat.not_le.mpr large, ite_false]; rfl
    | result small read =>
      simp only [reverseCursor, small, ite_true, (cursorCollects_iff_collect ..).mp read]
      rfl
  · rintro rfl
    unfold reverseCursor
    split
    · exact .result (by assumption) ((cursorCollects_iff_collect ..).mpr rfl)
    · exact .cutoff (Nat.lt_of_not_ge (by assumption))

private theorem acquireSequential_state (source : Value) (state : State) :
    finishState (acquireReversedSequential source state) = state := by
  cases source <;> simp only [acquireReversedSequential.eq_def, map_finishState, acquireReversed_state]
  rfl

theorem reversesSequential_iff (cursor : SequentialCursor) (state : State) (out : Outcome Value) :
    ReversesSequential state cursor out ↔ reverseSequential cursor state = out := by
  constructor
  · intro ran
    cases ran with
    | counted counted => exact (reversesCursor_iff ..).mp counted
    | @cutoff _ _ _ tail read live =>
      have openTail : tail.exhausted = false := Bool.eq_false_iff.mpr (fun ended => live ((sequentialExhausted_iff _).mp ended))
      simp only [reverseSequential, (boundedPrefix_iff ..).mp read, openTail, Bool.false_eq_true, ite_false]
      rfl
    | result read done =>
      simp only [reverseSequential, (boundedPrefix_iff ..).mp read, (sequentialExhausted_iff _).mpr done, ite_true]
      rfl
  · rintro rfl
    cases cursor with
    | counted cursor => exact .counted ((reversesCursor_iff cursor state _).mpr rfl)
    | runes ordinal cursor =>
      rcases scan : (SequentialCursor.runes ordinal cursor).boundedPrefix reversedLimit with ⟨values, tail⟩
      have read := (boundedPrefix_iff ..).mpr scan
      cases ended : tail.exhausted with
      | false =>
        simp only [reverseSequential, scan, ended, Bool.false_eq_true, ite_false]
        exact .cutoff read (fun h => Bool.noConfusion (ended.symm.trans ((sequentialExhausted_iff _).mpr h)))
      | true =>
        simp only [reverseSequential, scan, ended, ite_true]
        exact .result read ((sequentialExhausted_iff _).mp ended)

theorem reversesRune_trace {ordinal : Bool} {cursor : RuneCursor} {state : State} {out : Outcome Value}
    (ran : ReversesSequential state (.runes ordinal cursor) out) :
    ∃ values tail, BoundedPrefix reversedLimit (.runes ordinal cursor) values tail ∧
      match out with
      | .error error reached => ¬ SequentialSteps tail none ∧ values.length = reversedLimit ∧
          error = .reversedSequentialLimit reversedLimit ∧ reached = state
      | .ok result reached => SequentialSteps tail none ∧ values.length ≤ reversedLimit ∧
          result = .list state.heap.size ∧ reached = { state with heap := state.heap.push ⟨.list values.reverse, false⟩ } := by
  cases ran with
  | cutoff read live => exact ⟨_, _, read, live, (boundedPrefix_length read).2 live, rfl, rfl⟩
  | result read done => exact ⟨_, _, read, done, (boundedPrefix_length read).1, rfl, rfl⟩

private theorem sequential_exact {cursor : SequentialCursor} {state : State} {out : Outcome Value}
    (ran : ReversesSequential state cursor out) :
    match out with
    | .error _ reached => reached = state
    | .ok result reached => cursor.collect.length ≤ reversedLimit ∧ result = .list state.heap.size ∧
        reached = { state with heap := state.heap.push ⟨.list cursor.collect.reverse, false⟩ } := by
  cases ran with
  | counted counted =>
    cases counted with
    | cutoff => rfl
    | result bound read =>
      simpa [SequentialCursor.collect, (cursorCollects_iff_collect ..).mp read, cursorCollects_length read] using bound
  | cutoff => rfl
  | result read done =>
    simpa [boundedPrefix_collect read, sequential_collect_end done] using (boundedPrefix_length read).1

theorem reverses_iff (source : Value) (state : State) (out : Outcome Value) :
    Reverses source state out ↔ reversedAt source state = out := by
  constructor
  · intro ran
    cases ran with
    | carrier refused => simp [reversedAt, refused]; rfl
    | readError valid read => simp [reversedAt, valid, bind, EStateM.bind, read]
    | reached valid read ran =>
      simp [reversedAt, valid, bind, EStateM.bind, read, (reversesSequential_iff ..).mp ran]
  · rintro rfl
    cases valid : reversedIterable source with
    | false =>
      simp only [reversedAt, valid, Bool.false_eq_true, ite_false]
      exact .carrier valid
    | true =>
      cases read : acquireReversedSequential source state with
      | error error next =>
        simpa [reversedAt, valid, bind, EStateM.bind, read] using Reverses.readError valid read
      | ok pair next =>
        obtain ⟨guard, cursor⟩ := pair
        simpa [reversedAt, valid, bind, EStateM.bind, read] using
          Reverses.reached valid read ((reversesSequential_iff cursor (enterIterator next guard) _).mpr rfl)

theorem reverses_exact {source : Value} {state : State} {out : Outcome Value}
    (ran : Reverses source state out) :
    match out with
    | .error _ reached => reached = state
    | .ok result reached => ∃ guard cursor,
        acquireReversedSequential source state = .ok (guard, cursor) state ∧
        cursor.collect.length ≤ reversedLimit ∧ result = .list state.heap.size ∧
        reached = { state with heap := state.heap.push ⟨.list cursor.collect.reverse, false⟩ } := by
  cases ran with
  | carrier => rfl
  | readError _ read => simpa only [read, finishState] using acquireSequential_state source state
  | @reached guard cursor next out _ read ran =>
    have same : next = state := by simpa only [read, finishState] using acquireSequential_state source state
    subst next
    have layout := sequential_exact ran
    cases out with
    | error error reached =>
      change reached = enterIterator state guard at layout
      subst reached
      cases guard <;> rfl
    | ok value reached =>
      obtain ⟨bound, identity, rfl⟩ := layout
      refine ⟨guard, cursor, read, bound, ?_, ?_⟩
      · cases guard <;> exact identity
      · cases guard <;> rfl

theorem reversed_iterators (source : Value) (state : State) :
    (finishState (reversedAt source state)).iterators = state.iterators := by
  suffices ∀ out, Reverses source state out → (finishState out).iterators = state.iterators from
    this _ ((reverses_iff source state _).mpr rfl)
  intro out ran
  cases out with
  | error error reached => rw [show reached = state from reverses_exact ran]; rfl
  | ok value reached => obtain ⟨_, _, _, _, _, rfl⟩ := reverses_exact ran; rfl

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins

module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Bounded.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

private theorem prefix_go {fuel cursor values tail} (ran : BoundedPrefix fuel cursor values tail) (acc : List Value) :
    SequentialCursor.boundedPrefix.go fuel cursor acc = (acc.reverse ++ values, tail) := by
  induction ran generalizing acc with
  | limit => simp [SequentialCursor.boundedPrefix.go]
  | ended read => simp [SequentialCursor.boundedPrefix.go, (sequentialSteps_iff ..).mp read]
  | next read _ ih =>
    simp [SequentialCursor.boundedPrefix.go, (sequentialSteps_iff ..).mp read, ih, List.append_assoc]

private theorem prefix_total (fuel : Nat) (cursor : SequentialCursor) : ∃ values tail, BoundedPrefix fuel cursor values tail := by
  induction fuel generalizing cursor with
  | zero => exact ⟨_, _, .limit cursor⟩
  | succ fuel ih =>
    cases read : cursor.advance with
    | none => exact ⟨_, _, .ended ((sequentialSteps_iff ..).mpr read)⟩
    | some pair =>
      obtain ⟨item, rest⟩ := pair
      obtain ⟨_, _, more⟩ := ih rest
      exact ⟨_, _, .next ((sequentialSteps_iff ..).mpr read) more⟩

theorem boundedPrefix_iff (fuel : Nat) (cursor : SequentialCursor) (values : List Value) (tail : SequentialCursor) :
    BoundedPrefix fuel cursor values tail ↔ cursor.boundedPrefix fuel = (values, tail) := by
  have exactPrefix {values tail} (ran : BoundedPrefix fuel cursor values tail) :
      cursor.boundedPrefix fuel = (values, tail) := by simpa [SequentialCursor.boundedPrefix] using prefix_go ran []
  refine ⟨exactPrefix, fun eq => ?_⟩
  obtain ⟨_, _, ran⟩ := prefix_total fuel cursor
  rw [exactPrefix ran] at eq
  cases eq
  exact ran

theorem boundedPrefix_collect {fuel cursor values tail} (ran : BoundedPrefix fuel cursor values tail) :
    cursor.collect = values ++ tail.collect := by
  induction ran with
  | limit | ended => rfl
  | next step _ ih => rw [sequential_collect_next step, ih]; rfl

theorem boundedPrefix_length {fuel cursor values tail} (ran : BoundedPrefix fuel cursor values tail) :
    values.length ≤ fuel ∧ (¬ SequentialSteps tail none → values.length = fuel) := by
  induction ran with
  | limit => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | ended done => exact ⟨Nat.zero_le _, fun notEnd => (notEnd done).elim⟩
  | next _ _ ih => exact ⟨Nat.succ_le_succ ih.1, fun notEnd => congrArg Nat.succ (ih.2 notEnd)⟩

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration

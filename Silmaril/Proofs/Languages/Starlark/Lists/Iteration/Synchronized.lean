module

public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

theorem row_iff (cursors : List Cursor) (out : Option (List Value × List Cursor)) :
    StepsRow cursors out ↔ advanceRow cursors = out := by
  constructor
  · intro ran
    induction ran with
    | empty => rfl
    | endColumn step => simp [advanceRow, step, bind, Option.bind]
    | endTail step _ ih | cell step _ ih => simp [advanceRow, step, ih, bind, Option.bind, pure]
  · rintro rfl
    induction cursors with
    | nil => exact .empty
    | cons cursor rest ih =>
      cases step : cursor.advance with
      | none => simpa [advanceRow, step, bind, Option.bind] using (StepsRow.endColumn (rest := rest) step)
      | some pair =>
        obtain ⟨value, next⟩ := pair
        cases tail : advanceRow rest with
        | none =>
          rw [tail] at ih
          simpa [advanceRow, step, tail, bind, Option.bind] using StepsRow.endTail step ih
        | some row =>
          obtain ⟨values, cursors⟩ := row
          rw [tail] at ih
          simpa [advanceRow, step, tail, bind, Option.bind, pure] using StepsRow.cell step ih

theorem rows_iff (count : Nat) (cursors : List Cursor) (rows : List (List Value)) :
    CollectsRows count cursors rows ↔ synchronizedRows count cursors = rows := by
  constructor
  · intro ran
    induction ran with
    | done => rfl
    | short step => simp [synchronizedRows, (row_iff ..).mp step]
    | step step _ ih => simp [synchronizedRows, (row_iff ..).mp step, ih]
  · rintro rfl
    induction count generalizing cursors with
    | zero => exact .done _
    | succ count ih =>
      cases step : advanceRow cursors with
      | none => simpa [synchronizedRows, step] using (CollectsRows.short (count := count) ((row_iff ..).mpr step))
      | some result =>
        obtain ⟨row, rest⟩ := result
        simpa [synchronizedRows, step] using CollectsRows.step ((row_iff ..).mpr step) (ih rest)

theorem shortest (count : Nat) (head : Cursor) (tail : List Cursor) :
    count ≤ commonRemaining (head :: tail) ↔ ∀ cursor ∈ head :: tail, count ≤ cursor.remaining := by
  induction tail generalizing head with
  | nil => simp [commonRemaining]
  | cons next rest ih => simp [commonRemaining, Nat.le_min, ih]

private theorem advance_positive (cursor : Cursor) (positive : 0 < cursor.remaining) :
    ∃ value next, cursor.advance = some (value, next) := by
  cases cursor with
  | items items => cases items <;> simp_all [Cursor.remaining, Cursor.advance]
  | dictKeys rows => cases rows <;> simp_all [Cursor.remaining, Cursor.advance]
  | range current step count => cases count <;> simp_all [Cursor.remaining, Cursor.advance]
  | stringElems bytes offset | stringElemOrds bytes offset =>
    have inBounds : offset < bytes.size := by simp only [Cursor.remaining] at positive; omega
    simp [Cursor.advance, inBounds]

private theorem row_available (count : Nat) (cursors : List Cursor)
    (available : ∀ cursor ∈ cursors, count + 1 ≤ cursor.remaining) :
    ∃ row next, advanceRow cursors = some (row, next) ∧ ∀ cursor ∈ next, count ≤ cursor.remaining := by
  induction cursors with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons cursor rest ih =>
    have plenty := available cursor (by simp)
    obtain ⟨value, after, step⟩ := advance_positive cursor (Nat.zero_lt_of_lt plenty)
    obtain ⟨row, next, tail, stays⟩ := ih (fun c mem => available c (by simp [mem]))
    refine ⟨value :: row, after :: next, by simp [advanceRow, step, tail, bind, Option.bind, pure], ?_⟩
    have decreased := Cursor.advance_remaining step
    simp only [List.mem_cons]
    rintro c (rfl | member)
    · omega
    · exact stays c member

theorem rows_length (count : Nat) (cursors : List Cursor)
    (available : ∀ cursor ∈ cursors, count ≤ cursor.remaining) : (synchronizedRows count cursors).length = count := by
  induction count generalizing cursors with
  | zero => rfl
  | succ count ih =>
    obtain ⟨row, next, step, stays⟩ := row_available count cursors available
    simp [synchronizedRows, step, ih next stays]

theorem common_length (cursors : List Cursor) :
    (synchronizedRows (commonRemaining cursors) cursors).length = commonRemaining cursors := by
  cases cursors with
  | nil => rfl
  | cons c cs => exact rows_length _ _ ((shortest _ c cs).mp (Nat.le_refl _))

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Synchronized

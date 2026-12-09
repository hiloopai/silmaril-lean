module

public import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Sequential.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration.SequentialRows

open Silmaril.Languages.Starlark.Lists.Iteration

private theorem row_sound {columns : List SequentialCursor} {row : SequentialRow}
    (ran : SequentialRowSteps columns row) : stepSequentialRow columns = row := by
  induction ran with
  | empty => rfl
  | endHere read => simp [stepSequentialRow, (sequentialSteps_iff ..).mp read]
  | full read _ ih | short read _ ih => simp [stepSequentialRow, (sequentialSteps_iff ..).mp read, ih]

private theorem row_total (columns : List SequentialCursor) : SequentialRowSteps columns (stepSequentialRow columns) := by
  induction columns with
  | nil => exact .empty
  | cons cursor rest ih =>
    cases read : cursor.advance with
    | none => simpa [stepSequentialRow, read] using
        SequentialRowSteps.endHere (rest := rest) ((sequentialSteps_iff ..).mpr read)
    | some cell =>
      obtain ⟨item, next⟩ := cell
      have step := (sequentialSteps_iff ..).mpr read
      cases tail : stepSequentialRow rest with
      | full cells =>
        rw [tail] at ih
        simpa [stepSequentialRow, read, tail] using SequentialRowSteps.full step ih
      | short cells ended unread =>
        rw [tail] at ih
        simpa [stepSequentialRow, read, tail] using SequentialRowSteps.short step ih

theorem row_iff (columns : List SequentialCursor) (row : SequentialRow) :
    SequentialRowSteps columns row ↔ stepSequentialRow columns = row :=
  ⟨row_sound, fun eq => eq ▸ row_total columns⟩

theorem row_end {columns : List SequentialCursor} {row : SequentialRow} (ran : SequentialRowSteps columns row) :
    rowHasEnd columns = (match row with | .full _ => false | .short .. => true) := by
  have live {cursor item next} (read : SequentialSteps cursor (some (item, next))) : cursor.exhausted = false :=
    Bool.eq_false_iff.mpr fun done => by
      have eq := (sequentialSteps_iff ..).mp ((sequentialExhausted_iff cursor).mp done)
      rw [(sequentialSteps_iff ..).mp read] at eq
      contradiction
  induction ran with
  | empty => rfl
  | endHere read => simp [rowHasEnd, (sequentialExhausted_iff _).mpr read]
  | full read _ ih | short read _ ih => simpa [rowHasEnd, live read] using ih

private theorem row_live (columns : List SequentialCursor) :
    rowHasEnd columns = false ↔ ∀ column ∈ columns, ¬ SequentialSteps column none := by
  simp only [rowHasEnd, List.any_eq_false, ← sequentialExhausted_iff]

private theorem scan_sound {fuel columns rows stop} (ran : ScansSequentialRows fuel columns rows stop) :
    scanSequentialRows fuel columns = (rows, stop) := by
  induction ran with
  | empty fuel => cases fuel <;> rfl
  | @cutoff columns live nonempty =>
    cases columns with
    | nil => exact (nonempty rfl).elim
    | cons => simp [scanSequentialRows, (row_live _).mpr live]
  | @eof fuel columns cells ended unread row =>
    have step := row_sound row
    have atEnd := row_end row
    cases columns with
    | nil => simp [stepSequentialRow] at step
    | cons => cases fuel <;> simp [scanSequentialRows, step, atEnd]
  | row step _ ih => simp [scanSequentialRows, row_sound step, ih]

private theorem scan_total (fuel : Nat) (columns : List SequentialCursor) :
    ScansSequentialRows fuel columns (scanSequentialRows fuel columns).1 (scanSequentialRows fuel columns).2 := by
  induction fuel generalizing columns with
  | zero =>
    cases columns with
    | nil => exact .empty _
    | cons column columns =>
      have ran := row_total (column :: columns)
      cases read : stepSequentialRow (column :: columns) with
      | full cells =>
        rw [read] at ran
        have live := row_end ran
        simpa [scanSequentialRows, live] using
          ScansSequentialRows.cutoff ((row_live _).mp live) (List.cons_ne_nil _ _)
      | short cells ended unread =>
        rw [read] at ran
        simpa [scanSequentialRows, row_end ran, read] using ScansSequentialRows.eof (fuel := 0) ran
  | succ fuel ih =>
    cases columns with
    | nil => exact .empty _
    | cons column columns =>
      have ran := row_total (column :: columns)
      cases read : stepSequentialRow (column :: columns) with
      | full cells =>
        rw [read] at ran
        simpa [scanSequentialRows, read] using ScansSequentialRows.row ran (ih (cells.map Prod.snd))
      | short cells ended unread =>
        rw [read] at ran
        simpa [scanSequentialRows, read] using ScansSequentialRows.eof (fuel := fuel + 1) ran

theorem scan_iff (fuel : Nat) (columns : List SequentialCursor) (rows) (stop) :
    ScansSequentialRows fuel columns rows stop ↔ scanSequentialRows fuel columns = (rows, stop) := by
  refine ⟨scan_sound, fun eq => ?_⟩
  have total := scan_total fuel columns
  rw [eq] at total
  exact total

theorem scan_count {fuel columns rows stop} (ran : ScansSequentialRows fuel columns rows stop) :
    rows.length ≤ fuel ∧ (match stop with | .limit _ => rows.length = fuel | _ => True) := by
  induction ran with
  | empty => exact ⟨Nat.zero_le _, trivial⟩
  | cutoff => exact ⟨Nat.le_refl _, rfl⟩
  | eof => exact ⟨Nat.zero_le _, trivial⟩
  | @row fuel column columns cells rows stop _ _ ih =>
    refine ⟨Nat.succ_le_succ ih.1, ?_⟩
    cases stop <;> simp_all

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration.SequentialRows

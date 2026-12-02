module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Defs
import Silmaril.Formats.Arrow.RowSlice.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow

open Silmaril.Formats.Parquet.FlatProjection
open Silmaril.Formats.Parquet.FlatProjection.Events
open Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow (assemble assembleBatch)
open Silmaril.Formats.Arrow.RowSlice
open Silmaril.Relational

theorem assemble_exact {α : Type} (window : Window) (slots : List α) (cuts : List Nat)
    (coverage : cuts.sum = slots.length) : assemble window slots cuts = window.select slots := by
  induction cuts generalizing window slots with
  | nil =>
    have empty : slots = [] := List.length_eq_zero_iff.mp coverage.symm
    simp [assemble, Window.select, empty]
  | cons count cuts ih =>
    simp only [List.sum_cons] at coverage
    have bound : count ≤ slots.length := by omega
    have rest : cuts.sum = (slots.drop count).length := by simp only [List.length_drop]; omega
    rw [assemble, ih _ _ rest]
    calc
      _ = window.select (slots.take count ++ slots.drop count) := by
        simp only [Window.select, Window.after, List.drop_append, List.take_append, List.length_drop,
          List.length_take, Nat.min_eq_left bound]
      _ = _ := by rw [List.take_append_drop]

private theorem sequence_pointwise {ε : Type} {n : Nat} {α : Fin n → Type}
    (read : (i : Fin n) → Except ε (α i)) (values : (i : Fin n) → α i)
    (each : ∀ i, read i = .ok (values i)) : sequence read = .ok values := by
  induction n with
  | zero => rw [sequence, show (fun i : Fin 0 => i.elim0) = values from funext fun i => i.elim0]
  | succ n ih =>
    have rest := ih (fun i : Fin n => read i.succ) (fun i => values i.succ) (fun i => each i.succ)
    have same : Fin.cases (motive := α) (values 0) (fun i => values i.succ) = values :=
      funext fun i => Fin.cases (by simp) (fun j => by simp) i
    simp [sequence, each 0, rest, same, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem assembleBatch_exact {schema : Scan.Schema String Kind} (batch : Scan.Columns schema Cell)
    (cuts : Fin schema.width → {counts : List Nat // counts.sum = batch.rowCount})
    (window : Window) (failure : (i : Fin schema.width) → Nat → Events.RowWindow.Error) :
    assembleBatch batch cuts window failure = .ok (sliceBatch window batch) := by
  unfold assembleBatch
  let expected := sliceBatch window batch
  change (do
    let columns ← sequence (α := fun i => Column (schema.kind i).2 (window.keptCount batch.rowCount)) _
    pure (⟨window.keptCount batch.rowCount, fun i => (columns i).val, fun i => (columns i).property⟩ : Scan.Columns schema Cell)) = .ok expected
  rw [sequence_pointwise _ (fun i => ⟨expected.values i, expected.length_eq i⟩)]
  · rfl
  · intro i
    have exactValues := assemble_exact window (batch.values i) (cuts i).val
      ((cuts i).property.trans (batch.length_eq i).symm)
    have length := expected.length_eq i
    change (window.select (batch.values i)).length = window.keptCount batch.rowCount at length
    simp only [exactValues, length, dite_true, Pure.pure, Except.pure]
    rfl

theorem readWindows_exact {checked : Events.Checked} {limits : Events.RowWindow.Limits} {group : Nat} {windows : List Window}
    {batches : List (Scan.Columns checked.schema Cell)}
    (opened : Events.RowWindow.readWindows checked limits group windows = .ok batches) :
    ∃ batch, checked.readGroup limits.reader group = .ok batch ∧
      batches = windows.map (fun window => sliceBatch window batch) := by
  unfold Events.RowWindow.readWindows at opened
  simp only [Bind.bind, Except.bind] at opened
  split at opened
  next => simp at opened
  next =>
    split at opened
    next => simp at opened
    next =>
      cases full : checked.readGroup limits.reader group with
      | error cause => simp [full, Except.mapError] at opened
      | ok batch =>
        simp only [full, Except.mapError] at opened
        split at opened
        next => simp at opened
        next =>
          split at opened
          next => simp at opened
          next cuts _ =>
            split at opened
            next => simp at opened
            next =>
              refine ⟨batch, rfl, ?_⟩
              rw [show (windows.mapM fun window => assembleBatch batch cuts window (fun i actual =>
                    .coverage group i.val (checked.bindings i).ordinal (window.keptCount batch.rowCount) actual)) =
                  .ok (windows.map fun window => sliceBatch window batch) by
                simp only [assembleBatch_exact]
                exact List.mapM_pure (m := Except Events.RowWindow.Error)]
                at opened
              exact (Except.ok.inj opened).symm

theorem readWindows_sourceError {checked : Events.Checked} {limits : Events.RowWindow.Limits} {group : Nat} {windows : List Window}
    {cause : Events.Error} (width : checked.width ≤ limits.reader.primitive.maxFields)
    (count : windows.length ≤ limits.maxWindows)
    (failed : checked.readGroup limits.reader group = .error cause) :
    Events.RowWindow.readWindows checked limits group windows = .error (.source cause) := by
  simp [Events.RowWindow.readWindows, Nat.not_lt.mpr width, Nat.not_lt.mpr count, failed,
    Except.mapError, Bind.bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow

module

public import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs
import all Silmaril.Formats.Parquet.ColumnIndex.Signed.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Thms
import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Formats.Parquet.Plain.ByteArray.Utf8.Thms
import Silmaril.Formats.Arrow.RowSlice.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query

open Silmaril.Formats Silmaril.Relational
open Parquet
open Parquet.FlatProjection.Events.RowWindow.Query
open Parquet.FlatProjection.Events (readGroup_columns ColumnError)
open Parquet.FlatProjection.Events.Logical
open Parquet.FlatColumn.Window
open Parquet.Snapshot.FlatInt32.Pruning (Comparison)
open Arrow.RowSlice (Window sliceBatch rows_sliceBatch)

private theorem decode_encoded {ε : Type} (invalid : Nat → ε) (strings : List (Option String))
    (start : Nat) :
    (((strings.map (Option.map fun s => (⟨s.toByteArray⟩ : Bytes))).zipIdx start).mapM
      (Plain.ByteArray.Utf8.decodeSlotWith invalid)) = .ok strings := by
  induction strings generalizing start with
  | nil => rfl
  | cons text rest ih =>
    have recover (s : String) : String.fromUTF8? s.toByteArray = some s := by
      rw [String.fromUTF8?, dite_eq_left s.isValidUTF8]
      congr
    cases text <;> simp [Plain.ByteArray.Utf8.decodeSlotWith, List.zipIdx_cons, List.mapM_cons,
      Option.mapM, recover, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem decode_window (window : Window) {group : Nat} {raw : List (Option Bytes)}
    {strings : List (Option String)} (decoded : Plain.ByteArray.Utf8.decodeSlots group raw = .ok strings) :
    Plain.ByteArray.Utf8.decodeSlots group (window.select raw) = .ok (window.select strings) := by
  rw [← Plain.ByteArray.Utf8.decodeSlots_exact decoded]
  simp only [Window.select, ← List.map_drop, ← List.map_take]
  exact decode_encoded _ _ 0

variable {pair : Pair} {limits : Limits} {group : Nat}

private theorem full_signed {batch : pair.Batch}
    (full : pair.native.readGroup limits.reader group = .ok batch) :
    ColumnIndex.Signed.readFull limits.signed pair.number group = .ok (batch.values 0) := by
  have read := (readGroup_columns.mp full).2 0
  change (ColumnIndex.Signed.readFull limits.signed pair.number group).mapError ColumnError.int32 =
    .ok (batch.values 0) at read
  cases physical : ColumnIndex.Signed.readFull limits.signed pair.number group with
  | error cause => simp [physical, Except.mapError] at read
  | ok slots =>
    simp only [physical, Except.mapError] at read
    exact congrArg Except.ok (Except.ok.inj read)

private theorem full_text {batch : pair.Batch} {slots : List (Option Bytes)}
    (full : pair.native.readGroup limits.reader group = .ok batch)
    (raw : FlatColumn.readColumn pair.text limits.reader.primitive.column.column Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeByteArray limits.reader.primitive.column pair.textLayout) group = .ok slots) :
    Plain.ByteArray.Utf8.decodeSlots group slots = .ok (batch.values 1) := by
  have read := (readGroup_columns.mp full).2 1
  change (do
    let raw ← (FlatColumn.readColumn pair.text limits.reader.primitive.column.column Plain.ByteArray.File.policy
      (Int32ByteArrayGroup.decodeByteArray limits.reader.primitive.column pair.textLayout) group).mapError
      (ColumnError.utf8 ∘ Plain.ByteArray.Utf8.Error.physical)
    (Plain.ByteArray.Utf8.decodeSlots group raw).mapError ColumnError.utf8) = .ok (batch.values 1) at read
  cases decoded : Plain.ByteArray.Utf8.decodeSlots group slots with
  | error cause => simp [raw, decoded, Except.mapError, Bind.bind, Except.bind] at read
  | ok strings =>
    simp only [raw, decoded, Except.mapError, Bind.bind, Except.bind] at read
    exact congrArg Except.ok (Except.ok.inj read)

private theorem finOne (i : Fin 1) : i = 0 := Fin.ext (by have bound := i.isLt; omega)

private theorem assemble_exact (batch : pair.Batch) (windows : List Window)
    (numbers texts : Window → List Nat) (slots : List (Option Bytes))
    (decoded : Plain.ByteArray.Utf8.decodeSlots group slots = .ok (batch.values 1)) :
    pair.assemble group
      (windows.map fun w => ⟨w.select (batch.values 0), numbers w⟩)
      (windows.map fun w => ⟨w.select slots, texts w⟩) =
    .ok (windows.map fun w => sliceBatch w batch) := by
  induction windows with
  | nil => rfl
  | cons window rest ih =>
    let sliced := sliceBatch window batch
    have sameLength : (window.select (batch.values 1)).length =
        (window.select (batch.values 0)).length :=
      (sliced.length_eq 1).trans (sliced.length_eq 0).symm
    have batchEq : pair.batch (window.select (batch.values 0)) (window.select (batch.values 1))
        sameLength = sliced := by
      apply AlignedColumns.ext (sliced.length_eq 0)
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      have only : j = 0 := finOne j
      cases only
      rfl
    simp [Pair.assemble, decode_window window decoded, Except.mapError, Bind.bind, Except.bind,
      ih, Pure.pure, Except.pure, batchEq]
    split
    next => rfl
    next different => exact False.elim (different sameLength)

private theorem bound_logical (pair : Pair) : bind pair.native.schema = .ok pair.logical := by
  let computed : Binding pair.native.schema :=
    Fin.cases (motive := fun i => Arrow.FieldType ×
      (Parquet.FlatProjection.Events.Cell (pair.native.schema.kind i).2 → Arrow.Value))
      (pair.logical 0) (fun i => Fin.cases (pair.logical 1) (fun j => j.elim0) i)
  have admitted : bind pair.native.schema = .ok computed := rfl
  rw [admitted]
  apply congrArg Except.ok
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [finOne j]
  rfl

theorem normalize_collect (pair : Pair) (batches : List pair.Batch) :
    (pair.normalize batches).collect =
      .ok ⟨⟨pair.logical.schema, (batches.flatMap (·.toRows)).map pair.logical.row⟩, .eos⟩ :=
  collect_ofParquet ⟨batches, .eos⟩ (bound_logical pair)

private theorem map_select {α β : Type} (window : Window) (f : α → β) (rows : List α) :
    (window.select rows).map f = window.select (rows.map f) := by
  simp only [Window.select, List.map_take, List.map_drop]

private theorem collect_window_batches (batch : pair.Batch) (windows : List Window) :
    (pair.normalize (windows.map fun w => sliceBatch w batch)).collect =
      .ok ⟨⟨pair.logical.schema, windows.flatMap (fun w =>
        w.select (batch.toRows.map pair.logical.row))⟩, .eos⟩ := by
  rw [normalize_collect, List.flatMap_map, List.map_flatMap]
  have columns : (fun window => ((sliceBatch window batch).toRows).map pair.logical.row) =
      fun w => w.select (batch.toRows.map pair.logical.row) := by
    funext window
    rw [rows_sliceBatch, map_select]
  rw [columns]

private def extract (pair : Pair) (row : Scan.Row pair.logical.schema Arrow.Dictionary.Stream.Mixed.Values.Events.Cell) : Option Int32 :=
  Internal.int32Row row ⟨0, Nat.zero_lt_succ 1⟩

private theorem extract_exact (pair : Pair) (batch : pair.Batch) :
    (batch.toRows.map pair.logical.row).map (extract pair) = batch.values 0 := by
  have column : batch.toRows.map (· 0) = batch.values 0 :=
    congrArg (fun (columns : pair.Batch) => columns.values 0) (AlignedColumns.ofRows_toRows batch)
  rw [List.map_map, ← column]
  apply congrArg (fun f => batch.toRows.map f)
  funext row
  change extract pair (pair.logical.row row) = row 0
  cases selected : row 0 <;>
    simp [extract, Internal.int32Row, Binding.row, Pair.logical, Binding.schema, selected] <;> rfl

private theorem predicate_exact (pair : Pair) (comparison : Comparison) (value : Int32) :
    int32Predicate ⟨0, comparison, value⟩ pair.logical.schema =
      fun row => (extract pair row).map (comparison.test · value) := by
  funext row
  have inside : (⟨0, comparison, value⟩ : Snapshot.FlatInt32.Pruning.Query).column <
      (Internal.int32Schema pair.logical.schema).width := Nat.zero_lt_succ 1
  rw [int32Predicate, Snapshot.FlatInt32.Pruning.Query.predicate, dite_eq_left inside]
  rfl

private theorem sliced_scan (prepared : Prepared limits group) (batch : prepared.pair.Batch)
    (full : prepared.pair.native.readGroup limits.reader group = .ok batch)
    (comparison : Comparison) (value : Int32) (selection : Selection) :
    Arrow.Events.EventStream.Equivalent
      (scanInt32 (prepared.pair.normalize ((prepared.windows comparison value).map (sliceBatch · batch)))
        ⟨0, comparison, value⟩ selection)
      (prepared.reference comparison value selection) := by
  have reference : prepared.reference comparison value selection =
      scanInt32 (prepared.pair.normalize [batch]) ⟨0, comparison, value⟩ selection := by
    simp [Prepared.reference, Pair.normalize, Parquet.FlatProjection.Events.Checked.traceGroups, full]
  rw [reference]
  unfold Arrow.Events.EventStream.Equivalent
  rw [collect_scanInt32, collect_scanInt32, collect_window_batches, normalize_collect]
  have safe := prepared.predicate.filter_retained comparison value
    (batch.toRows.map prepared.pair.logical.row) (extract prepared.pair)
    (full_signed full) (extract_exact prepared.pair batch)
  have rowsEqual : ((prepared.windows comparison value).flatMap (fun w =>
        w.select (batch.toRows.map prepared.pair.logical.row))).filter
        (fun row => ((extract prepared.pair row).map (comparison.test · value)).getD false) =
      (batch.toRows.map prepared.pair.logical.row).filter
        (fun row => ((extract prepared.pair row).map (comparison.test · value)).getD false) := by
    simpa only [Prepared.windows, Parquet.FlatProjection.Events.RowWindow.retainedWindows, List.flatMap_map,
      Function.comp_def, Window.select] using safe
  simp only [Except.map, List.flatMap_cons, List.flatMap_nil, List.append_nil, predicate_exact, Scan.select]
  rw [rowsEqual]

theorem execute_equivalent (prepared : Prepared limits group) {budget : Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection}
    {request : Request prepared budget comparison value selection}
    {result : Execution prepared.pair}
    (ran : prepared.execute request = .ok result) :
    Arrow.Events.EventStream.Equivalent
      (scanInt32 (prepared.pair.normalize result.batches) ⟨0, comparison, value⟩ selection)
      (prepared.reference comparison value selection) := by
  obtain ⟨batch, full⟩ := prepared.full
  cases readNumber : prepared.numberPlan.read { budget with maxWork := request.numberWork } request.windows with
  | error cause => simp [Prepared.execute, readNumber, Except.mapError, Bind.bind, Except.bind] at ran
  | ok numbers =>
    cases readText : prepared.textPlan.read { budget with maxWork := request.textWork } request.windows with
    | error cause =>
      simp [Prepared.execute, readNumber, readText, Except.mapError, Bind.bind, Except.bind] at ran
    | ok texts =>
      obtain ⟨ints, intFull, numberEq⟩ := prepared.numberPlan.read_exact readNumber
      obtain ⟨raw, rawFull, textEq⟩ := prepared.textPlan.read_exact readText
      have intEq : ints = batch.values 0 := Except.ok.inj (intFull.symm.trans (full_signed full))
      have assembly : prepared.pair.assemble group numbers texts =
          .ok (request.windows.map fun w => sliceBatch w batch) := by
        rw [numberEq, textEq, intEq]
        exact assemble_exact batch request.windows _ _ raw (full_text full rawFull)
      simp only [Prepared.execute, readNumber, readText, Except.mapError, Bind.bind, Except.bind,
        assembly, Pure.pure, Except.pure] at ran
      cases ran
      rw [request.retained]
      exact sliced_scan prepared batch full comparison value selection

theorem full_read (prepared : Prepared limits group) :
    ∃ batch, prepared.pair.native.readGroup limits.reader group = .ok batch :=
  prepared.full

theorem run_equivalent (prepared : Prepared limits group) {budget : Selective.Limits}
    {comparison : Comparison} {value : Int32} {selection : Selection} {result : Result}
    (ran : prepared.run budget comparison value selection = .ok result) :
    Arrow.Events.EventStream.Equivalent result.stream (prepared.reference comparison value selection) := by
  cases plan : prepared.plan budget comparison value selection with
  | error cause => simp [Prepared.run, plan, Bind.bind, Except.bind] at ran
  | ok request =>
    cases executed : prepared.execute request with
    | error cause => simp [Prepared.run, plan, executed, Bind.bind, Except.bind] at ran
    | ok output =>
      simp only [Prepared.run, plan, executed, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
      cases ran
      exact execute_equivalent prepared executed

theorem openFile_exact {limits : Parquet.FlatProjection.Events.Limits} {source : Bytes}
    {numberOrdinal textOrdinal : Nat} {pair : Pair}
    (bound : Pair.openFile limits source numberOrdinal textOrdinal = .ok pair) :
    pair.snapshot.bytes = source ∧ pair.number.columnOrdinal = numberOrdinal ∧
      pair.text.columnOrdinal = textOrdinal := by
  cases opened : Parquet.FlatProjection.Events.openFile limits source #[numberOrdinal, textOrdinal] with
  | error cause => simp [Pair.openFile, opened, Except.mapError, Bind.bind, Except.bind] at bound
  | ok native =>
    have ⟨snapshot, width, bindings⟩ := Parquet.FlatProjection.Events.openFile_exact opened
    simp only [Pair.openFile, opened, Except.mapError, Bind.bind, Except.bind] at bound
    split at bound
    next enough =>
      have intOrdinal := (bindings ⟨0, Nat.zero_lt_of_lt enough⟩).2
      have textOrdinal := (bindings ⟨1, enough⟩).2
      split at bound
      next name layout integer heq =>
        split at bound
        next tname tlayout text annotation teq =>
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at bound
          subst pair
          refine ⟨Snapshot.check_bytes snapshot, ?_, ?_⟩
          · simpa [heq, Parquet.FlatProjection.Events.Bound.ordinal, FlatProjection.Bound.ordinal,
              FlatProjection.Bound.binding] using intOrdinal
          · simpa [teq, Parquet.FlatProjection.Events.Bound.ordinal, FlatProjection.Bound.ordinal,
              FlatProjection.Bound.binding] using textOrdinal
        next => cases bound
      next => cases bound
    next => cases bound

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.RowWindow.Query

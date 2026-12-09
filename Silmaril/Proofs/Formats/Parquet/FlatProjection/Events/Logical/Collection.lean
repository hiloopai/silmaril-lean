module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Logical

open Silmaril.Formats Silmaril.Relational
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open _root_.Silmaril.Formats.Parquet.FlatProjection.Events.Logical

variable {Cause : Type}

theorem batch_rows {source : ParquetSchema} (binding : Binding source)
    (batch : Scan.Columns source Parquet.FlatProjection.Events.Cell) :
    (binding.batch batch).toRows = batch.toRows.map binding.row := by
  unfold AlignedColumns.toRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext row i
  simp [Binding.batch, Function.comp_apply, List.get_eq_getElem]
  rfl

theorem collect_parquet {source : ParquetSchema}
    (trace : Arrow.Events.Trace source Parquet.FlatProjection.Events.Cell Parquet.FlatProjection.Events.Error)
    {binding : Binding source} (admitted : bind source = .ok binding) :
    (ofParquet (Cause := Cause) (.ok ⟨source, trace⟩)).collect =
      .ok ⟨⟨binding.schema, trace.rows.map binding.row⟩, mapTermination Error.parquet trace.termination⟩ := by
  simp only [ofParquet, admitted,
    Arrow.Events.EventStream.collect, Except.map, Arrow.Events.Trace.collect, Arrow.Events.Trace.rows]
  rw [List.flatMap_map, List.map_flatMap]
  have rows : trace.batches.flatMap (fun batch => (binding.batch batch).toRows) =
      trace.batches.flatMap (fun batch => batch.toRows.map binding.row) :=
    congrArg (fun f => trace.batches.flatMap f) (funext (batch_rows binding))
  rw [rows]

private theorem row_injective {s : Schema} :
    Function.Injective (fun row : Scan.Row s Values.Events.Cell => List.ofFn (α := Option Arrow.Value) fun (i : Fin s.width) => row i) := by
  intro a b eq
  funext i
  have point := congrArg (fun row : Arrow.Row => row[i.val]?) eq
  simpa [List.getElem?_ofFn, i.isLt] using point

private theorem labels_injective :
    Function.Injective (fun schema : Schema => List.ofFn schema.kind) := by
  rintro ⟨width, labels⟩ ⟨otherWidth, otherLabels⟩ eq
  have size : width = otherWidth := by simpa using congrArg List.length eq
  subst otherWidth
  congr 1
  funext i
  have point := congrArg (fun out : List (String × Arrow.FieldType) => out[i.val]?) eq
  simpa [List.getElem?_ofFn, i.isLt] using point

private theorem observe_injective :
    Function.Injective (fun obs : Arrow.Events.Observation String Values.Events.Cell (Error Cause) =>
      (List.ofFn obs.table.schema.kind, Values.Events.tableRows obs.table, obs.termination)) := by
  rintro ⟨⟨s, rows⟩, stop⟩ ⟨⟨s', rows'⟩, stop'⟩ eq
  have same : s = s' := labels_injective (congrArg Prod.fst eq)
  subst s'
  have data := congrArg Prod.snd eq
  obtain ⟨equal, hstop⟩ := Prod.mk.inj data
  let encode (row : Scan.Row s Values.Events.Cell) : Arrow.Row :=
    List.ofFn fun (i : Fin s.width) => row i
  have hrows : rows = rows' :=
    (List.map_inj_right (f := encode) (fun _ _ eq => row_injective (s := s) eq)).mp equal
  cases hrows
  cases hstop
  rfl

theorem equivalent_iff_collectRows {left right : Stream Cause} :
    Arrow.Events.EventStream.Equivalent left right ↔ collectRows left = collectRows right := by
  change left.collect = right.collect ↔ _
  unfold collectRows
  constructor
  · exact congrArg _
  · generalize left.collect = a
    generalize right.collect = b
    cases a <;> cases b
    · intro same
      exact congrArg Except.error (Except.error.inj same)
    · intro impossible; cases impossible
    · intro impossible; cases impossible
    · intro same
      exact congrArg Except.ok (observe_injective (Except.ok.inj same))

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Logical

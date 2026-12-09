module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Defs
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Thms
import Silmaril.Formats.Arrow.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning

open Silmaril.Formats Silmaril.Relational
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open _root_.Silmaril.Formats.Parquet.FlatProjection.Events.Logical
open _root_.Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning
open _root_.Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning.Internal (Covers CellFits Certified)
open Parquet.Footer.Statistics.Int32 (Bounds)
open Parquet.Snapshot.FlatInt32.Pruning (Comparison Query)

open _root_.Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Internal (int32Row)

variable {Cause : Type}

private theorem row_cell_fits {schema : ParquetSchema} {binding : Binding schema}
    {column : Fin schema.width} {bound : Bounds}
    {batch : Scan.Columns schema Parquet.FlatProjection.Events.Cell}
    (covers : Covers binding column bound batch)
    {row : Scan.Row binding.schema Values.Events.Cell} (member : row ∈ (binding.batch batch).toRows) :
    CellFits bound (row column) := by
  obtain ⟨index, point⟩ := List.mem_ofFn.mp member
  rw [← point]
  exact covers _ (List.get_mem _ _)

private theorem present_fits {schema : Schema} (bound : Bounds) (row : Scan.Row schema Values.Events.Cell)
    (column : Fin schema.width) {value : Int32} (picked : (int32Row row) column = some value)
    (fits : CellFits bound (row column)) : bound.Contains value := by
  cases cell : row column with
  | none => simp [int32Row, cell] at picked
  | some tag =>
    cases tag with
    | utf8 text => simp [CellFits, cell] at fits
    | int32 number =>
      cases kind : (schema.kind column).2 <;>
        simp [int32Row, cell, kind] at picked
      subst value
      simpa [CellFits, cell] using fits

theorem certifiedGroup_rejected {schema : ParquetSchema} (binding : Binding schema)
    (column : Fin schema.width) (query : Query) (position : query.column = column.val)
    (bound : Bounds) (batch : Scan.Columns schema Parquet.FlatProjection.Events.Cell)
    (covers : Covers binding column bound batch) (excluded : query.excludes bound = true) :
    ∀ row ∈ (binding.batch batch).toRows,
      (int32Predicate query binding.schema row).getD false = false := by
  intro row member
  apply query.predicate_rejected bound [int32Row row] ?_ excluded _ (List.mem_cons_self ..)
  intro viewed single i atColumn value picked
  have same : viewed = int32Row row := by simpa using single
  have index : i = column := Fin.ext (atColumn.trans position)
  subst viewed
  subst i
  exact present_fits bound row column picked (row_cell_fits covers member)

private def readRows (native : Parquet.FlatProjection.Events.Checked) (limits : Parquet.FlatProjection.Events.Limits)
    (binding : Binding native.schema) (group : Nat) :
    Except (Parquet.FlatProjection.Events.Logical.Error Cause) (Scan.Table binding.schema Values.Events.Cell) :=
  ((native.readGroup limits group).mapError Parquet.FlatProjection.Events.Logical.Error.parquet).map fun batch =>
    (binding.batch batch).toRows

private def source (native : Parquet.FlatProjection.Events.Checked) (limits : Parquet.FlatProjection.Events.Limits)
    (binding : Binding native.schema) :
    Parquet.Reader.Source Nat binding.schema Values.Events.Cell (Parquet.FlatProjection.Events.Logical.Error Cause) where
  groups := native.indices
  readGroup := readRows native limits binding
  close _ := .ok ()

private theorem denote_native (native : Parquet.FlatProjection.Events.Checked)
    (limits : Parquet.FlatProjection.Events.Limits) (binding : Binding native.schema) (groups : List Nat) :
    Parquet.Reader.denoteGroups (readRows (Cause := Cause) native limits binding) groups =
      let trace := native.traceGroups limits groups
      (trace.batches.map fun batch => (binding.batch batch).toRows,
        mapTermination Parquet.FlatProjection.Events.Logical.Error.parquet trace.termination) := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    cases decoded : native.readGroup limits group <;>
      simp [Parquet.Reader.denoteGroups, readRows, Parquet.FlatProjection.Events.Checked.traceGroups,
        decoded, Except.mapError, Except.map, mapTermination, ih]

private theorem native_equivalent (native : Parquet.FlatProjection.Events.Checked)
    (limits : Parquet.FlatProjection.Events.Limits) (binding : Binding native.schema)
    (admitted : bind native.schema = .ok binding) (groups : List Nat) :
    Arrow.Events.EventStream.Equivalent
      (Parquet.Reader.readAll (.ok ⟨binding.schema, { source (Cause := Cause) native limits binding with groups }⟩))
      (ofParquet (.ok ⟨native.schema, native.traceGroups limits groups⟩)) := by
  unfold Arrow.Events.EventStream.Equivalent
  rw [Parquet.Reader.collect_readAll]
  simp only [Parquet.Reader.denote, Except.map, source, denote_native, ofParquet, admitted,
    Arrow.Events.EventStream.collect, Arrow.Events.Trace.collect, Arrow.Events.Trace.rows,
    List.flatMap_def, List.map_map, Function.comp_def]

variable {limits : Parquet.FlatProjection.Events.Limits} {input : Bytes} {ordinals : Array Nat} {position : Nat}

private theorem skipped_safe (checked : Checked limits input ordinals position)
    (comparison : Comparison) (value : Int32) :
    let query := Query.mk position comparison value
    let original := source (Cause := Cause) checked.native limits checked.binding
    ∀ group ∈ original.groups, query.keep checked.bounds group = false →
      ∃ rows, original.readGroup group = .ok rows ∧
        ∀ row ∈ rows, (int32Predicate query checked.binding.schema row).getD false = false := by
  dsimp only [source]
  intro group original skipped
  unfold Query.keep at skipped
  split at skipped
  · rename_i bound found
    obtain ⟨batch, decoded, covers⟩ := checked.certified group original bound found
    have excluded : (Query.mk position comparison value).excludes bound = true := by simpa using skipped
    exact ⟨(checked.binding.batch batch).toRows, by simp [readRows, decoded, Except.map, Except.mapError],
      certifiedGroup_rejected checked.binding checked.column _ checked.atPosition.symm bound batch covers excluded⟩
  · cases skipped

theorem scan_equivalent (checked : Checked limits input ordinals position)
    (comparison : Comparison) (value : Int32) (selection : (s : Schema) → Scan.Projection s) :
    Arrow.Events.EventStream.Equivalent (checked.scan (Cause := Cause) comparison value selection)
      (scanInt32 (readParquet limits input ordinals) ⟨position, comparison, value⟩ selection) := by
  let query := Query.mk position comparison value
  let original := source (Cause := Cause) checked.native limits checked.binding
  have pruned := Parquet.Reader.scan_readAll_filterGroups original (query.keep checked.bounds)
    selection (int32Predicate query) (skipped_safe (Cause := Cause) checked comparison value)
  have sameWide := (native_equivalent (Cause := Cause) checked.native limits checked.binding checked.admitted
    checked.native.indices).scan selection (int32Predicate query)
  have sameNarrow := (native_equivalent (Cause := Cause) checked.native limits checked.binding checked.admitted
    (checked.retainedGroups comparison value)).scan selection (int32Predicate query)
  simp only [readParquet, Parquet.FlatProjection.Events.readAll, checked.opened, Except.map]
  exact sameNarrow.symm.trans (pruned.symm.trans sameWide)

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Logical.Int32Pruning

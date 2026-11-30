module

public import Silmaril.Formats.Sqlite.ResultInterop.Parquet.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Thms
import Silmaril.Formats.Parquet.MixedV1Writer.FromIpc.Thms
import Silmaril.Formats.Parquet.MixedV1Writer.Multi.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.File.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Relational.NamedTable.MixedIpc.Export.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Parquet

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.MixedV1Writer
open Silmaril.Formats.Parquet.MixedV1Writer.FromIpc (field physicalOrder prepareOrdered toRow)
open Silmaril.Formats.Relational.NamedTable.MixedIpc
open Silmaril.Formats.Sqlite.ResultInterop (toTable fromTable toTable_ok_iff)
open Silmaril.Formats.Sqlite.ResultInterop.Parquet

private theorem groupPairs_toRow (pairs : List Pair) :
    FromParquet.groupPairs (pairs.map toRow) = pairs := by
  have cell (pair : Pair) : ((toRow pair).1, (toRow pair).2.map Bytes.toList) = pair := by
    rcases pair with ⟨integer, _ | blob⟩ <;> simp [toRow]
  simp [FromParquet.groupPairs, List.map_map, Function.comp_def, cell]

private theorem readGroups_emitted {limits : WriteLimits} {descriptor : Descriptor} {pairs : List Pair}
    {plan : Multi.Input} {output : Multi.Encoded}
    (planned : prepareOrdered ⟨descriptor, [pairs]⟩ = .ok plan)
    (emitted : Multi.emitOrdered (physicalOrder descriptor) limits.writer plan = .ok output) :
    readGroups limits.readback descriptor output.bytes = .ok [pairs.map toRow] := by
  obtain ⟨_, intField, byteField, _⟩ := FromIpc.prepareOrdered_exact planned
  obtain ⟨_, _, rowCap, _, verified, _⟩ := Multi.emitOrdered_checked emitted
  obtain ⟨_, _, counts, _, footer, _⟩ := verified
  obtain ⟨projection, opened, groupCount, indexed⟩ := FromIpc.emit_indexed_of_plan planned emitted
  have first : projection.readGroup limits.readback.group 0 = .ok (pairs.map toRow) :=
    (indexed ⟨0, by change 0 < 1; decide⟩).1
  have snapshot := (Int32ByteArrayGroup.openFile_snapshot opened).1
  have metadata := Snapshot.check_metadata snapshot footer
  have names : (projection.snapshot.metadata.schema.map Footer.SchemaElement.name).tail =
      fieldNames descriptor := by
    rw [metadata, fieldNames]
    cases physicalOrder descriptor <;>
      simp [Multi.metadataOrdered, Multi.Input.intIndex, Multi.Input.byteIndex, intField, byteField,
        MixedV1Writer.columnIndex, MixedV1Writer.byteSchema, MixedV1Writer.Order.columns,
        MixedV1Writer.Order.arrange, FlatInt32Writer.Compact.ColumnIndex.schema, field]
  have bounded : projection.snapshot.metadata.numRows.toNat ≤ limits.readback.maxFileRows := by
    rw [metadata]
    have sumCast (groups : List Multi.Pages) :
        (groups.map (fun pages => (pages.index.rows : Int))).sum =
          Int.ofNat (groups.map (·.index.rows)).sum := by
      induction groups with
      | nil => rfl
      | cons head tail ih => simp [ih, Int.natCast_add]
    change (output.groups.map (fun pages => (pages.index.rows : Int))).sum.toNat ≤ limits.readback.maxFileRows
    rw [sumCast]
    change (output.groups.map (·.index.rows)).sum ≤ limits.readback.maxFileRows
    rw [counts]
    exact rowCap
  have low : Int32ByteArrayGroup.openFile limits.readback.group output.bytes (field descriptor.integer)
      (field descriptor.binary) = .ok projection := opened
  obtain ⟨checked, admitted, same⟩ := Int32ByteArrayGroup.File.openFile_of_projection low bounded
  have oneGroup : projection.snapshot.groupCount = 1 := groupCount
  simp [readGroups, admitted, same, names, oneGroup, first, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem decode_encode {limits : WriteLimits} {descriptor : Descriptor} {source : List (List SqlValue)}
    {wire : Bytes} (written : encode limits descriptor source = .ok wire) :
    ∃ table : Scan.Table descriptor.schema Cell,
      toTable descriptor source = .ok table ∧
      decode limits.readback descriptor wire = .ok ⟨table, source⟩ := by
  unfold encode at written
  split at written
  · simp at written
  cases converted : toTable descriptor source with
  | error cause => simp [converted, Except.mapError, Bind.bind, Except.bind] at written
  | ok table =>
    let pairs := table.map (Export.rowPair descriptor)
    have pairDef : table.map (Export.rowPair descriptor) = pairs := rfl
    cases planned : prepareOrdered ⟨descriptor, [pairs]⟩ with
    | error cause => simp [converted, pairDef, planned, Except.mapError,
        Bind.bind, Except.bind] at written
    | ok plan =>
      cases emitted : Multi.emitOrdered (physicalOrder descriptor) limits.writer plan with
      | error cause => simp [converted, pairDef, planned, emitted, Except.mapError,
          Bind.bind, Except.bind, Except.map] at written
      | ok output =>
        simp only [converted, pairDef, planned, emitted, Except.mapError,
          Bind.bind, Except.bind, Except.map] at written
        have same : output.bytes = wire := Except.ok.inj written
        subst wire
        have read := readGroups_emitted planned emitted
        have tableExact : pairs.map descriptor.row = table := by
          simp [pairs, List.map_map, Function.comp_def, Export.row_rowPair]
        have restored := (toTable_ok_iff descriptor source table).mp converted
        exact ⟨table, rfl, by simp [decode, read, groupPairs_toRow, tableExact, restored,
          Bind.bind, Except.bind, Except.mapError, Except.map]⟩

theorem decode_toTable {limits : Int32ByteArrayGroup.File.Limits} {descriptor : Descriptor}
    {wire : Bytes} {result : Readback descriptor} (read : decode limits descriptor wire = .ok result) :
    toTable descriptor result.rows = .ok result.table := by
  unfold decode at read
  cases readGroupsOk : readGroups limits descriptor wire with
  | error cause => simp [readGroupsOk, Bind.bind, Except.bind] at read
  | ok groups =>
    simp only [readGroupsOk, Bind.bind, Except.bind] at read
    generalize (groups.flatMap FromParquet.groupPairs).map descriptor.row = table at read
    cases restored : fromTable descriptor table with
    | error cause => simp [restored, Except.mapError, Except.map] at read
    | ok rows =>
      simp only [restored, Except.mapError, Except.map] at read
      cases read
      exact (toTable_ok_iff descriptor rows table).mpr restored

theorem decode_reencode {limits : Int32ByteArrayGroup.File.Limits} {sink : WriteLimits}
    {descriptor : Descriptor} {wire output : Bytes} {result : Readback descriptor}
    (read : decode limits descriptor wire = .ok result)
    (written : encode sink descriptor result.rows = .ok output) :
    decode sink.readback descriptor output = .ok result := by
  obtain ⟨table, converted, reread⟩ := decode_encode written
  have same := Except.ok.inj (converted.symm.trans (decode_toTable read))
  rw [same] at reread
  cases result
  exact reread

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Parquet

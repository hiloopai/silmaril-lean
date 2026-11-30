module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Thms
import Silmaril.Formats.Parquet.MixedV1Writer.FromIpc.WithTimestamp.Thms
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet

open Silmaril.SQLite.Relational
open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.MixedV1Writer.FromIpc
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet

private theorem bind_ok {α β ε : Type} {input : Except ε α} {next : α → Except ε β} {value : β}
    (bound : (input >>= next) = .ok value) : ∃ x, input = .ok x ∧ next x = .ok value := by
  cases input with
  | error cause => cases bound
  | ok x => exact ⟨x, rfl, bound⟩

private theorem table_of_prepared {descriptor : Descriptor} {source : List (List SqlValue)}
    {pairs : List Pair} (prepared : prepareRows descriptor source = .ok pairs) :
    toTable descriptor source = .ok (pairs.map descriptor.row) := by
  unfold prepareRows at prepared
  unfold toTable
  rw [List.mapM_eq_ok_iff_forall₂, List.forall₂_map_right_iff]
  apply (List.mapM_eq_ok_iff_forall₂.mp prepared).imp
  intro cell pair encoded
  cases h : encodeRow descriptor cell.1 <;> simp_all [Except.map, Except.mapError]

private theorem readBatch_batch (descriptor : Descriptor) (pairs : List Pair) :
    readBatch descriptor (batch descriptor pairs) = some (pairs.map descriptor.row) := by
  have paired : (pairs.map Prod.fst).zip (pairs.map Prod.snd) = pairs := by
    induction pairs with
    | nil => rfl
    | cons head rest ih => simp [ih]
  cases order : descriptor.textFirst <;> simp [readBatch, batch, Descriptor.arrange, order, paired]

theorem readStream_eos {limits : FlatProjection.Events.Limits} {descriptor : Descriptor} {wire : Bytes}
    {observed : Silmaril.Formats.Arrow.MixedFlat.Timestamp.Stream}
    (read : readStream limits descriptor wire = .ok observed) :
    ∃ checked : FlatProjection.Events.Checked,
      FlatProjection.Events.openFile limits wire #[0, 1] = .ok checked ∧
      checked.snapshot.metadata.schema.length = 3 ∧ observed.fields = fields descriptor ∧
      (checked.trace limits).termination = .eos ∧
      FlatProjection.Events.ToIpc.observation (checked.trace limits) = observed := by
  unfold readStream at read
  cases opened : FlatProjection.Events.openFile limits wire #[0, 1] with
  | error cause => simp [opened, Except.mapError, Bind.bind, Except.bind] at read
  | ok checked =>
    simp only [opened, Except.mapError, Bind.bind, Except.bind] at read
    split at read
    · cases read
    · rename_i admitted
      cases eos : (checked.trace limits).termination <;> simp [eos] at read
      have sourceFields : FlatProjection.Events.ToIpc.fields checked.schema = fields descriptor :=
        Classical.not_not.mp (not_or.mp admitted).2
      exact ⟨checked, rfl, Classical.not_not.mp (not_or.mp admitted).1,
        (congrArg (·.fields) read).symm.trans sourceFields, eos, read⟩

private theorem readStream_emitted {limits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {pairs : List Pair} {wire : Bytes}
    (emitted : WithTimestamp.emit { readback := limits } ⟨fields descriptor, [batch descriptor pairs]⟩ = .ok wire) :
    readStream limits descriptor wire = .ok ⟨fields descriptor, [batch descriptor pairs]⟩ := by
  obtain ⟨projection, opened, footer, eos, same⟩ := WithTimestamp.emit_opened emitted
  have ordinals : WithTimestamp.ordinals ⟨fields descriptor, [batch descriptor pairs]⟩ = #[0, 1] := by
    change Array.range 2 = #[0, 1]
    apply Array.toList_inj.mp
    simp [List.range_succ]
  rw [ordinals] at opened
  have width : projection.snapshot.metadata.schema.length = 3 := footer.1
  have schema : FlatProjection.Events.ToIpc.fields projection.schema = fields descriptor :=
    congrArg (·.fields) same
  simp [readStream, opened, width, schema, eos, same, Except.mapError, Bind.bind, Except.bind]

theorem decode_encode {limits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {source : List (List SqlValue)} {wire : Bytes} (written : encode limits descriptor source = .ok wire) :
    ∃ table : Table descriptor,
      toTable descriptor source = .ok table ∧ decode limits descriptor wire = .ok ⟨table, source⟩ := by
  unfold encode at written
  split at written
  · cases written
  cases prepared : prepareRows descriptor source with
  | error cause => simp [prepared, Except.mapError, Bind.bind, Except.bind] at written
  | ok pairs =>
    have emitted : WithTimestamp.emit { readback := limits }
        ⟨fields descriptor, [batch descriptor pairs]⟩ = .ok wire := by
      cases wrote : WithTimestamp.emit { readback := limits } ⟨fields descriptor, [batch descriptor pairs]⟩ <;>
        simp_all [Except.mapError, Bind.bind, Except.bind]
    have read := readStream_emitted emitted
    have table := table_of_prepared prepared
    have restored := (toTable_ok_iff descriptor source (pairs.map descriptor.row)).mp table
    exact ⟨pairs.map descriptor.row, table, by simp [decode, read, readBatch_batch, restored,
      Except.mapError, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩

theorem decode_toTable {limits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {wire : Bytes} {result : Readback descriptor} (read : decode limits descriptor wire = .ok result) :
    toTable descriptor result.rows = .ok result.table := by
  unfold decode at read
  obtain ⟨observed, _, read⟩ := bind_ok read
  obtain ⟨groups, _, read⟩ := bind_ok read
  cases restored : fromTable descriptor groups.flatten with
  | error cause => simp [restored, Except.mapError, Except.map] at read
  | ok rows =>
    simp only [restored, Except.mapError, Except.map] at read
    cases read
    exact (toTable_ok_iff descriptor rows groups.flatten).mpr restored

theorem decode_reencode {sourceLimits sinkLimits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {wire output : Bytes} {result : Readback descriptor} (read : decode sourceLimits descriptor wire = .ok result)
    (written : encode sinkLimits descriptor result.rows = .ok output) :
    decode sinkLimits descriptor output = .ok result := by
  obtain ⟨table, converted, reread⟩ := decode_encode written
  rw [Except.ok.inj (converted.symm.trans (decode_toTable read))] at reread
  cases result
  exact reread

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet

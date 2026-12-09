module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

/-- Uncompressed chunk evidence carries its (absent) checksum status. -/
theorem codecWire_uncompressed {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    {α ε : Type} {binding : FlatColumn.Binding snapshot selection} {limits : Int32ByteArrayGroup.Limits}
    {decode : FlatColumn.DecodePage α ε} {index : Nat} {group : Footer.RowGroup}
    {slots : List (Option α)}
    (wire : FlatColumn.ColumnWire binding limits.column decode index group slots) :
    CodecWire .uncompressed binding limits decode index group slots := by
  obtain ⟨column, chunk, frames, pages, found, located, path, physical, count, codec, span, framed,
    declared, paged, flattened, length⟩ := wire
  exact ⟨column, chunk, frames, pages, found, located, path, physical, count, codec, span, framed,
    declared, paged.imp fun _ _ page => ⟨⟨.absent, rfl⟩, page⟩, flattened, length⟩

theorem columnWire_of_ordered {snapshot : Snapshot.Checked} {limits : Int32ByteArrayGroup.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (Ordered.selection column)}
    {slots : List (Option (Value column.2))}
    (wire : Ordered.ColumnWire limits index group column binding slots) :
    ColumnWire limits index group column binding slots := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 => exact ⟨.uncompressed, codecWire_uncompressed wire⟩
  | byteArray => exact ⟨.uncompressed, codecWire_uncompressed wire⟩

/-- Every uncompressed ordered derivation is a codec derivation. -/
def ofOrdered {limits : Int32ByteArrayGroup.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Ordered.Derivation limits bytes table) :
    Derivation limits bytes table where
  snapshot := derivation.snapshot
  checked := derivation.checked
  root := derivation.root
  leaves := derivation.leaves
  shape := derivation.shape
  flat := derivation.flat
  coverage := derivation.coverage
  bindings := derivation.bindings
  positions := derivation.positions
  groups := derivation.groups
  groupCount := derivation.groupCount
  groupWire := fun index bound => by
    obtain ⟨group, found, rows, wires⟩ := derivation.groupWire index bound
    exact ⟨group, found, rows, fun i => columnWire_of_ordered (wires i)⟩
  rows := derivation.rows

theorem valid_le : Ordered.valid ≤ Ordered.Codec.valid := by
  rintro bytes table ⟨limits, ⟨derivation⟩⟩
  exact ⟨limits, ⟨ofOrdered derivation⟩⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec

module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import Mathlib.Data.List.Forall2

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Gzip

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip

/-- The LZ4_RAW-point limits embedded in this point, with the default GZIP call budget. -/
def embedLimits (limits : Ordered.Lz4Raw.Limits) : Ordered.Gzip.Limits := { base := limits }

theorem codecWire_base {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    {α ε ε' : Type} {codec : Ordered.Lz4Raw.ChunkCodec} {binding : FlatColumn.Binding snapshot selection}
    {limits : Ordered.Lz4Raw.Limits} {decode : FlatColumn.DecodePage α ε}
    {decode' : FlatColumn.DecodePage α ε'} (lift : ε → ε')
    (same : ∀ leaf metadata header body,
      decode' leaf metadata header body = (decode leaf metadata header body).mapError lift)
    {index : Nat} {group : Footer.RowGroup} {slots : List (Option α)}
    (wire : Ordered.Lz4Raw.CodecWire codec binding limits decode index group slots) :
    CodecWire (.base codec) binding (embedLimits limits) decode' index group slots := by
  obtain ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged, flattened, length⟩ := wire
  refine ⟨column, chunk, frames, pages, found, located, path, physical, count, codecEq, span, framed,
    declared, paged.imp fun frame page wire => ?_, flattened, length⟩
  obtain ⟨⟨checksum, decoded, slotsLength⟩, _⟩ := wire
  exact ⟨⟨checksum, by rw [same, decoded]; rfl, slotsLength⟩, trivial⟩

theorem columnWire_base {snapshot : Snapshot.Checked} {limits : Ordered.Lz4Raw.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (Ordered.selection column)}
    {slots : List (Option (Value column.2))}
    (wire : Ordered.Lz4Raw.ColumnWire limits index group column binding slots) :
    ColumnWire (embedLimits limits) index group column binding slots := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 =>
    obtain ⟨codec, wire⟩ := wire
    exact ⟨.base codec, codecWire_base Int32Error.base (fun _ _ _ _ => rfl) wire⟩
  | byteArray =>
    obtain ⟨codec, wire⟩ := wire
    exact ⟨.base codec, codecWire_base ByteArrayError.base (fun _ _ _ _ => rfl) wire⟩

/-- Every derivation of the uncompressed/Snappy/ZSTD/LZ4_RAW point is a derivation of this point. -/
def ofLz4Raw {limits : Ordered.Lz4Raw.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Ordered.Lz4Raw.Derivation limits bytes table) :
    Derivation (embedLimits limits) bytes table where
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
    exact ⟨group, found, rows, fun i => columnWire_base (wires i)⟩
  rows := derivation.rows

theorem lz4Raw_le : Ordered.Lz4Raw.valid ≤ Ordered.Gzip.valid := by
  rintro bytes table ⟨limits, ⟨derivation⟩⟩
  exact ⟨embedLimits limits, ⟨ofLz4Raw derivation⟩⟩

theorem codecWire_codec {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    {α ε : Type} {codec : ChunkCodec} {binding : FlatColumn.Binding snapshot selection}
    {limits : Ordered.Gzip.Limits} {decode : FlatColumn.DecodePage α ε} {index : Nat}
    {group : Footer.RowGroup} {slots : List (Option α)}
    (wire : CodecWire codec binding limits decode index group slots) :
    ∃ column, group.columns[binding.columnOrdinal]? = some column ∧
      (column.metadata.codec = 0 ∨ column.metadata.codec = 1 ∨ column.metadata.codec = 2 ∨
        column.metadata.codec = 6 ∨ column.metadata.codec = 7) := by
  obtain ⟨column, _, _, _, _, located, _, _, _, codecEq, _⟩ := wire
  refine ⟨column, located, ?_⟩
  rcases codec with (((_ | _) | _) | _) | _
  · exact .inl codecEq
  · exact .inr (.inl codecEq)
  · exact .inr (.inr (.inr (.inl codecEq)))
  · exact .inr (.inr (.inr (.inr codecEq)))
  · exact .inr (.inr (.inl codecEq))

theorem columnWire_codec {snapshot : Snapshot.Checked} {limits : Ordered.Gzip.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (Ordered.selection column)}
    {slots : List (Option (Value column.2))}
    (wire : ColumnWire limits index group column binding slots) :
    ∃ chunk, group.columns[binding.columnOrdinal]? = some chunk ∧
      (chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1 ∨ chunk.metadata.codec = 2 ∨
        chunk.metadata.codec = 6 ∨ chunk.metadata.codec = 7) := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 => obtain ⟨_, wire⟩ := wire; exact codecWire_codec wire
  | byteArray => obtain ⟨_, wire⟩ := wire; exact codecWire_codec wire

theorem derivation_codec {limits : Ordered.Gzip.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk) :
    chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1 ∨ chunk.metadata.codec = 2 ∨
      chunk.metadata.codec = 6 ∨ chunk.metadata.codec = 7 := by
  have bound : index < derivation.snapshot.groupCount := by
    unfold Snapshot.Checked.groupAt at found
    unfold Snapshot.Checked.groupCount
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨group', found', _, wires⟩ := derivation.groupWire index (derivation.groupCount ▸ bound)
  have same : group' = group := Option.some.inj (found'.symm.trans found)
  subst same
  obtain ⟨chunk', located', codec⟩ := columnWire_codec (wires i)
  rw [derivation.positions i, located] at located'
  rw [Option.some.inj located']
  exact codec

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Gzip

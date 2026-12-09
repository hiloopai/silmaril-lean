module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

theorem codecWire_codec {snapshot : Snapshot.Checked} {selection : FlatColumn.Selection}
    {α ε : Type} {codec : ChunkCodec} {binding : FlatColumn.Binding snapshot selection}
    {limits : Int32ByteArrayGroup.Limits} {decode : FlatColumn.DecodePage α ε} {index : Nat}
    {group : Footer.RowGroup} {slots : List (Option α)}
    (wire : CodecWire codec binding limits decode index group slots) :
    ∃ column, group.columns[binding.columnOrdinal]? = some column ∧
      (column.metadata.codec = 0 ∨ column.metadata.codec = 1) := by
  obtain ⟨column, _, _, _, _, located, _, _, _, codecEq, _⟩ := wire
  refine ⟨column, located, ?_⟩
  cases codec with
  | uncompressed => exact .inl codecEq
  | snappy => exact .inr codecEq

theorem columnWire_codec {snapshot : Snapshot.Checked} {limits : Int32ByteArrayGroup.Limits}
    {index : Nat} {group : Footer.RowGroup} {column : String × Kind}
    {binding : FlatColumn.Binding snapshot (Ordered.selection column)}
    {slots : List (Option (Value column.2))}
    (wire : ColumnWire limits index group column binding slots) :
    ∃ chunk, group.columns[binding.columnOrdinal]? = some chunk ∧
      (chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1) := by
  obtain ⟨name, kind⟩ := column
  cases kind with
  | int32 => obtain ⟨_, wire⟩ := wire; exact codecWire_codec wire
  | byteArray => obtain ⟨_, wire⟩ := wire; exact codecWire_codec wire

theorem groupAt_bound {snapshot : Snapshot.Checked} {index : Nat} {group : Footer.RowGroup}
    (found : snapshot.groupAt index = some group) : index < snapshot.groupCount := by
  unfold Snapshot.Checked.groupAt at found
  unfold Snapshot.Checked.groupCount
  exact (Array.getElem?_eq_some_iff.mp found).1

theorem derivation_codec {limits : Int32ByteArrayGroup.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk) :
    chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1 := by
  obtain ⟨group', found', _, wires⟩ :=
    derivation.groupWire index (derivation.groupCount ▸ groupAt_bound found)
  have same : group' = group := Option.some.inj (found'.symm.trans found)
  subst same
  obtain ⟨chunk', located', codec⟩ := columnWire_codec (wires i)
  rw [derivation.positions i, located] at located'
  rw [Option.some.inj located']
  exact codec

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec

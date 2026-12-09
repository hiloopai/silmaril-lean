module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.Policy
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.Page

/-! The 0/1-only policy is a restricted policy of this point, and only codecs 0,
1 and 6 are admitted. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

open Silmaril.Relational
open Silmaril.Formats.Parquet

/-- The 0/1-only policy `Ordered.Codec.valid` is included: each of its chunk
codecs embeds as `ChunkCodec.base`. -/
theorem codec_le : Ordered.Codec.valid ≤ valid :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.codec_le

theorem ordered_le : Ordered.valid ≤ valid := fun bytes table admitted =>
  codec_le bytes table (Ordered.Codec.ordered_le bytes table admitted)

theorem fixed_le : WholeFile.valid ≤ valid := fun bytes table admitted =>
  codec_le bytes table (Ordered.Codec.fixed_le bytes table admitted)

/-- A composed codec-6 PLAIN BYTE_ARRAY page carries the existing ZSTD
preparation evidence, its PLAIN values and its reconstructed slots. -/
theorem decodeByteArrayZstd_sound {limits : Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Silmaril.Formats.Bytes} {slots : List (Option Silmaril.Formats.Bytes)}
    (read : decodeByteArrayZstd limits layout leaf metadata header body = .ok slots) :
    ∃ params levels page values,
      FlatColumn.pageParameters layout metadata.codec header = some params ∧ params.codec = 6 ∧
      ScalarPage.validateFor 0 params limits.zstd.scalar body = .ok levels ∧
      body.length = params.sizes.compressed ∧
      FlatColumn.Zstd.PreparedWire limits.zstd params levels body page ∧
      Plain.ByteArray.decode limits.values (page.mask.count true) page.scalars = .ok values ∧
      FlatPage.reconstruct page.mask values = .ok slots :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.decodeByteArrayZstd_sound read

/-- Every footer chunk of every observed leaf in every footer group declares
codec 0, 1 or 6. -/
theorem derivation_codec {limits : Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk) :
    chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1 ∨ chunk.metadata.codec = 6 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Zstd.derivation_codec derivation found i located

/-- No derivation admits, at an observed leaf of a footer group, a chunk with a
codec other than 0, 1 or 6 (for example GZIP, 2). -/
theorem unsupported_codec_excluded {limits : Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk)
    (unsupported : chunk.metadata.codec ≠ 0 ∧ chunk.metadata.codec ≠ 1 ∧ chunk.metadata.codec ≠ 6) :
    False := by
  rcases derivation_codec derivation found i located with zero | one | six
  · exact unsupported.1 zero
  · exact unsupported.2.1 one
  · exact unsupported.2.2 six

end Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd

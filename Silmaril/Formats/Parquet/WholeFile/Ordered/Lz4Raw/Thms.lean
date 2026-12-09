module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Policy

/-! The uncompressed/Snappy/ZSTD point is a restricted policy of this point, and
only codecs 0, 1, 6 and 7 are admitted. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw

open Silmaril.Relational
open Silmaril.Formats.Parquet

/-- `Ordered.Zstd.valid` is included: each of its chunk codecs embeds as `ChunkCodec.base`. -/
theorem zstd_le : Ordered.Zstd.valid ≤ valid :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.zstd_le

theorem codec_le : Ordered.Codec.valid ≤ valid := fun bytes table admitted =>
  zstd_le bytes table (Ordered.Zstd.codec_le bytes table admitted)

theorem ordered_le : Ordered.valid ≤ valid := fun bytes table admitted =>
  zstd_le bytes table (Ordered.Zstd.ordered_le bytes table admitted)

theorem fixed_le : WholeFile.valid ≤ valid := fun bytes table admitted =>
  zstd_le bytes table (Ordered.Zstd.fixed_le bytes table admitted)

/-- Every footer chunk of every observed leaf in every footer group declares
codec 0, 1, 6 or 7. -/
theorem derivation_codec {limits : Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk) :
    chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1 ∨ chunk.metadata.codec = 6 ∨
      chunk.metadata.codec = 7 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Lz4Raw.derivation_codec derivation found i located

/-- No derivation admits, at an observed leaf of a footer group, a chunk with a
codec other than 0, 1, 6 or 7 (for example GZIP, 2). -/
theorem unsupported_codec_excluded {limits : Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk)
    (unsupported : chunk.metadata.codec ≠ 0 ∧ chunk.metadata.codec ≠ 1 ∧ chunk.metadata.codec ≠ 6 ∧
      chunk.metadata.codec ≠ 7) :
    False := by
  rcases derivation_codec derivation found i located with zero | one | six | seven
  · exact unsupported.1 zero
  · exact unsupported.2.1 one
  · exact unsupported.2.2.1 six
  · exact unsupported.2.2.2 seven

end Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw

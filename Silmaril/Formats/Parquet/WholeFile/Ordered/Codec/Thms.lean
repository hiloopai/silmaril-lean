module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Inclusion
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Exclusion
import Silmaril.Formats.Parquet.WholeFile.Ordered.Thms

/-! The uncompressed ordered relation is the codec-0 instance of the per-chunk
codec relation, and no derivation admits a chunk with any other codec. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

/-- Every uncompressed ordered observation is admitted with every chunk read
under codec 0. -/
theorem ordered_le : Ordered.valid ≤ valid :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.valid_le

/-- The fixed `[INT32, BYTE_ARRAY]` profile is included as well. -/
theorem fixed_le : WholeFile.valid ≤ valid := fun bytes table admitted =>
  ordered_le bytes table (Ordered.fixed_le bytes table admitted)

open Silmaril.Relational
open Silmaril.Formats.Parquet

/-- Every footer chunk of every observed leaf in every footer group of a
derivation declares codec 0 or 1. -/
theorem derivation_codec {limits : Int32ByteArrayGroup.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk) :
    chunk.metadata.codec = 0 ∨ chunk.metadata.codec = 1 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.derivation_codec derivation found i located

/-- Unsupported-codec exclusion: no derivation exists whose checked file has, at
an observed leaf of some footer group, a chunk declaring a codec other than 0 or
1 (for example GZIP, 2). This holds for any witness, not only the reader's. -/
theorem unsupported_codec_excluded {limits : Int32ByteArrayGroup.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Scan.Observation String Value} (derivation : Derivation limits bytes table)
    {index : Nat} {group : Footer.RowGroup}
    (found : derivation.snapshot.groupAt index = some group) (i : Fin table.schema.width)
    {chunk : Footer.ColumnChunk} (located : group.columns[i.val]? = some chunk)
    (unsupported : chunk.metadata.codec ≠ 0 ∧ chunk.metadata.codec ≠ 1) : False := by
  rcases derivation_codec derivation found i located with zero | one
  · exact unsupported.1 zero
  · exact unsupported.2 one

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

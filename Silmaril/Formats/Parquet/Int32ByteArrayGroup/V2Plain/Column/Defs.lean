module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

/-- Candidate data-only span of a local chunk. Strict interval validation
and the absence of a dictionary justify the signed-to-natural conversions. -/
@[expose] def dataSpan (m : Footer.ColumnMetadata) : Footer.Span :=
  ⟨m.dataPageOffset.toNat, (m.dataPageOffset + m.totalCompressedSize).toNat⟩

/-- Footer declarations and aggregate limits of the flat codec-0 PLAIN reader.
The span starts at the data page because there is no dictionary. -/
structure ChunkFits (limits : FlatColumn.Limits) (group : Footer.RowGroup) (column : Footer.ColumnChunk) : Prop where
  rows : group.numRows.toNat ≤ limits.maxRows
  plain : 0 ∈ column.metadata.encodings
  encodings : ∀ tag ∈ column.metadata.encodings, tag = 0 ∨ tag = 3
  dictionary : column.metadata.dictionaryPageOffset = none
  index : column.metadata.indexPageOffset = none
  stored : column.metadata.totalCompressedSize ≤ (limits.maxChunkBytes : Int)
  expanded : column.metadata.totalUncompressedSize ≤ (limits.maxChunkBytes : Int)

/-- Additional checks for the codec-0 PLAIN column reader. The independent
column supplies the unique byte-bound frames, the PLAIN tag and absent offsets. -/
structure ColumnFits (limits : FlatColumn.Limits) (source : Bytes) (group : Footer.RowGroup)
    (column : Footer.ColumnChunk) (span : Footer.Span) : Prop where
  rows : group.numRows.toNat ≤ limits.maxRows
  encodings : ∀ tag ∈ column.metadata.encodings, tag = 0 ∨ tag = 3
  stored : column.metadata.totalCompressedSize ≤ (limits.maxChunkBytes : Int)
  expanded : column.metadata.totalUncompressedSize ≤ (limits.maxChunkBytes : Int)
  pages : ∀ frames, Page.HeaderWire.ChunkFrames limits.framing source span frames →
    ∀ f ∈ frames, f.value.crc = none ∧ f.value.compressedSize ≤ limits.maxPageBytes

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

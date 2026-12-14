module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Defs
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column

/-! Agreement and admission for one selected codec-0 INT32 or opaque BYTE_ARRAY column. -/

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

variable {limits : Limits} {layout : FlatColumn.Layout} {span : Footer.Span}

/-- The reader and the independent witness have identical ordered frames
and identical lists of slots per page, before concatenation. -/
theorem callbackPages_eq {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {source : Bytes}
    {actual frames : List Page.Frame} {decoded pages : List (List (Option Int32))}
    (codec : metadata.codec = 0)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing source span frames)
    (witness : List.Forall₂ (FrameSlots layout metadata.codec source) frames pages)
    (parsed : Page.readChunk limits.column.framing source span = .ok actual)
    (calls : List.Forall₂ (FlatColumn.CallbackWire (decodeInt32 limits layout) leaf metadata source) actual decoded) :
    actual = frames ∧ decoded = pages :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.callbackPages_eq codec wire witness parsed calls

/-- At the given footer ordinals, a successful read returns all slots of
the independent required or optional V2 PLAIN INT32 chunk, in order.
The binding fixes the repetition and the witness uses the reader's framing limits. -/
theorem readColumn_eq {snapshot : Snapshot.Checked} {name : String}
    {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩} {index : Nat}
    {group : Footer.RowGroup} {column : Footer.ColumnChunk} {observed expected : List (Option Int32)}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some column)
    (witness : FlatColumn.Expanded.OrderedInt32.Column limits.column.framing group column span
      .uncompressed expected layout binding)
    (read : FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index = .ok observed) : observed = expected :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.readColumn_eq atGroup atColumn witness read

/-- The bound required or optional column passes both walks over the serialized
frames and returns the witnessed slots in order, including every null. -/
theorem readColumnFor_complete {snapshot : Snapshot.Checked} {name : String}
    {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩} {index : Nat}
    {group : Footer.RowGroup} {column : Footer.ColumnChunk} {expected : List (Option Int32)}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some column)
    (witness : FlatColumn.Expanded.OrderedInt32.Column limits.column.framing group column span
      .uncompressed expected layout binding)
    (fits : ColumnFits limits.column snapshot.bytes group column span) :
    FlatColumn.readColumnFor .uncompressed binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index = .ok expected :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.readColumnFor_complete atGroup atColumn witness fits

variable {snapshot : Snapshot.Checked} {name : String} {group : Footer.RowGroup} {column : Footer.ColumnChunk}

/-- INT32 admission directly from byte-bound frames and ordered slot witnesses. -/
theorem readColumnFor_int32_frames (b : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩) {index : Nat}
    {frames : List Page.Frame} {pages : List (List (Option Int32))}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[b.columnOrdinal]? = some column)
    (path : column.metadata.pathInSchema = [name]) (physical : column.metadata.physicalType = .int32)
    (values : column.metadata.numValues = group.numRows) (codec : column.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start column.metadata = some span)
    (fits : ChunkFits limits.column group column)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (caps : ∀ f ∈ frames, f.value.crc = none ∧ f.value.compressedSize ≤ limits.column.maxPageBytes)
    (rows : pages.flatten.length = group.numRows.toNat)
    (slots : List.Forall₂ (FrameSlots layout 0 snapshot.bytes) frames pages) :
    FlatColumn.readColumnFor .uncompressed b limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index = .ok pages.flatten :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.readInt32
    b atGroup atColumn path physical values codec extent fits wire caps rows slots

/-- Required or optional opaque bytes. The value cap includes only present values.
The signed page bounds and aggregate declared count follow from the wire witnesses. -/
theorem ByteArray.readColumnFor_complete (b : FlatColumn.Binding snapshot ⟨name, .byteArray, layout⟩) {index : Nat}
    {frames : List Page.Frame} {pages : List (List (Option Bytes))}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[b.columnOrdinal]? = some column)
    (path : column.metadata.pathInSchema = [name]) (physical : column.metadata.physicalType = .byteArray)
    (values : column.metadata.numValues = group.numRows) (codec : column.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start column.metadata = some span)
    (fits : ChunkFits limits.column group column)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (caps : ∀ f ∈ frames, f.value.crc = none ∧ f.value.compressedSize ≤ limits.column.maxPageBytes)
    (rows : pages.flatten.length = group.numRows.toNat)
    (slots : List.Forall₂ (fun f xs => ByteArray.FrameSlots layout snapshot.bytes f xs ∧
      ∀ v ∈ xs.filterMap id, v.length ≤ limits.maxValueBytes) frames pages) :
    FlatColumn.readColumnFor .uncompressed b limits.column Plain.ByteArray.File.policy
      (decodeByteArray limits layout) index = .ok pages.flatten :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.readByteArray
    b atGroup atColumn path physical values codec extent fits wire caps rows slots

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

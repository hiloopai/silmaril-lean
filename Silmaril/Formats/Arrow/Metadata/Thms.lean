module

public import Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Proofs.Formats.Arrow.Metadata.CodecDisjoint
import Silmaril.Proofs.Formats.Arrow.Metadata.Size
import Silmaril.Proofs.Formats.Arrow.Metadata.SchemaNames

/-! Normalization of reader-only Arrow Schema type payloads. -/

public section

namespace Silmaril.Formats.Arrow.SchemaReader.DateUnit

/-- Accept exactly the pinned IDL units after applying the MILLISECOND default. -/
theorem normalize_eq_ok_iff (encoded : Option Nat) (unit : DateUnit) :
    normalize encoded = .ok unit ↔ encoded.getD 1 = unit.code := by
  unfold normalize
  split <;> cases unit <;> simp_all [code]

/-- Codes outside DAY and MILLISECOND are malformed. -/
theorem normalize_eq_error_iff (encoded : Option Nat) :
    normalize encoded = .error (.malformed .flatbuffer) ↔
      encoded.getD 1 ≠ 0 ∧ encoded.getD 1 ≠ 1 := by
  unfold normalize
  split <;> simp_all

end Silmaril.Formats.Arrow.SchemaReader.DateUnit

namespace Silmaril.Formats.Arrow.SchemaReader.TimestampUnit

/-- Accept exactly the pinned IDL units after applying the SECOND default. -/
theorem normalize_eq_ok_iff (encoded : Option Nat) (unit : TimestampUnit) :
    normalize encoded = .ok unit ↔ encoded.getD 0 = unit.code := by
  unfold normalize
  split <;> cases unit <;> simp_all [code]

/-- Values above the last Timestamp unit code are malformed. -/
theorem normalize_eq_error_iff (encoded : Option Nat) :
    normalize encoded = .error (.malformed .flatbuffer) ↔ 3 < encoded.getD 0 := by
  unfold normalize
  split <;> simp_all <;> omega

end Silmaril.Formats.Arrow.SchemaReader.TimestampUnit

namespace Silmaril.Formats.Arrow.BodyCompression

/-! ## One record batch, one body codec

The uncompressed reader requires RecordBatch field 3 (`compression`) to be
absent. The BUFFER/LZ4_FRAME and BUFFER/ZSTD readers require it present with
`codec` 0 and 1. All three read the same slot of the same message table. -/

theorem plain_not_lz4 {limits : Limits} {fields : List Field} {bytes : KBytes}
    {metadata : Metadata} {batch : RecordBatch} {bodyLength : Nat}
    (plain : readMessage limits bytes = .ok ⟨.recordBatch batch, bodyLength⟩)
    (lz4 : readLz4Metadata limits fields bytes = .ok metadata) : False :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.plain_not_lz4 plain lz4

theorem plain_not_zstd {limits : Limits} {fields : List Field} {bytes : KBytes}
    {metadata : Metadata} {batch : RecordBatch} {bodyLength : Nat}
    (plain : readMessage limits bytes = .ok ⟨.recordBatch batch, bodyLength⟩)
    (zstd : readMetadata limits fields bytes = .ok metadata) : False :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.plain_not_zstd plain zstd

theorem lz4_not_zstd {limits : Limits} {fields fields' : List Field} {bytes : KBytes}
    {metadata metadata' : Metadata}
    (lz4 : readLz4Metadata limits fields bytes = .ok metadata)
    (zstd : readMetadata limits fields' bytes = .ok metadata') : False :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.lz4_not_zstd lz4 zstd

/-- Codec 0 is the BUFFER/LZ4_FRAME metadata reader. -/
theorem readMetadataWith_lz4 : readMetadataWith 0 = readLz4Metadata :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.readMetadataWith_lz4

/-- Codec 1 is the BUFFER/ZSTD metadata reader. -/
theorem readMetadataWith_zstd : readMetadataWith 1 = readMetadata :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.readMetadataWith_zstd

/-- A record read under codec `codec` names exactly that codec in its
`compression` slot. -/
theorem readBodyCodec_of_metadata {codec : Nat} {limits : Limits} {fields : List Field}
    {bytes : KBytes} {metadata : Metadata}
    (ok : readMetadataWith codec limits fields bytes = .ok metadata) :
    readBodyCodec limits bytes = .ok (some codec) :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.readBodyCodec_of_metadata ok

/-- An uncompressed record batch names no codec. -/
theorem readBodyCodec_of_plain {limits : Limits} {bytes : KBytes} {batch : RecordBatch}
    {bodyLength : Nat} (ok : readMessage limits bytes = .ok ⟨.recordBatch batch, bodyLength⟩) :
    readBodyCodec limits bytes = .ok none :=
  Proofs.Formats.Arrow.Metadata.CodecDisjoint.readBodyCodec_of_plain ok

/-- A successful compressed-profile Schema read had its input within the
metadata byte cap. -/
theorem readSchema_len {limits : Limits} {bytes : KBytes} {fields : List Field}
    (ok : readSchema limits bytes = .ok fields) : bytes.len ≤ limits.metadataBytes :=
  Proofs.Formats.Arrow.Metadata.Size.readSchema_len ok

/-- A successful BUFFER/ZSTD RecordBatch metadata read had its input within the
metadata byte cap. -/
theorem readMetadata_len {limits : Limits} {fields : List Field} {bytes : KBytes}
    {metadata : Metadata} (ok : readMetadata limits fields bytes = .ok metadata) :
    bytes.len ≤ limits.metadataBytes :=
  Proofs.Formats.Arrow.Metadata.Size.readMetadata_len ok

/-- The schema-name charge of a parsed compressed-profile Schema is the sum
of the UTF-8 byte sizes of its field names. An unnamed field is `""` and is
charged nothing. A name span shared by several fields is charged once per
field. -/
theorem schemaNameBytes_of_readSchema {limits : Limits} {bytes : KBytes} {fields : List Field}
    (ok : readSchema limits bytes = .ok fields) :
    schemaNameBytes limits bytes = .ok (fields.map (·.name.utf8ByteSize)).sum :=
  Proofs.Formats.Arrow.Metadata.SchemaNames.schemaNameBytes_of_readSchema ok

end Silmaril.Formats.Arrow.BodyCompression

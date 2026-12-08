module

public import Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Proofs.Formats.Arrow.Metadata.CodecDisjoint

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

end Silmaril.Formats.Arrow.BodyCompression

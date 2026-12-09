module

public import Silmaril.Formats.Parquet.PageBody.Table.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs
import Silmaril.Proofs.Formats.Parquet.PageBody.Table

/-! The Parquet codec table: scoped inclusion, the page-body bridge and
encodability. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- The scoped GZIP/ZSTD table is included in the full Parquet table. -/
theorem gzipZstd_le : gzipZstd.le table :=
  Proofs.Formats.Parquet.PageBody.gzipZstd_le

/-- A codec-covered page slice is exactly a table decoding at the declared
stored and expanded sizes. `Holds` uses this for the V1 body and for the V2
value suffix, whose codec id is `ScalarPage.v2Codec codecId isCompressed`:
codec 0 when `is_compressed` is false. The raw V2 level prefix and the size
conditions stay in `Holds`. -/
theorem codecSlice_iff {codecId : Int} {compressed uncompressed : Nat} {stored plain : List UInt8} :
    CodecSlice codecId compressed uncompressed stored plain ↔
      stored.length = compressed ∧ plain.length = uncompressed ∧ table.Decodes codecId stored plain :=
  Proofs.Formats.Parquet.PageBody.codecSlice_iff

/-- Every byte string has a GZIP stored form, the existing one-member
stored-block encoder's output, at every length bound. -/
theorem gzip_encodable (n : Nat) : table.EncodableUpTo Payload.Codec.gzip.id n :=
  Proofs.Formats.Parquet.PageBody.gzip_encodable n

/-- The same holds in the scoped table. -/
theorem gzipZstd_gzip_encodable (n : Nat) : gzipZstd.EncodableUpTo Payload.Codec.gzip.id n :=
  Proofs.Formats.Parquet.PageBody.gzipZstd_gzip_encodable n

theorem uncompressed_encodable (n : Nat) : table.EncodableUpTo Payload.Codec.uncompressed.id n :=
  Proofs.Formats.Parquet.PageBody.uncompressed_encodable n

end Silmaril.Formats.Parquet.PageBody

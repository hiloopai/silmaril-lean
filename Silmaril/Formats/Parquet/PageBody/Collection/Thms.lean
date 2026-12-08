module

public import Silmaril.Formats.Parquet.PageBody.Collection.Defs
public import Silmaril.Formats.Parquet.PageBody.Table.Defs
import Silmaril.Proofs.Formats.Parquet.PageBody.Collection

/-! Page bodies over a codec collection: laws.

- **Defaults agree.** `SliceWith table` is `CodecSlice`, and `HoldsWith table` is
  `Holds`, for every codec id. Ids the collection does not bind relate nothing,
  so LZO (3), Brotli (4) and unknown ids stay unsupported.
- **Collections are monotone.** A larger collection relates more slices and
  page bodies, with the same framing.
- **Checked dispatch.** `payload : Checked table Payload.Error` is the existing payload
  decoder `Payload.decode`, unchanged, with its soundness witness. Its successes
  are UNCOMPRESSED (0), SNAPPY (1), GZIP (2) and LZ4_RAW (7) slices. ZSTD (6)
  and legacy LZ4 (5) have their own checked readers (`zstdPayload_slice`,
  `lz4Hadoop_slice`), which this dispatch does not include. Completeness is not
  claimed here. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Under the default collection, a slice is a `CodecSlice`. -/
theorem sliceWith_table_iff {codecId : Int} {compressed uncompressed : Nat} {stored expanded : List UInt8} :
    SliceWith table codecId compressed uncompressed stored expanded ↔
      CodecSlice codecId compressed uncompressed stored expanded :=
  Proofs.Formats.Parquet.PageBody.Collection.sliceWith_table_iff

/-- Under the default collection, the page-body relation is `Holds`, for every codec id. -/
theorem holdsWith_table_iff (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version)
    (stored : List UInt8) (e : Expanded) :
    HoldsWith table codecId sizes version stored e ↔ Holds codecId sizes version stored e :=
  Proofs.Formats.Parquet.PageBody.Collection.holdsWith_table_iff codecId sizes version stored e

/-- A larger collection relates more slices. -/
theorem sliceWith_mono {t u : Lossless.Table Lossless.Bytes Int} (le : t.le u) {codecId : Int}
    {compressed uncompressed : Nat} {stored expanded : List UInt8}
    (h : SliceWith t codecId compressed uncompressed stored expanded) :
    SliceWith u codecId compressed uncompressed stored expanded :=
  Proofs.Formats.Parquet.PageBody.Collection.sliceWith_mono le h

/-- A larger collection relates more page bodies, with the same framing. -/
theorem holdsWith_mono {t u : Lossless.Table Lossless.Bytes Int} (le : t.le u) {codecId : Int}
    {sizes : ScalarPage.Sizes} {version : ScalarPage.Version} {stored : List UInt8} {e : Expanded}
    (h : HoldsWith t codecId sizes version stored e) : HoldsWith u codecId sizes version stored e :=
  Proofs.Formats.Parquet.PageBody.Collection.holdsWith_mono le h

/-- An id the collection does not bind relates nothing. -/
theorem sliceWith_missing {t : Lossless.Table Lossless.Bytes Int} {codecId : Int} (missing : t.lookup codecId = none)
    (compressed uncompressed : Nat) (stored expanded : List UInt8) :
    ¬ SliceWith t codecId compressed uncompressed stored expanded :=
  Proofs.Formats.Parquet.PageBody.Collection.sliceWith_missing missing compressed uncompressed stored expanded

/-- LZO (3) is unsupported by the default collection. -/
theorem table_lzo : table.lookup 3 = none := rfl

/-- Brotli (4) is unsupported by the default collection. -/
theorem table_brotli : table.lookup 4 = none := rfl

/-- A V2 page in a codec-0 column reads its value suffix as codec 0 too. -/
theorem v2Codec_zero (isCompressed : Option Bool) : ScalarPage.v2Codec 0 isCompressed = 0 :=
  Proofs.Formats.Parquet.PageBody.Collection.v2Codec_zero isCompressed

/-- A codec-0 page body under `Holds` satisfies `HoldsWith t` for every collection
whose codec-0 relation contains the identity. -/
theorem holdsWith_of_holds_zero {t : Lossless.Table Lossless.Bytes Int} (admits : ∀ s, t.Decodes 0 s s)
    {sizes : ScalarPage.Sizes} {version : ScalarPage.Version} {stored : List UInt8} {e : Expanded}
    (h : Holds 0 sizes version stored e) : HoldsWith t 0 sizes version stored e :=
  Proofs.Formats.Parquet.PageBody.Collection.holdsWith_of_holds_zero admits h

/-- The default collection's codec-0 relation contains the identity. -/
theorem table_admits_identity (s : List UInt8) : table.Decodes 0 s s :=
  Proofs.Formats.Parquet.PageBody.Collection.table_admits_identity s

/-- The payload decoder's successes are slices of the default collection. -/
theorem payload_sound (bounds : Payload.Bounds) (codecId : Int) (input out : List UInt8)
    (h : Payload.decode bounds codecId input = .ok out) :
    SliceWith table codecId bounds.compressedSize bounds.expectedSize input out :=
  Proofs.Formats.Parquet.PageBody.Collection.payload_sound bounds codecId input out h

/-- The existing payload decoder as a checked dispatch for the default collection. -/
@[expose] def payload : Checked table Payload.Error := ⟨Payload.decode, payload_sound⟩

end Silmaril.Formats.Parquet.PageBody

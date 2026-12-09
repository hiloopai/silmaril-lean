module

public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Plain.Defs
import Silmaril.Proofs.Formats.Parquet.PageBody.Bridge
import Silmaril.Proofs.Formats.Parquet.PageBody.Plain
import Silmaril.Proofs.Formats.Parquet.PageBody.Snappy
import Silmaril.Proofs.Formats.Parquet.PageBody.Zstd
import Silmaril.Proofs.Formats.Parquet.PageBody.Gzip
import Silmaril.Proofs.Formats.Parquet.PageBody.Lz4Hadoop
public import Silmaril.Formats.Compression.Lz4Hadoop.Vectors
public import Silmaril.Formats.Parquet.FlatColumn.Zstd.Defs
public import Silmaril.Formats.Parquet.FlatScan.Snappy.Defs

/-! Bridges from the existing payload decoder, page preparation and admitted
PLAIN callback to the independently specified page-body relation. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

/-- `Payload.Decodes` agrees with `Expands` on the specified codecs. -/
theorem decodes_expands {expected : Nat} {codec : Payload.Codec} {input out : List UInt8}
    (decodes : Payload.Decodes expected codec input out) (specified : Specified codec) :
    Expands codec input out :=
  Proofs.Formats.Parquet.PageBody.decodes_expands decodes specified

/-- For every specified codec a payload decoder success is the `Expands`
relation at the declared sizes, within the separate resource limits. -/
theorem decode_specified_sound {bounds : Payload.Bounds} {codec : Payload.Codec}
    (specified : Specified codec) {input out : List UInt8}
    (read : Payload.decode bounds codec.id input = .ok out) :
    Expands codec input out ∧ input.length = bounds.compressedSize ∧
      bounds.compressedSize ≤ bounds.compressedLimit ∧ out.length = bounds.expectedSize ∧
      bounds.expectedSize ≤ bounds.outputLimit :=
  Proofs.Formats.Parquet.PageBody.decode_specified_sound specified read

/-- For UNCOMPRESSED and LZ4_RAW the payload decoder succeeds exactly on the
`Expands` relation at the declared sizes, within the separate resource limits. -/
theorem decode_specified_iff {bounds : Payload.Bounds} {codec : Payload.Codec}
    (complete : Complete codec) {input out : List UInt8} :
    Payload.decode bounds codec.id input = .ok out ↔
      Expands codec input out ∧ input.length = bounds.compressedSize ∧
        bounds.compressedSize ≤ bounds.compressedLimit ∧ out.length = bounds.expectedSize ∧
        bounds.expectedSize ≤ bounds.outputLimit :=
  Proofs.Formats.Parquet.PageBody.decode_specified_iff complete

/-- A prepared V1 page's whole body is the specified expansion of the stored body. -/
theorem prepared_v1_holds {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    {definitionEncoding repetitionEncoding : Int}
    (version : params.version = .v1 definitionEncoding repetitionEncoding)
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ body sections, Holds params.codec params.sizes params.version source.toList (.v1 body) ∧
      FlatPage.split layout limits.levels.bytes (.v1 (Silmaril.Formats.Bytes.ofList body)) = .ok sections ∧
      FlatPage.readMask layout params.numValues limits.levels sections.definitions = .ok page.mask ∧
      page.scalars = sections.scalars :=
  Proofs.Formats.Parquet.PageBody.prepared_v1_holds version wire specified

/-- A prepared V2 page keeps its raw level prefix, and its value bytes are the
flag-selected specified expansion of the stored suffix. -/
theorem prepared_v2_holds {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    {nulls rows repetitionBytes definitionBytes : Nat} {isCompressed : Option Bool}
    (version : params.version = .v2 nulls rows repetitionBytes definitionBytes isCompressed)
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ definitions : Silmaril.Formats.Bytes,
      Holds params.codec params.sizes params.version source.toList
        (.v2 definitions.toList page.scalars.toList) ∧
      FlatPage.readMask layout params.numValues limits.levels definitions = .ok page.mask :=
  Proofs.Formats.Parquet.PageBody.prepared_v2_holds version wire specified

/-- Page validation enforces the separate resource limits. -/
theorem validateFor_fits {encoding : Int} {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {source : Silmaril.Formats.Bytes} {layout : FlatPage.Layout}
    (valid : ScalarPage.validateFor encoding params limits source = .ok layout) :
    Fits limits params.sizes :=
  Proofs.Formats.Parquet.PageBody.validateFor_fits valid

/-- The existing admitted PLAIN BYTE_ARRAY page callback supplies the
source-bound page-body relation for its exact framed body under the footer
codec, within its resource limits, whenever that codec is specified. -/
theorem byteArray_decodePage_holds {limits : Plain.ByteArray.File.Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {source : Silmaril.Formats.Bytes}
    {frame : Page.Frame} {slots : List (Option Silmaril.Formats.Bytes)}
    (decoded : Plain.ByteArray.File.decodePage limits layout leaf metadata frame.value
      (FlatColumn.frameBody source frame) = .ok slots)
    (specified : ∀ codec, Payload.Codec.ofId metadata.codec = some codec → Specified codec) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec frame.value = some params ∧
      Holds metadata.codec params.sizes params.version (FlatColumn.frameBody source frame).toList expanded ∧
      Fits limits.scalar params.sizes :=
  Proofs.Formats.Parquet.PageBody.byteArray_decodePage_holds decoded specified

/-- The common PLAIN page callback, for any scalar kind, supplies the page-body
relation for its exact body under the footer codec, within its limits,
whenever that codec is specified. -/
theorem plain_decodePage_holds {kind : ScalarPage.Kind} {limits : ScalarPage.Limits}
    {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {header : Page.Header} {body : Silmaril.Formats.Bytes} {slots : List (Option kind.Value)}
    (decoded : FlatColumn.Plain.decodePage kind limits layout leaf metadata header body = .ok slots)
    (specified : ∀ codec, Payload.Codec.ofId metadata.codec = some codec → Specified codec) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec header = some params ∧
      Holds metadata.codec params.sizes params.version body.toList expanded ∧
      Fits limits params.sizes :=
  Proofs.Formats.Parquet.PageBody.plain_decodePage_holds decoded specified

/-- The existing Snappy INT32 PLAIN page callback supplies the page-body
relation under codec 1 for its exact framed body, within its limits. -/
theorem snappyInt32_decodePage_holds {limits : ScalarPage.Limits} {field : FlatScan.Field}
    {source : Silmaril.Formats.Bytes} {frame : Page.Frame} {slots : List (Option Int32)}
    (decoded : FlatScan.Snappy.decodePage limits field frame.value
      (FlatColumn.frameBody source frame) = .ok slots) :
    ∃ sizes version expanded,
      Holds Payload.Codec.snappy.id sizes version (FlatColumn.frameBody source frame).toList expanded ∧
      Fits limits sizes :=
  Proofs.Formats.Parquet.PageBody.snappyInt32_decodePage_holds decoded

/-- The existing codec-6 payload evidence is a `CodecSlice` under its codec id
(ZSTD frame, or the raw V2 suffix under codec 0). -/
theorem zstdPayload_slice {limits : FlatColumn.Zstd.CompressionLimits} {bounds : Payload.Bounds}
    {codecId : Int} {input output : List UInt8}
    (wire : FlatColumn.Zstd.PayloadWire limits bounds codecId input output) :
    CodecSlice codecId bounds.compressedSize bounds.expectedSize input output :=
  Proofs.Formats.Parquet.PageBody.zstdPayload_slice wire

/-- A prepared codec-6 page satisfies the page-body relation under codec 6. -/
theorem zstdPrepared_holds {limits : FlatColumn.Zstd.Limits} {params : ScalarPage.Parameters}
    {layout : FlatPage.Layout} {body : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    (wire : FlatColumn.Zstd.PreparedWire limits params layout body page) :
    ∃ expanded, Holds Payload.Codec.zstd.id params.sizes params.version body.toList expanded :=
  Proofs.Formats.Parquet.PageBody.zstdPrepared_holds wire

/-- The existing ZSTD INT32 PLAIN page callback supplies the page-body relation
for its exact body under the footer codec, within its limits. -/
theorem zstd_decodePage_holds {limits : FlatColumn.Zstd.Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Silmaril.Formats.Bytes} {slots : List (Option Int32)}
    (decoded : FlatColumn.Zstd.decodePage limits layout leaf metadata header body = .ok slots) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec header = some params ∧
      Holds metadata.codec params.sizes params.version body.toList expanded ∧
      Fits limits.scalar params.sizes :=
  Proofs.Formats.Parquet.PageBody.zstd_decodePage_holds decoded

/-- The payload decoder's GZIP path is the single-member profile of the
specified relation: a success is one RFC 1952 member covering the whole slice.
Concatenated members are admitted by `Expands .gzip` but not produced here. -/
theorem decode_gzip_member {bounds : Payload.Bounds} {input out : List UInt8}
    (read : Payload.decode bounds Payload.Codec.gzip.id input = .ok out) :
    ∃ header, Compression.ContainerSpec.GzipMember input header out [] :=
  Proofs.Formats.Parquet.PageBody.decode_gzip_member read

/-- GNU gzip's `hello` member satisfies the specified GZIP codec relation. -/
theorem gzip_gnu_hello :
    Expands .gzip [0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0xcb, 0x48, 0xcd, 0xc9,
      0xc9, 0x07, 0x00, 0x86, 0xa6, 0x10, 0x36, 0x05, 0x00, 0x00, 0x00] [0x68, 0x65, 0x6c, 0x6c, 0x6f] :=
  Proofs.Formats.Parquet.PageBody.gzip_gnu_hello

/-- A codec-5 reader success at exact stored and expanded sizes is a `CodecSlice` under codec 5. -/
theorem lz4Hadoop_slice {budget compressed uncompressed : Nat} {input output : List UInt8}
    (read : Compression.Lz4Hadoop.decode budget input = .ok output) (stored : input.length = compressed)
    (expanded : output.length = uncompressed) :
    CodecSlice Payload.Codec.lz4.id compressed uncompressed input output :=
  Proofs.Formats.Parquet.PageBody.lz4Hadoop_slice read stored expanded

/-- The exact V1 data page body of column `c0` in apache/parquet-testing
`hadoop_lz4_compressed.parquet` (`c2530e40…8865`, parquet-mr 1.10.1) satisfies
the page-body relation under codec 5. -/
theorem parquetMr_c0_v1 (definitionEncoding repetitionEncoding : Int) :
    Holds Payload.Codec.lz4.id ⟨12, 3⟩ (.v1 definitionEncoding repetitionEncoding)
      Compression.Lz4Hadoop.Vectors.dataC0 (.v1 Compression.Lz4Hadoop.Vectors.plainC0) :=
  Proofs.Formats.Parquet.PageBody.parquetMr_c0_v1 definitionEncoding repetitionEncoding

end Silmaril.Formats.Parquet.PageBody

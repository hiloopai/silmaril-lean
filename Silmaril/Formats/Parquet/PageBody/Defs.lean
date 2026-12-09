module

public import Silmaril.Formats.Parquet.ScalarPage.Defs
public import Silmaril.Formats.Compression.Snappy.Wire.Defs
public import Silmaril.Formats.Compression.Zstd.Format.Defs
public import Silmaril.Formats.Compression.ContainerSpec.Defs
public import Silmaril.Formats.Compression.Lz4Hadoop.Defs

/-! # Parquet data-page bodies: stored bytes to exact expanded bytes

`Holds` relates the stored body of one data page to its expanded bytes. It
depends on the column codec id, the exact stored slice, the page version and
both declared sizes, and on nothing else:

- In a V1 page the whole stored body is codec-covered.
- In a V2 page the repetition and definition level prefix is stored raw. The
  value suffix is codec-covered only when the header's `is_compressed` flag
  (default true) is set.

`Expands` gives the codec semantics. It is stated without any decoder or
resource limit, and only for codecs with an independent specification:

- UNCOMPRESSED (0) is the identity.
- GZIP (2) is `ContainerSpec.GzipFile`, the existing declarative RFC 1952 file.
  Parquet's `Compression.md` names RFC 1952. A file is one or more members with
  no bytes after the last. Each member has the fixed header fields, the optional
  FEXTRA, FNAME, FCOMMENT and FHCRC fields (FHCRC checked against `crc32Spec`),
  a `DeflateSpec.Stream` body under the strict policy, and the CRC32 and ISIZE
  trailer against `crc32Spec` and the length modulo 2^32. `XFL`, `OS`, `MTIME`,
  FEXTRA subfields and name/comment contents are unconstrained, as RFC 1952
  allows. Trailing non-member bytes (the separate `GzipFilePrefix` profile)
  are not admitted.
- SNAPPY (1) is the raw block grammar `Snappy.Wire.Decodes`: the varint
  preamble, literal and copy elements, and `Snappy.Denotes`.
- ZSTD (6) is `Zstd.Format.Decodes`: exactly one standard Zstandard frame,
  with no dictionary, the header grammar, and the content checksum verified
  when present, under some finite budget. Skippable and concatenated frames
  are not specified.
- LZ4_RAW (7) is the `Lz4Raw.Wire` grammar with `Lz4Raw.Denotes` from empty
  history.
- Legacy LZ4 (5) is `Lz4Hadoop.Frames`: zero or more single-chunk Hadoop
  blocks, each with big-endian decompressed and compressed sizes below `2^31`
  (non-negative signed 32-bit, as both reference readers read them) and one raw
  LZ4 block under the same `Lz4Raw` relations. This is the frame layout the
  pinned Hadoop and Arrow readers parse alike. Their operational buffer limits
  are not part of it. Arrow's raw-block fallback is not admitted, and codec 5 is
  not codec 7.

LZO and Brotli are unspecified (`False`) here.

Resource limits are the separate `Fits`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Exact expansion of one codec-covered slice, for the specified codecs. -/
def Expands : Payload.Codec → List UInt8 → List UInt8 → Prop
  | .uncompressed, stored, expanded => expanded = stored
  | .gzip, stored, expanded => ContainerSpec.GzipFile stored expanded
  | .snappy, stored, expanded => Snappy.Wire.Decodes stored expanded
  | .zstd, stored, expanded => Zstd.Format.Decodes stored expanded
  | .lz4Raw, stored, expanded => ∃ block, Lz4Raw.Wire stored block ∧ Lz4Raw.Denotes none [] block expanded
  | .lz4, stored, expanded => Lz4Hadoop.Frames stored expanded
  | _, _, _ => False

/-- The codecs `Expands` specifies. -/
def Specified : Payload.Codec → Prop
  | .uncompressed | .gzip | .snappy | .zstd | .lz4Raw | .lz4 => True
  | _ => False

/-- The specified codecs whose payload decoder is also proved complete for `Expands`. -/
def Complete : Payload.Codec → Prop
  | .uncompressed | .lz4Raw => True
  | _ => False

/-- The expanded bytes of a page body: the whole V1 body, or the raw V2 level
prefix and the expanded V2 value suffix. -/
inductive Expanded where
  | v1 (body : List UInt8)
  | v2 (levels values : List UInt8)
  deriving DecidableEq, Repr

/-- The codec-covered slice under `codecId`, of exact stored and expanded sizes. -/
def CodecSlice (codecId : Int) (compressed uncompressed : Nat) (stored expanded : List UInt8) : Prop :=
  stored.length = compressed ∧ expanded.length = uncompressed ∧
    ∃ codec, Payload.Codec.ofId codecId = some codec ∧ Expands codec stored expanded

/-- One data page body. `codecId` is the column's footer codec. -/
def Holds (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version)
    (stored : List UInt8) : Expanded → Prop
  | .v1 body =>
    (∃ definitionEncoding repetitionEncoding, version = .v1 definitionEncoding repetitionEncoding) ∧
      CodecSlice codecId sizes.compressed sizes.uncompressed stored body
  | .v2 levels values =>
    ∃ nulls rows repetitionBytes definitionBytes isCompressed,
      version = .v2 nulls rows repetitionBytes definitionBytes isCompressed ∧
      repetitionBytes + definitionBytes ≤ sizes.compressed ∧
      repetitionBytes + definitionBytes ≤ sizes.uncompressed ∧
      levels.length = repetitionBytes + definitionBytes ∧
      ∃ encoded, stored = levels ++ encoded ∧
        CodecSlice (ScalarPage.v2Codec codecId isCompressed)
          (sizes.compressed - (repetitionBytes + definitionBytes))
          (sizes.uncompressed - (repetitionBytes + definitionBytes)) encoded values

/-- Resource limits, separate from the semantics. -/
def Fits (limits : ScalarPage.Limits) (sizes : ScalarPage.Sizes) : Prop :=
  sizes.compressed ≤ limits.compressedBytes ∧ sizes.uncompressed ≤ limits.uncompressedBytes

end Silmaril.Formats.Parquet.PageBody

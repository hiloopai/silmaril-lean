# Parquet data-page bodies

[`PageBody`](../../../Silmaril/Formats/Parquet/PageBody/Defs.lean) relates the
stored body of one Parquet data page to its expanded bytes. It depends only on
the column's footer codec id, the exact stored slice, the page version and the
two declared sizes:

- In a V1 page the whole stored body is codec-covered.
- In a V2 page the repetition and definition level prefix is stored raw. The
  value suffix is codec-covered only when the header's `is_compressed` flag
  (default true) is set.

`Holds` states this. `Expands` gives the codec semantics with no decoder and
no resource limit:

- UNCOMPRESSED is the identity.
- GZIP is the existing declarative RFC 1952 file `ContainerSpec.GzipFile`
  ([`ContainerSpec`](../../../Silmaril/Formats/Compression/ContainerSpec/Defs.lean)).
  A file is one or more members, each with:
  - the fixed header fields and the optional FEXTRA, FNAME, FCOMMENT and FHCRC
    fields;
  - a `DeflateSpec.Stream` body, the independent RFC 1951 relation;
  - the CRC32 and ISIZE trailer, checked against `crc32Spec`.

  There are no bytes after the last member. `XFL`, `OS`, `MTIME`, FEXTRA
  subfields and name/comment contents are unconstrained. Trailing non-member
  bytes are not admitted. No decoder appears in these relations;
  `ContainerSpec.Thms` proves the existing gzip readers sound and complete for
  them.
- SNAPPY is the raw block grammar and denotation
  [`Snappy.Wire.Decodes`](parquet-raw-snappy.md#independent-grammar-and-denotation).
- ZSTD is [`Zstd.Format.Decodes`](../formats/zstd-huffman-frame.md#budget-free-one-frame-relation):
  exactly one standard frame, with no dictionary, the header grammar, the
  content checksum verified when present, and some finite budget. Skippable
  and concatenated frames are not specified.
- LZ4_RAW is the `Lz4Raw.Wire` grammar with `Lz4Raw.Denotes` from empty history.
- Legacy LZ4 (codec 5) is [`Lz4Hadoop.Frames`](parquet-lz4-hadoop.md): zero or
  more single-chunk Hadoop blocks (big-endian decompressed and compressed
  sizes), each one raw LZ4 block under the same `Lz4Raw` relations. Arrow's
  raw-block fallback is not admitted, and codec 5 is not codec 7.

LZO and Brotli are not specified.

Specifying any of these needs an independent grammar or denotation first.
Resource limits are the separate `Fits`.

[`PageBody.Thms`](../../../Silmaril/Formats/Parquet/PageBody/Thms.lean) proves:

- `decode_specified_sound`: for every specified codec, a `Payload.decode`
  success is `Expands` at the declared sizes within the limits.
- `decode_specified_iff`: for the `Complete` codecs, UNCOMPRESSED and LZ4_RAW,
  `Payload.decode` succeeds exactly on `Expands` at the declared sizes within
  the limits. The LZ4_RAW case uses `Lz4Raw.decode_complete`. Snappy
  completeness is not yet proved.
- `prepared_v1_holds` and `prepared_v2_holds`: the existing
  `ScalarPage.PreparedWire` evidence yields `Holds` for a specified codec. V1
  also yields the level/value split of the expanded body. V2 also yields the
  raw level prefix and the expanded value bytes.
- `byteArray_decodePage_holds`: the admitted PLAIN BYTE_ARRAY page callback
  supplies `Holds` and `Fits` for its exact framed body under the footer codec.
  This includes Snappy.
- `snappyInt32_decodePage_holds`: the existing Snappy INT32 PLAIN callback
  (`FlatScan.Snappy.decodePage`) supplies `Holds` under codec 1 and `Fits`.

For GZIP:

- `decode_gzip_member`: the payload decoder's GZIP path is the single-member
  profile. A success is exactly one `ContainerSpec.GzipMember` covering the
  slice. Concatenated members are specified but not produced by that path.
- `gzip_gnu_hello`: the GNU gzip `hello` member, whose decoder result is
  kernel-checked, satisfies `Expands .gzip`.

For legacy LZ4 (codec 5), which `Payload.decode` does not read:

- `lz4Hadoop_slice`: a `Lz4Hadoop.decode` success at exact sizes is a
  `CodecSlice` under codec 5.
- `parquetMr_c0_v1`: the exact V1 data page body of column `c0` in
  apache/parquet-testing `hadoop_lz4_compressed.parquet` (parquet-mr 1.10.1,
  compressed size 12, uncompressed size 3) satisfies `Holds` under codec 5.
  This is kernel-checked.

No ordered whole-file point admits codec-5 chunks yet. The independent
codec-5 files use INT64, DOUBLE and dictionary-flagged pages, which are outside
the flat INT32/BYTE_ARRAY PLAIN profile.

For ZSTD pages, which do not go through `Payload.decode`:

- `zstdPayload_slice`: the existing codec-6 payload evidence is a `CodecSlice`.
- `zstdPrepared_holds`: `FlatColumn.Zstd.PreparedWire` yields `Holds` under
  codec 6 for V1 and V2.
- `zstd_decodePage_holds`: the INT32 ZSTD callback supplies `Holds` and `Fits`.

[`Ordered.Zstd.Pages`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Pages/Thms.lean)
lifts these to whole files. `int32_zstd` and `byteArray_zstd` show that every
ZSTD chunk of an `Ordered.Zstd` derivation satisfies `ZstdChunkWire`: each page
additionally satisfies `PageBody.Holds` under codec 6.

[`Ordered.Codec.Snappy`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Snappy/Thms.lean)
lifts these to whole files. `int32_snappy` and `byteArray_snappy` show that
every Snappy chunk of an `Ordered.Codec` derivation satisfies
`SnappyChunkWire`: each page additionally satisfies `PageBody.Holds` under
codec 1.

## Common PLAIN callback and LZ4_RAW chunks

[`FlatColumn.Plain.decodePage`](../../../Silmaril/Formats/Parquet/FlatColumn/Plain/Defs.lean)
is the common PLAIN page callback for any `ScalarPage.Kind`. It generalizes
`Plain.ByteArray.File.decodePage`: page parameters, including the footer codec,
come from the header and chunk metadata, and `ScalarPage.decode` does the rest.
`plain_decodePage_holds` proves it supplies `Holds` and `Fits` for a specified
codec.

`FlatColumn.CodecProfile.lz4Raw` admits codec-7 chunks in the common column
walk. Their pages carry no CRC, as for the other non-Snappy profiles.

## Codec table

[`PageBody.table`](../../../Silmaril/Formats/Parquet/PageBody/Table/Defs.lean)
is the Parquet instance of the generic
[`Compression.Lossless`](../../../Silmaril/Formats/Compression/Lossless/Defs.lean).
It binds each specified footer codec id (0, 1, 2, 5, 6, 7) to its `Expands`
extension. LZO (3) and Brotli (4) are missing, not empty. `gzipZstd` is the
scoped GZIP/ZSTD table, and `gzipZstd_le` includes it in `table`.

`codecSlice_iff` shows that a codec-covered page slice is exactly a table
decoding at the declared stored and expanded sizes. `Holds` therefore reads
its V1 body and its V2 value suffix through the table. The suffix uses codec 0
when `is_compressed` is false, while the raw level prefix and the size
conditions stay in `Holds`.

`gzip_encodable` and `gzipZstd_gzip_encodable` show that every byte string has
a GZIP stored form, via the existing encoder's round trip. `uncompressed_encodable`
does the same for codec 0.

## Page bodies over a codec collection

[`PageBody/Collection`](../../../Silmaril/Formats/Parquet/PageBody/Collection/Defs.lean)
states the page-body relation for any collection of abstract extensions
`t : Lossless.Table Bytes Int`, and keeps checked implementations separate.

- **Relation.** `SliceWith t` and `HoldsWith t` keep `Holds`'s V1/V2 byte
  framing, exact sizes and uncompressed V2 suffix (`v2Codec`) verbatim.
- **Defaults agree.** `holdsWith_table_iff`: `HoldsWith table` is `Holds` for
  every codec id. Ids `t` does not bind relate nothing (`sliceWith_missing`);
  LZO and Brotli stay unsupported (`table_lzo`, `table_brotli`). Collections are
  monotone (`holdsWith_mono`).
- **Checked dispatch.** `Checked t` is a slice decoder with a soundness
  witness, generic in its error type. `payload : Checked table Payload.Error`
  is the existing `Payload.decode`, which succeeds on codecs 0, 1, 2 and 7.
  `checked zstd lz4Budget : Checked table DispatchError`
  ([`Collection/Dispatch`](../../../Silmaril/Formats/Parquet/PageBody/Collection/Dispatch/Defs.lean))
  covers every supported codec. ZSTD uses the existing
  `FlatColumn.Zstd.decodePayload`, unchanged (`dispatch_zstd`). Legacy LZ4 uses
  `Lz4Hadoop.decode` with exact-size checks. Other ids use `Payload.decode`
  (`dispatch_other`). `dispatch_sound` shows every success is a slice of
  `table` at the declared sizes. Completeness is not part of `Checked`.

### Checked page bodies

[`Collection/Body`](../../../Silmaril/Formats/Parquet/PageBody/Collection/Body/Defs.lean)
lifts any checked slice decoder `C : Checked t ε` to a whole page body,
`bodyWith C limits codecId sizes version stored`.

- **V1.** One slice under `codecId` at the declared sizes.
- **V2.** It checks that the level prefix fits both sizes and that the stored
  length is exact. The prefix stays raw. The suffix is one slice under
  `v2Codec codecId isCompressed` at the reduced sizes.
- **Soundness.** `bodyWith_sound`: every success satisfies `HoldsWith t`.
  Completeness is not claimed.
- **Scope.** Level decoding and masks stay with the profile readers, which are
  unchanged.
- **Examples.** `Body/Examples` checks in the kernel a GZIP V2 page body (the
  GNU `hello` member behind a raw level prefix) and its `is_compressed = false`
  variant through the default `payload`, both carried to `Holds`, and rejects a
  wrong stored length.

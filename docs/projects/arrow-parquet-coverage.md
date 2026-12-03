# Arrow and Parquet coverage

The baseline audit used [main snapshot `5a6474bbe3`](https://github.com/hiloopai/silmaril-lean/tree/5a6474bbe3362f47966793083b1c8f20f9443b49).
Each profile entry, including later additions, applies to the linked entry
point, its admitted input and its observation. The specification pins describe the wire standards. The matrix
separately records executable paths, Lean laws and independent fixture evidence.

- **Specified** means the pinned standard defines the feature.
- **Executable** means a landed reader, writer or operation implements the
  stated profile. Read and write coverage can differ.
- **Metadata/AST** means the entry point parses or models declarations or
  descriptors. Payload decoding requires its own executable profile.
- **Proved** means the cited Lean theorem establishes the stated property,
  under its own assumptions and limits.
- **Interoperable on fixtures** means an independent producer or consumer
  checked the indicated bytes or observations. Read-side evidence starts
  with independent bytes. Write-side evidence uses actual Silmaril output.
  Fixture edits and native-only controls have their own scope.
- **Refused** identifies a documented rejection or exclusion of the named
  entry point. **Pending** tracks work outside landed coverage. Rows are
  representative and leave unspecified combinations unclassified.

## Pinned specifications

| Area | Baseline |
| --- | --- |
| Arrow | Columnar format **1.5** and IPC metadata **V5** from Apache Arrow **26.0.1**, commit `9e5d6978e9acf372cc989aaaf94e863fe8582c90`. Keep format, IPC metadata, and producer library version separate. [Columnar and IPC](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst) · [Versioning](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Versioning.rst) · [Schema, Message, File and tensor IDLs](https://github.com/apache/arrow/tree/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format) |
| Arrow metadata wire | FlatBuffers commit `03fffb25e2d777462b719cb4964249c30b19d58f`, tag `v25.12.19-2026-02-06-03fffb2`. [Wire internals](https://github.com/google/flatbuffers/blob/03fffb25e2d777462b719cb4964249c30b19d58f/docs/source/internals.md) |
| Parquet | `apache-parquet-format-2.14.0`, commit `04d56f291ff963e98bc37ab8100e2fc133ff583c`. Track footer version, page version and emitted encodings independently of the spec release. [File and pages](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md) · [Thrift IDL](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift) · [Encodings](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md) · [Logical types](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md) · [Compression](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md) |
| Parquet metadata wire | Apache Thrift v0.25.0, commit `27e8a425ffb498e190df3a12e239326bf5ba9ed6`. [Compact protocol](https://github.com/apache/thrift/blob/27e8a425ffb498e190df3a12e239326bf5ba9ed6/doc/specs/thrift-compact-protocol.md) · [Parquet protocol extensions](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/BinaryProtocolExtensions.md) |
| Compression wire | Snappy 1.2.2 at `6af9287fbdb913f0794d0148c6aa43b58e63c8e3`, and LZ4 v1.10.0 at `ebb370ca83af193212df4dcbadcc5d87bc0de2f0`. Use the format-specific framing and codec IDs. [Snappy raw](https://github.com/google/snappy/blob/6af9287fbdb913f0794d0148c6aa43b58e63c8e3/format_description.txt) · [LZ4 block and frame](https://github.com/lz4/lz4/tree/ebb370ca83af193212df4dcbadcc5d87bc0de2f0/doc) · [DEFLATE RFC 1951](https://www.rfc-editor.org/rfc/rfc1951) · [Gzip RFC 1952](https://www.rfc-editor.org/rfc/rfc1952) · [Zstd RFC 8878](https://www.rfc-editor.org/rfc/rfc8878) · [Brotli RFC 7932](https://www.rfc-editor.org/rfc/rfc7932) |
| Time and text | ISO 8601-1:2019 including Amd 1:2022 and ISO 8601-2:2019 for extensions. RFC 3339 §5.6–5.7 fixes the first timestamp text profile. RFC 9557 and a pinned tzdb apply when interpreting annotations and named zones. CSV starts at RFC 4180 §2 with explicit dialect and schema policy. [ISO 8601-1](https://www.iso.org/standard/70907.html) · [ISO 8601-2](https://www.iso.org/standard/70908.html) · [RFC 3339](https://www.rfc-editor.org/rfc/rfc3339) · [RFC 9557](https://www.rfc-editor.org/rfc/rfc9557) · [tzdb 2025b](https://github.com/eggert/tz/tree/7e1145bfdb9630c127841dc8ce808a937a300938) · [RFC 4180](https://www.rfc-editor.org/rfc/rfc4180) · [CSVW, 2015](https://www.w3.org/TR/2015/REC-tabular-data-model-20151217/) |
| SQLite | SQLite **3.54.1**, Git mirror `57520227c95396ce39ba6ecaac8d475b78dd3964`, for the cited file and catalog profile. [SQLite source](https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964) · [File format](https://sqlite.org/fileformat2.html) |
| Dataset and legacy producers | Hive 4.1.0 at `75e40b7537c91a70ccaa31c397d21823c7528eeb`, Arrow 26.0.1, Spark 4.1.0 at `e221b56be7b6d9e48e107fc4d1cf0c15f02700f8`, parquet-java 1.16.0 at `402c3810c372d29603e181771acebfecc71bef61`. These fix particular interoperability behaviors, including path parsing and INT96. [Hive path escaping](https://github.com/apache/hive/blob/75e40b7537c91a70ccaa31c397d21823c7528eeb/common/src/java/org/apache/hadoop/hive/common/FileUtils.java) · [Arrow partition API](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/dataset/partition.h) · [Spark partitions](https://github.com/apache/spark/blob/e221b56be7b6d9e48e107fc4d1cf0c15f02700f8/sql/core/src/main/scala/org/apache/spark/sql/execution/datasources/PartitioningUtils.scala) · [Spark Parquet writes](https://github.com/apache/spark/blob/e221b56be7b6d9e48e107fc4d1cf0c15f02700f8/sql/core/src/main/scala/org/apache/spark/sql/execution/datasources/parquet/ParquetWriteSupport.scala) · [parquet-java NanoTime](https://github.com/apache/parquet-java/blob/402c3810c372d29603e181771acebfecc71bef61/parquet-column/src/main/java/org/apache/parquet/example/data/simple/NanoTime.java) |

## Format coverage matrix

### Arrow Columnar 1.5 and IPC V5

| Specified area | Executable profile on main | Proved property and independent fixture evidence | Boundary |
| --- | --- | --- | --- |
| Flat arrays and RecordBatch | Little-endian required/nullable Int32 and Utf8. Separate profiles cover Binary, LargeBinary, LargeUtf8, BinaryView and Utf8View. Mixed-flat paths combine Int32, Utf8 and views at the admitted widths. | Checked lengths, null counts, validity, offsets or view buffer assignment, and ordered nullable observations. Read/write fixture scope varies by profile. [Int32/Utf8](arrow-ipc-stream.md) · [Mixed batch](arrow-mixed-flat.md) · [Binary](arrow-binary.md) · [LargeBinary](arrow-large-binary.md) · [LargeUtf8](arrow-large-utf8.md) · [Views](arrow-binary-view.md) | Signed widths and offset sizes follow each profile. The one-field view stream writer emits at most one variadic buffer. This inventory does not assign blanket coverage to unsigned, decimal, floating-point, fixed-size binary or interval families. |
| Recursive schema metadata (AST) | `RecursiveSchema.readFrame` checks a bodyless little-endian V5 Schema's ordered field tree. The baseline handles signed Int32/Int64, List and Struct. The Binary variant has its own entry point. | `readFrame_wire` covers the original metadata, field tables and next offset. PyArrow and an independent FlatBuffers inspector check schema observations. [Schema](arrow-recursive-schema.md) · [Binary schema](arrow-recursive-binary-schema.md) · [Theorem](../../Silmaril/Formats/Arrow/RecursiveSchema/Thms.lean) | Ends before the first record. Children, descriptors and IPC type tags alone give no decoded slot guarantee. |
| Nested array bodies | Dedicated LIST and STRUCT profiles, and recursive List/Struct over Boolean, signed Int32/Int64 and ordinary Binary in the strict stream reader and writer. | `readTrace_wire` and `emit_wire` connect frames and checked readback to declarations, batch counts and visible cells. PyArrow controls include hidden descendants, null/empty containers and opaque octets. [Reader](arrow-recursive-binary-stream.md) · [Writer](arrow-recursive-binary-writer.md) | The cited recursive Binary path uses signed 32-bit Binary offsets. Map, unions, LargeList, ListView, nested dictionaries and run-end encoding are outside that path. |
| Stream and file framing, indexed access | Modern continuation framing and exact EOS for the strict in-memory stream profiles. The flat IPC file reader checks the footer and ordered block index. Separate footer-only ingress and mixed-flat file/window paths have their own admission. | Stream proofs cover framing and rows. File proofs link the selected block to its exact span and relate indexed reads to materialization. Readers and writers have native PyArrow checks for the listed carriers. [Stream](arrow-ipc-stream.md) · [File and footer-only profile](arrow-ipc-file.md) · [Mixed indexed projection laws](../../Silmaril/Formats/Arrow/MixedFlat/File/Window/Projection/Thms.lean) | Exact-EOS streams reject EOF-only termination and trailing data. The flat V5 metadata parser has explicit refusals for unsupported versions, endianness, dictionaries, custom metadata/features and compression. [Metadata checks](../../Silmaril/Formats/Arrow/Metadata/Defs.lean) |
| Linked LZ4 raw history | A bounded raw-block prerequisite retains the standard 64 KiB suffix and expands dependent matches over prior-block and current-overlap bytes. | `recent_length_le`, `advance_length_le` and `expand_cross_block` plus native cross-block and overlap controls. [Profile and reproduction](lz4-linked-block-history.md) | This slice does not parse linked frame flags or bind Arrow buffers. Existing independent frame APIs remain unchanged. |
| Independent LZ4 frame writing | Standalone V1 frames with 64 KiB cuts, exact content size, header, block and content XXH32, and zero blocks for empty input. Separate entry points emit stored blocks or choose strictly smaller distance-one run compression per cut. | Exact encoded size, cumulative preflight, same-cap consumption, and ordered physical block interpretation. Pinned liblz4 v1.10.0 reads actual Lean output in each profile, including two matches in a mixed stored/compressed frame. [Stored](lz4-frame-independent-blocks.md#standalone-stored-block-writer) · [Run compression](lz4-frame-independent-blocks.md#standalone-writer-with-run-compression) | Compression covers homogeneous cuts. Arbitrary match search, linked encoding and IPC binding remain separate. |
| Linked LZ4 frame | Standalone dictionary-free linked LZ4_FRAME over one or more blocks, with stored history contribution, cross-block matches, overlap, exact content size/checksum and cumulative block/work limits. | `decodeCounted` exposes ordered concatenation and block count, while `decodeBlocks_ordered` proves history-threaded ordered expansion and exact room consumption. Native controls cover a genuine linked match, stored history, checksum and quota refusals. The pinned liblz4 payload oracle is in [the profile](lz4-linked-frame.md). | The standalone decoder remains independent of Arrow's typed profiles. The flat stream and typed dictionary readers now have separate opt-in linked entry points with their own aggregate-budget tests. |
| Independent multi-block IPC writing | One opt-in flat signed Int32/UTF-8 V5 BUFFER/LZ4_FRAME record, with measured compressed/stored independent frames, literal fallback and empty descriptors. | The public counted reader restores exact original buffers and typed columns. Lean covers padded descriptor extents and cumulative charges. PyArrow 26.0.1 reads the actual Lean stream fixture, and pinned liblz4 decodes its sized mixed-block buffer. [Record writer](arrow-ipc-lz4-multi-stream.md#independent-multi-block-record-writer) | The writer operates on one record. Compression selects the standalone homogeneous-run profile per 64 KiB cut. |
| IPC buffer codecs | Opt-in BUFFER/ZSTD for plain flat Int32/Utf8 standalone batch and stream reading, and bounded BUFFER/LZ4_FRAME stream reading for independent and dictionary-free linked blocks. Opt-in BUFFER/LZ4_FRAME and BUFFER/ZSTD dictionary paths are enumerated below. Both codecs support empty descriptors and the signed 64-bit `-1` literal sentinel. | Checked body expansion identifies the exact original descriptor slice and its logical buffer. Bounded buffer encoders have their own readback laws. [ZSTD batch](arrow-ipc-zstd.md) · [ZSTD stream](arrow-ipc-zstd-stream.md) · [ZSTD buffer encoder](arrow-ipc-zstd-buffer-writer.md) · [LZ4_FRAME one-block body](arrow-ipc-lz4-frame.md) · [Independent and linked LZ4 stream](arrow-ipc-lz4-multi-stream.md) · [LZ4_FRAME buffer encoder](arrow-ipc-lz4-buffer-writer.md) | The ordinary flat parser retains its compression refusal. Existing typed dictionary LZ4_FRAME routes use the one-block profile. The strict `readAll` path supports independent stored or compressed blocks. Opt-in `readAllLinked` dispatches by actual frame mode and adds dictionary-free linked history while preserving exact descriptor spans, prefix/EOS behavior and one aggregate quota across buffers and records. Both paths exclude external codec dictionaries, concatenated and skippable frames. Standalone frame decoding supports multiple independent blocks with exact encoded, decoded, block-count and work caps, and optional checksum and content-size checks. [Independent blocks](lz4-frame-independent-blocks.md) · [ZSTD decoder limits](arrow-ipc-typed-zstd-stream.md) |
| IPC dictionary values and indices | Bounded flat V5 profiles admit one or more schema IDs and one full base per ID. The mixed typed profile supports plain Utf8/Int32 beside Utf8 or signed Int32 dictionary values, with signed or unsigned 8/16/32/64-bit indices. Opt-in companions dispatch linked or independent LZ4 frames in dictionary and record bodies under one cumulative quota, including append-only deltas and replacements. | Wire observations retain typed bases/updates, original optional index slots and schema-ID expansion. A null index and a live index selecting a null dictionary cell have distinct provenance, including when the latter index field is required. [Utf8-only](arrow-ipc-dictionary-many-stream.md) · [Index widths](arrow-ipc-mixed-signed-dictionary-stream.md#opt-in-unsigned-dictionary-indices) · [Mixed values](arrow-ipc-dictionary-mixed-values-stream.md) · [Linked typed LZ4](arrow-ipc-typed-linked-lz4-stream.md) · [Linked typed LZ4 deltas](arrow-ipc-typed-linked-lz4-deltas.md) · [Linked typed LZ4 replacements](arrow-ipc-typed-linked-lz4-replacements.md) | Flat supported layouts and bounded widths apply per entry point. Dictionary index width describes the index slot, independently of the value representation and the current per-ID bound. |
| Compatibility and other interfaces | Profile-specific modern file and stream paths above. | The pinned Arrow corpus includes legacy and big-endian fixtures for future targeted admission. | Pre-continuation framing and V4 metadata, extension interpretation, tensors, sparse tensors, and C Data/C Stream ownership have no checked profile documented here. [Arrow IDLs](https://github.com/apache/arrow/tree/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format) |

#### Typed dictionary IPC read and write modes

All linked cells have bounded executable readers and writers. A stream
requires full bases before events, uses each record's active dictionary by
ID, and checks exact EOS or reports a first refusal with completed prefix.
An indexed append file folds dictionaries in dictionary-footer order and
reads records in record-footer order against the final dictionaries per ID,
independently of frame placement. Replacement semantics are **stream-only**.

| Body profile | Full bases only (stream / indexed file) | Append-only (stream / indexed file) | Stream with appends and replacements |
| --- | --- | --- | --- |
| Uncompressed | [Stream](arrow-ipc-dictionary-mixed-values-stream.md) · [File](arrow-ipc-dictionary-mixed-values-file.md) | [Stream](arrow-ipc-dictionary-mixed-values-stream.md#append-only-reads) · [File](arrow-ipc-dictionary-mixed-values-file.md#append-only-indexed-reading) | [Typed replacement reader and writer](arrow-ipc-dictionary-mixed-values-stream.md#replacement-generations) |
| BUFFER/LZ4_FRAME | Stream [read](arrow-ipc-typed-lz4-stream.md) / [write](arrow-ipc-typed-lz4-stream-writer.md) · File [read](arrow-ipc-typed-lz4-file.md) / [linked read](arrow-ipc-typed-linked-lz4-file.md) / [write](arrow-ipc-typed-lz4-file-writer.md) | Stream [read](arrow-ipc-typed-lz4-deltas.md) / [write](arrow-ipc-typed-lz4-delta-stream-writer.md) · File [read](arrow-ipc-typed-lz4-file-deltas.md) / [linked read](arrow-ipc-typed-linked-lz4-file-deltas.md) / [write](arrow-ipc-typed-lz4-delta-file-writer.md) | [Read](arrow-ipc-typed-lz4-replacements.md) · [Write](arrow-ipc-typed-lz4-replacement-stream-writer.md) |
| BUFFER/ZSTD | Stream [read](arrow-ipc-typed-zstd-stream.md) / [write](arrow-ipc-typed-zstd-stream-writer.md) · File [read](arrow-ipc-typed-zstd-file.md) / [write](arrow-ipc-typed-zstd-file-writer.md) | Stream [read](arrow-ipc-typed-zstd-deltas.md) / [write](arrow-ipc-typed-zstd-delta-stream-writer.md) · File [read](arrow-ipc-typed-zstd-file-deltas.md) / [write](arrow-ipc-typed-zstd-delta-file-writer.md) | [Read](arrow-ipc-typed-zstd-replacements.md) · [Write](arrow-ipc-typed-zstd-replacement-stream-writer.md) |

- **Read and proof scope.** Dictionary and record buffers can contain actual
  compressed blocks. The physical spans and expanded logical buffers are
  tracked separately under the selected limits. LZ4 replacement
  `TraceWire.record_slot` and `TraceWire.dictionary_stable` relate exact
  slots to frame-local generations and preserve earlier observations.
  ZSTD indexed append `Index.final_lookup`, `Index.readBatchAt_slot`
  and `Index.observe_indexed` relate final per-ID values, original slots and
  footer ordinal reads. A localized record refusal still permits later
  direct reads in the indexed profile. [Stream laws](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Thms.lean) · [Indexed laws](../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Thms.lean)
- **Write and proof scope.** The typed writers select empty, literal or
  bounded uniform-run compression where selected by policy. LZ4 emits one
  independent compressed block with a 64 KiB block limit. ZSTD uses one
  dictionary-free single-segment RLE block up to 128 KiB. The reusable
  encoders also support stored LZ4 and raw ZSTD forms. The representative
  `emit_roundtrip` theorems require successful emission under the given
  limits and policy. They recover ordered updates and slots through EOS
  or by footer ordinal. [LZ4 replacement writer laws](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Lz4/Replacement/Writer/Thms.lean) · [ZSTD indexed append writer laws](../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Delta/Writer/Thms.lean)
- **Interop and feature policy.** The typed compressed writers advertise
  `COMPRESSED_BODY`, and the compressed replacement writers also advertise
  `DICTIONARY_REPLACEMENT`. Readers recognize the per-body codec metadata
  even when PyArrow 26.0.1 omits the compression feature. Indexed readers
  require matching normalized opening and footer schemas. The checked
  replacement readers require the replacement feature for full updates.
  PyArrow produces compressed replacements and records, but omits that
  feature. A separately pinned schema-only edit supplies the feature and
  keeps all data frames unchanged. These profiles require the selected BodyCompression table on each
  dictionary and record message. Writer fixtures independently read Lean
  output and inspect actual compressed blocks. [Reader fixture and edit](arrow-ipc-typed-lz4-replacements.md) · [Writer fixture](arrow-ipc-typed-lz4-replacement-stream-writer.md)

### Parquet file, metadata, pages and encodings

| Specified area | Executable profile on main | Proved property and independent fixture evidence | Boundary |
| --- | --- | --- | --- |
| Plaintext file envelope and Compact metadata | Checked `PAR1` footer and snapshot, with validated schema, selected chunk intervals and footer group ordinals. | `readFooter_ok_iff` links the admitted footer to the exact original slice. The pinned Impala `alltypes_plain.parquet` exercises the metadata reader. [Footer laws](../../Silmaril/Formats/Parquet/Footer/Thms.lean) · [Fixture](parquet-footer.md) | Footer admission alone carries no claim about decoded row values. External column files and encryption/authentication are outside the cited snapshot profile. |
| Page framing and checksums | Dictionary and V1/V2 data frames, checked chunk traversal and V2 level/value splits. Opt-in CRC validation is available at the serialized payload boundary. | `readChunk_chain` and `v2Spans_bounds` certify ordered extents. Independent Compact/Parquet page fixtures include truncation and checksum faults. [Framing](parquet-page-framing.md) · [CRC scan](parquet-crc-scan.md) | A checked frame still needs a compatible encoding, level, type and codec reader. CRC policy belongs to the selected reader. |
| PLAIN, encodings and levels | Bounded PLAIN and hybrid levels, selected dictionary and terminal PLAIN fallback, DELTA_BINARY_PACKED, DELTA_LENGTH_BYTE_ARRAY and DELTA_BYTE_ARRAY, BYTE_STREAM_SPLIT and RLE Boolean. Explicit legacy BIT_PACKED and dictionary paths have narrower admission. | Component laws and wire fixtures cover particular encoding/type pairs and integration paths. [Scalar pages](parquet-scalar-page.md) · [Dictionary](parquet-dictionary-chunk.md) · [Delta pages](parquet-delta-page.md) · [Signed INT64 delta scalar writer](parquet-int64-delta-writer.md) · [TIMESTAMP delta V1 file writer](parquet-timestamp-delta-v1-writer.md) · [Byte-stream split](parquet-byte-stream-split-page.md) · [RLE Boolean](parquet-rle-boolean-page.md) · [Legacy levels](parquet-legacy-bit-packed-v1.md) | Admission is per page version, type, level layout, encoding and codec. ALP remains outside these profiles. |
| Native flat and recursive reading | Flat selected uncompressed PLAIN V1/V2 Int32 and opaque BYTE_ARRAY readers, checked UTF-8 binding for annotated text, and a separate uncompressed required Int32/optional DELTA_LENGTH_BYTE_ARRAY file source. Canonical recursive Physical Tree reads cover selected Boolean, signed INT32/INT64 and opaque BYTE_ARRAY leaves with their own path/codec contracts. | Checked group reads recover original slots and footer order. File and Events laws cover completed prefixes on selected-page refusal. PyArrow/Thrift comparisons cover specific paths and page cuts. [Flat projection](parquet-flat-projection.md) · [Delta-length source](parquet-int32-delta-length-file.md) · [Physical Tree](parquet-recursive-physical-tree.md) | The selected mixed logical query requires UTF-8 annotation and strict text payloads, and admits signed Int32. Structural footer validation precedes selected-body reads. Unselected body bytes have no decode guarantee. |
| Flat and nested writing | Bounded uncompressed PLAIN V1 file writers include multi-group opaque BYTE_ARRAY and mixed INT32/BYTE_ARRAY with independently cut columns. The Physical Tree writer covers canonical LIST/Struct with Boolean, signed INT32/INT64 and unannotated BYTE_ARRAY. | Indexed readback laws preserve ordered slots, original groups and checked spans. Independent PyArrow and Thrift verify actual Lean output for the linked profiles. [One-leaf groups](parquet-plain-byte-array-v1-writer.md#ordered-row-groups) · [Mixed page cuts](parquet-mixed-v1-multipage-writer.md) · [Physical Tree](parquet-recursive-physical-writer.md) | The one-leaf and Physical Tree writers use one PLAIN V1 page per leaf per group. Schema-only and a framed zero-row group are distinct. Broader compression/encoding emission and general nested MAP or legacy LIST admission are separate profiles. |
| Page compression and framing | Shared exact payload dispatch handles UNCOMPRESSED, raw Snappy, GZIP and LZ4_RAW. Separate bounded Zstandard and raw Brotli routes compose with selected page readers, including named recursive signed paths. V1 expands the whole stored body and V2 keeps the raw level prefix separate from the value suffix where applicable. | Payload size, consumption and expansion laws have separate codec and integrated page evidence. [Payload dispatch](parquet-page-payload.md) · [Zstd adapter](parquet-flat-zstd.md) · [Recursive Zstd](parquet-recursive-zstd.md) · [Raw Brotli](parquet-brotli-raw.md) | Shared dispatch explicitly refuses LZO, legacy Parquet LZ4, Brotli and Zstandard. Opt-in Brotli admits raw meta-blocks with its documented terminal framing. A bare LZ4 codec ID is distinct from LZ4_RAW and Arrow LZ4 frame. [Dispatch code](../../Silmaril/Formats/Parquet/Payload/Defs.lean) |
| Logical annotations and legacy time | Named DATE and TIMESTAMP profiles bind selected physical leaves. Converted-only TIMESTAMP_MILLIS/MICROS requires opt-in. INT96 has separate Julian-day/nanoseconds-of-day and reader profiles. | Laws relate annotations, validity and exact signed values or INT96 components. Independent fixtures apply to the linked reader/producer profiles. [DATE](parquet-date-binding.md) · [TIMESTAMP](parquet-timestamp-annotation.md) · [Converted-only](parquet-converted-timestamp.md) · [INT96](parquet-int96-file.md) | INT96 carries no intrinsic timezone. Keep other logical types, legacy MAP/LIST rules, Variant, geospatial and FILE at their individually evidenced scope. |
| Indexes and statistics | OffsetIndex checks original page locations and plans row windows. ColumnIndex reads metadata, and a separate signed INT32 checker validates bounds and null claims by decoding pages. Footer validation bounds optional Bloom intervals. | Row-window order/multiplicity and signed containment have separate laws. PyArrow/Thrift fixtures include loose bounds and malformed controls. [Offset index](parquet-offset-index-row-window.md) · [Signed column index](parquet-column-index-signed.md) · [Footer validation](../../Silmaril/Formats/Parquet/Footer/Validation/Defs.lean) | ColumnIndex decoding is metadata admission. Checked containment needs the signed decoder. Bloom interval admission supplies no membership or pruning guarantee. The bounded signed page query below composes both checked indexes. [Page index spec](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/PageIndex.md) · [Bloom filter spec](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/BloomFilter.md) |

### Time, operations and connected profiles

| Area | Executable profile on main | Proved property and independent fixture evidence | Boundary |
| --- | --- | --- | --- |
| Arrow timestamps and exact text | The single-field reader covers Int64 seconds/millis/micros/nanos, preserving the optional timezone annotation including absent versus present-empty. The single-field writer admits only absent (local) or `UTC` (instant) annotations, at all four units. Separate RFC 3339 and exact tick paths cover their own text domains. | Wire readback preserves unit, signed ticks, nulls, descriptor and batch boundaries through EOS. Text and tick proofs state representability and refusal conditions. [Stream reader](arrow-timestamp-stream.md) · [Writer](arrow-timestamp-stream-writer.md) · [Time and tick laws](columnar-timestamp.md) | A preserved timezone name supplies no zone resolution. ISO profiles, named-zone gap/fold handling and leap-second policy belong to their respective datetime interfaces. |
| Arrow and Parquet dates | Single-field IPC stream and indexed-file readers admit Date32 and whole-day Date64. The checked Date32 writer emits signed days, and selected Parquet DATE paths bind INT32 days and emit Date32. | Indexed span and ordered readback laws cover normalized descriptors and nullable dates. PyArrow controls include an indexed late non-whole-day Date64 refusal. [IPC file](arrow-date-file.md) · [Date32 stream writer](arrow-date32-writer.md) · [Selected Parquet DATE](parquet-date-to-ipc.md) | Non-whole-day Date64 is refused by the DATE value decoder. The cited writer uses Date32. Parquet encoding and codec admission belong to the selected DATE reader. |
| Parquet timestamps and codec combinations | Flat modern INT64 millis/micros/nanos, with UTC for adjusted ticks and local values for unadjusted ticks. Selected mixed V2 readers cover admitted uncompressed, Snappy, GZIP and Zstandard PLAIN/dictionary/fallback combinations and opt-in LZ4_RAW PLAIN and dictionaries with terminal PLAIN fallback. Opt-in LZ4_RAW covers nullable modern PLAIN V1/V2 Events, required modern PLAIN V1/V2 through IPC, and modern dictionaries with optional PLAIN fallback through IPC for nullable and required V1/V2. Ordered IPC ingress writes supported modern units as uncompressed or opt-in GZIP PLAIN V1 (one page per column and group). | Required V2 `readGroup_wire` and `convert_readback` cover original spans and IPC tick readback, using empty level spans, zero nulls and matching row/value counts. PyArrow and Thrift checks use original producer bytes and typed mutations. The datetime bridge also covers exact adjusted TIMESTAMP and DATE within its representability rules. [Mixed V2](parquet-timestamp-mixed-codec-v2-uncompressed.md) · [Mixed V2 with LZ4_RAW dictionaries](parquet-timestamp-mixed-codec-v2-lz4.md) · [Mixed V2 with LZ4_RAW PLAIN](parquet-timestamp-mixed-codec-v2-lz4-plain.md) · [Nullable LZ4_RAW](parquet-timestamp-lz4-raw.md) · [Required LZ4_RAW](parquet-timestamp-required-lz4-raw.md) · [Nullable V1 dictionaries](parquet-timestamp-lz4-dictionary.md) · [Required V1 dictionaries](parquet-timestamp-required-lz4-dictionary-v1.md) · [Nullable V2 dictionaries](parquet-timestamp-lz4-dictionary-v2.md) · [Required V2 dictionaries](parquet-timestamp-required-lz4-dictionary-v2.md) · [IPC ingress](arrow-timestamp-ordered-to-parquet.md) · [Datetime bridge](datetime-parquet-interop.md) | Codec-7 admission requires evidence for the selected leaf's repetition and modern annotation. Mixed V2 codec-7 admission covers PLAIN and dictionary-backed chunks through opt-in routes. Converted-only codec-7 annotations and TIMESTAMP writes with other codecs or page versions remain open. Unit conversion is conditional. Parquet has no seconds TIMESTAMP unit. |
| Generic tables and operations | The shared positional `Table` / `Scan` model has typed nullable cells and aligned columns with an explicit row count. `Scan.Projection` permits reorder, repetition and width zero. `Scan.select` keeps true rows in order. Shared Arrow Events carries the completed prefix and terminal result. Bounded flat IPC filter and contiguous slice rebuild buffers. | `AlignedColumns.rowsEquiv`, `project_comp`, and `scan_rechunk` cover abstract observation and composition. PyArrow checks bounded filter and slice outputs. [Table laws](../../Silmaril/Semantics/Relational/Table/Thms.lean) · [Scan laws](../../Silmaril/Semantics/Relational/Scan/Thms.lean) · [Events laws](../../Silmaril/Formats/Arrow/Events/Thms.lean) · [IPC filter](arrow-row-filter.md) · [IPC slice](arrow-row-slice.md) | The abstract equivalence ignores batch boundaries. A wire sink enforces its own names, types, limits and framing. |
| Positional row take | Bounded uncompressed flat Int32/Utf8 IPC V5 stream reads through exact EOS and gathers global natural ordinals under independent request, input and output caps. The output is one batch with the source field order, kinds, names and nullability, including for an empty request. | `select_eq_list`, `getElem?_flatten_batch` and `take_readback` connect table lookup to public wire readback. PyArrow compares actual output with `Table.take` on the pinned mixed input. [Profile, laws and reproduction](arrow-row-take.md) | Complete source validation precedes gathering. A missing ordinal refuses the whole request with its ordinal and observed row count. Canonical output rebuilds buffers and gathers across original batch boundaries. |
| Cross-format logical query | `Values.Events` bridges strict, append and replacement typed IPC streams across uncompressed, LZ4 and ZSTD profiles. `Logical.ofIpc` and `Logical.readParquet` share ordered Utf8/Int32 rows for projection and one nullable signed Int32 comparison (eq, lt, gt). Filter sees the original row before ordered projection. | `collect_project` and `collect_scanInt32` commute with collecting the completed prefix. `replacement_parquet_scanInt32` assumes IPC EOS and matching completed Parquet EOS, ordered schema labels and expanded rows. The result is independent of batch splits. The pinned PyArrow companion has different batch/group cuts and checks nulls and a reordered repeated selection. [IPC adapter laws](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Values/Events/Thms.lean) · [Projection](parquet-flat-projection.md#logical-projection-with-typed-dictionary-ipc) · [Query laws](../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Int32/Thms.lean) | Logical equivalence observes ordered labels, rows and terminal status. Both null routes become the same logical null, and unknown predicates contribute no row. Dictionary metadata, original validity, page data and wire order remain in physical observations. IPC and Parquet errors have separate tags and payloads. |
| Parquet ↔ Arrow | Checked ordered flat projections and independently bounded sinks. Canonical recursive Binary IPC ↔ Parquet Physical Tree bridges preserve visible cells and batch/group ordinals, including explicit empty groups and schema-only input. | The bridge laws bind source exhaustion and target readback, with source errors distinguished from target admission. The linked fixtures independently compare actual carriers and logical rows. [Flat projection](parquet-flat-projection.md) · [Physical Tree to IPC](parquet-recursive-physical-to-ipc.md) · [IPC to Physical Tree](arrow-recursive-binary-to-parquet.md) | Admission can differ by direction. Physical Tree ingress requires positive schema width, distinct sibling names and canonical LIST child names. The existing single-field BinaryView ingress flattens to one group despite the independent multi-group BYTE_ARRAY writer. [BinaryView ingress](binary-view-to-parquet.md) |
| Checked Parquet page-window pruning | A prepared uncompressed PLAIN V1/V2 profile for one selected flat signed Int32 column in one row group validates ColumnIndex containment and OffsetIndex frame/row windows. The shared nullable comparison filters the retained pages before projection. | `verified_of_checks` binds exact decoded slots to both indexes and `Checked.scan_equivalent` gives the ordered rows and EOS of the full selected-column query after admission. Native and pinned PyArrow/Thrift controls cover omitted and retained windows, nulls and absent/false bounds. [Profile, laws and reproduction](parquet-column-index-pruning.md) | Preparation pays the full selected-column decode. Missing or invalid indexes and original data failures refuse a certificate. Query-time omission saves repeat page decodes on the same snapshot. Mixed row-window assembly uses the separate profile below. |
| Checked mixed Parquet row-window assembly | One flat UTF-8/Int32 group in the CRC-free uncompressed PLAIN V1/V2 Events profile. Signed Int32 page admission supplies retained windows. Each selected column is clipped at its own original page cuts. | `readWindows_exact` and `readRetained_rows_exact` give the exact typed batches and rows of the reference slices. Native and pinned PyArrow/Thrift checks cover a retained window starting inside a UTF-8 page and crossing a second page, nulls, ordered filter/project and boundary/budget controls. [Profile, laws and reproduction](parquet-mixed-row-window.md) | The whole selected group decodes first and retains the original error payload. Reframing uses existing page limits, and assembly has aggregate window and traversal caps. |
| Prepared selective Parquet column windows | One bound flat uncompressed V1/V2 column in one group. PLAIN signed Int32 and annotated UTF-8 use existing decoders. Preparation completes the full column and checks the partition derived from its own original page frames. | `Prepared.source_frames` fixes the exact snapshot, footer column and extents. `Prepared.read_exact` gives the ordered nullable slices and original body callback ordinals. The reused PyArrow/Thrift pin and native tests show two of four UTF-8 bodies and one of three Int32 bodies decoded for the same retained window. [Profile, laws and reproduction](parquet-selective-column-window.md) | Repeat queries charge aggregate planning and body work across requested windows. Preparation pays the full read; an invalid value in an omitted page refuses the plan. The per-column bridge derives its own locations from checked headers. |
| Prepared mixed Parquet page query | One uncompressed PLAIN V1/V2 group and one selected signed Int32 predicate with one annotated UTF-8 field. Checked signed bounds supply retained intervals. Both columns use their own selected page clips under a shared repeat budget before the nullable comparison and ordered projection. | `Prepared.run_equivalent` gives the full-group query’s schema, ordered rows and EOS after admission. Native and independent PyArrow/Thrift evidence covers unequal page cuts, nulls, predicate-column omission, and corruption of an omitted text page. Native callbacks decode one of three Int32 bodies and two of four UTF-8 bodies. [Profile, laws and reproduction](parquet-mixed-selective-query.md) | Preparation pays complete reads and certifies the exact snapshot, selected leaves, group and limits. Repeat work skips bodies within captured bytes. The prepared profile selects a pair of flat leaves in one group. |
| Prepared mixed Parquet ordered-leaf equivalence | The three-leaf profile extends the prepared schedule to a nullable signed Int32 predicate plus independently paged nullable UTF-8 leaves across all ordered footer groups. | `Query.Leaves.group_readWindow_values_readback` now computes every successful group-window column value and callback list from `LeafReadback`, `sequence_each_ok`, and the indexed returned columns. `sequence_each_ok` and `sequence_each_indexed` expose the real dependent `sequence each` result at every selected leaf index. `leaf_int32_read_exact` and `leaf_utf8_read_exact` discharge the selected-page slice and callback provenance for each actual executor leaf from `Selective.Prepared.read_exact` and the checked full-column admission. `group_readWindow_rowCount` derives exact row-count alignment from the actual group executor. `run_equivalent_of_rows` retains the outer group-fold witness and shared work/window bounds. The actual three-leaf native and PyArrow/Thrift fixture exercises a permuted projection, nulls, unequal cuts and a corrupt leaf in an excluded group. [Profile and proof seam](parquet-mixed-selective-query.md#ordered-selected-leaves) | The remaining composition is deriving `LeafReadback` for admitted full batches and folding these group values across the outer run. |
| Checked Parquet row-group pruning | The all-INT32 and mixed Utf8/Int32 logical readers can validate usable signed footer bounds on immutable bytes and reuse them for one signed comparison. The mixed plan fixes reader limits, ordered leaves and predicate position. | In the mixed profile, `Checked.scan_equivalent` uses successful exact decode and bound containment for each omitted group. Native and PyArrow controls cover true/unknown cells and a retained late error. [All-Int32](parquet-flat-arrow.md#checked-source-validation) · [Mixed profile](parquet-flat-projection.md#checked-mixed-int32-row-group-pruning) · [Mixed law](../../Silmaril/Formats/Parquet/FlatProjection/Events/Logical/Int32/Pruning/Thms.lean) | Missing or ineligible bounds keep a group in traversal. Failed certification has its own result. Retained reads can still fail at their original ordinal. Savings are subsequent group decodes after admission. |
| Hive manifests and combined pruning | Supplied bounded ordered listings and immutable byte suppliers support typed virtual fields, selected Events and IPC export. Prepared all-Int32 and mixed Utf8/Int32 queries compose partition-only file omission and checked group pruning. Mixed `MixedQuery.prepare` captures bytes per admitted occurrence and certifies explicit partition rejection with empty EOF before omitting a file. | Mixed `prepare_files` preserves ordered admitted occurrences and listing errors. `Checked.run_equivalent` preserves ordered projected rows and the first reachable outcome. Native mixed checks reuse a PyArrow Parquet companion for a skipped file, skipped group, unknown partition and retained source error. [Inventory](hive-manifest-inventory.md) · [Heterogeneous Events](hive-heterogeneous-parquet-events.md) · [All-Int32 prepared query](parquet-flat-arrow.md#prepared-hive-query) · [Mixed plan and laws](parquet-flat-arrow.md#prepared-mixed-utf-8int32-hive-query) | Preparation pays source capture, EOF checks and candidate-group decoding. Query-time omissions avoid decoder opens or decodes on those same snapshots. Unknown partitions and failed checks keep their occurrence; reachable errors retain the literal path. The manifest starts from a caller-supplied listing. |
| Typed CSV/TSV and named Lean tables | The UTF-8 dialect validates a single ASCII separator (including tab), a selectable doubled quote and LF or CRLF framing. Typed rows admit an explicit ordered header/schema and caller cell codecs, with `N` for null and `T` plus payload for a present cell. Selected mixed IPC/named-table and hex BYTE_ARRAY Parquet routes pass the dialect through. | `Csv.Utf8.decode_encode` covers successful lexical emission. Typed inverses use cell codec laws. Named bridges cover ordered rows and insertion into a vacant name. CPython checks lexical bytes and PyArrow/Thrift cover the linked wire routes. [Dialect](utf8-csv.md) · [Typed CSV](typed-utf8-csv.md) · [IPC and named table](arrow-ipc-to-utf8-csv.md) · [Parquet hex bridge](parquet-byte-array-to-ipc.md#typed-hex-csv-interchange) | The typed schema is supplied by the caller. The wire rejects NUL and other unrepresentable controls, raw mixed terminators under LF mode and unsupported quoting modes. CSV does not carry physical batch boundaries. Other adapters retain their own default dialects. |
| SQLite result and checked table connections | Selected SQLite ordered results map nullable Int32 with either BLOB or UTF-8 TEXT to shared tables and Arrow Events, and have bounded typed CSV/TSV and Parquet bridges. BLOB uses opaque BYTE_ARRAY/hex CSV. TEXT uses annotated STRING/UTF8 BYTE_ARRAY and preserves embedded NUL in row and Parquet observations. The checked table projection resolves one INTEGER and one TEXT column before Parquet or stock typed comma CSV and tab TSV export (doubled double quotes, CRLF). | `fromArrow_toArrow`, `decode_encode` and projected `encode_readback` cover the admitted rows and successful emission. Pinned SQLite observes storage classes and order. PyArrow checks producer IPC/Parquet and reads Lean Parquet output where linked. CPython independently reads and reproduces the exact checked projection CSV and TSV, including null/empty/literal tags, signed endpoints and a NUL refusal control. [BLOB CSV](sqlite-result-csv.md) · [BLOB Parquet](sqlite-result-parquet.md) · [TEXT and IPC](sqlite-result-text.md) · [TEXT Parquet](sqlite-result-text-parquet.md) · [Checked Parquet projection](sqlite-projection-parquet.md) · [Checked TSV projection](sqlite-result-text.md#checked-table-projection-to-tsv) · [Checked CSV preflight](sqlite-result-text.md#shared-preflight-for-stock-comma-csv) · [Projection law](../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Parquet/Projection/Thms.lean) | The SQL observation uses a supplied order or the checked table order. Strict narrowing, UTF-8 and required-null checks apply. TEXT CSV refuses NUL. These result adapters and checked projection do not implement general SQL, affinity conversion or insert/import transactions. The SQLite file/catalog baseline uses 3.54.1; the independent result oracles use CPython's SQLite 3.46.1. [Catalog](sqlite-relational-d2.md) · [File oracle](sqlite-file-format.md) |

## Priorities and closure conditions

### Declarative whole-file relation milestone

The shared relation substrate now provides a category of byte-indexed table
relations. The object is `(T, R)` with `R : Bytes → T → Prop`, and a morphism
stores a table function plus relation preservation. The identity fiber is
proved equivalent to pointwise inclusion, with the complete lattice inherited
pointwise from `Prop`. Pullback and existential image are available with their
adjunction. The concrete date-free carrier example and the first Parquet clause
are documented in [declarative-format-relations](declarative-format-relations.md).

The initial Parquet relation is an explicit whole-file flat PLAIN profile for
exactly two leaves, one INT32 at physical schema position 0 and one BYTE_ARRAY
at position 1, both uncompressed. Its derivation retains the checked footer,
physical bindings, all row-group indices, and page-level `GroupWire` evidence.
The profile rejects a swapped schema through `openFileOrdered` and
`swapped_schema_control`. It does not claim unrestricted Parquet validity or
general feature completeness. Its feature set is a conservative requirement
for the admitted profile, including files with no data pages. Feature
allowlists are monotone. Arbitrary profile joins are included in the profile
allowing the union of their feature sets, while equality is intentionally
withheld for witness-based unions.

1. **IPC and table operations.** The bounded flat Int32/Utf8 stream
   concatenation checks each source through exact EOS and requires an
   identical ordered schema. It preserves batch cuts and empty batches.
   Whole-output bytes and work are checked before serialization, and
   successful collection equals ordered table append through EOS.
   PyArrow regenerates both inputs and reads the actual Lean output.
   [Stream concatenation](arrow-stream-concat.md) · [Positional take](arrow-row-take.md)
2. **Parquet pruning and Hive.** The prepared mixed Int32/UTF-8 page
   query now covers ordered footer groups on one immutable snapshot.
   It preflights cumulative preparation and repeat work across both
   columns, and agrees with the unpruned nullable query through EOS.
   Native checks and PyArrow/Thrift cover a three-group pin with unequal
   page cuts, an excluded middle group and a preparation-time corruption
   refusal. The next scope is additional ordered flat leaves.
   [Mixed selective groups](parquet-mixed-selective-query.md#ordered-footer-groups)
3. **Parquet encodings and time.** The modern TIMESTAMP
   DELTA_BINARY_PACKED writer now emits ordered nonempty row groups with
   one uncompressed DataPage V1 per group and a flat required or optional
   signed INT64 leaf. Each group restarts deltas. Lean checks whole-file
   readback, original extents and exact optional ticks. PyArrow and Thrift
   check actual Lean files across all scales and UTC/local annotations.
   The next scope is an interoperable compression profile for these
   measured delta pages.
   [Ordered group writer](parquet-timestamp-delta-v1-writer.md#ordered-row-groups) ·
   [Matching reader](parquet-timestamp-delta.md)
4. **Codec limits.** The linked LZ4 history and counted frame decoders
   have landed, along with opt-in plain and typed dictionary IPC readers.
   Typed streams cover full bases, appends and replacements. Typed indexed
   files cover full bases and appends. A standalone bounded independent
   writer emits exact 64 KiB stored-block frames and has an opt-in
   homogeneous-run compression mode with per-block stored fallback.
   The opt-in flat IPC record writer uses those independent frames with
   literal fallback and exact aggregate body limits. General match search,
   linked frame writing and a multi-record writer remain open.
   [Linked frames](lz4-linked-frame.md) · [Plain IPC](arrow-ipc-lz4-multi-stream.md) ·
   [Typed linked stream](arrow-ipc-typed-linked-lz4-stream.md) ·
   [Stream appends](arrow-ipc-typed-linked-lz4-deltas.md) ·
   [Stream replacements](arrow-ipc-typed-linked-lz4-replacements.md) ·
   [Indexed bases](arrow-ipc-typed-linked-lz4-file.md) ·
   [Indexed appends](arrow-ipc-typed-linked-lz4-file-deltas.md) ·
   [Single-block writer](arrow-ipc-lz4-buffer-writer.md) ·
   [Standalone stored writer](lz4-frame-independent-blocks.md#standalone-stored-block-writer) ·
   [Standalone run writer](lz4-frame-independent-blocks.md#standalone-writer-with-run-compression) ·
   [Multi-block record writer](arrow-ipc-lz4-multi-stream.md#independent-multi-block-record-writer)
5. **SQLite and delimited interchange.** The checked SQLite INTEGER/TEXT
   projection shares one exact preflight for stock comma CSV and tab TSV,
   both with doubled quotes and CRLF. It checks the wire quota before
   serialization, after materializing and validating the ordered projection.
   Lean proves exact bytes, error order and ordered readback. Pinned
   SQLite/CPython checks exact and one-under quotas for both choices.
   Preflight for other typed codecs or configurable dialects remains open.
   [Checked TSV projection](sqlite-result-text.md#checked-table-projection-to-tsv) · [Checked CSV preflight](sqlite-result-text.md#shared-preflight-for-stock-comma-csv)

For each new claim record the admitted wire/profile, limits, exact
consumption, theorem scope and reproducible fixture commands. Prove reader
soundness and bounded admission where applicable, plus writer validity and
readback at the specified observation. Name intentional erasures such as
batch flattening. Keep complete-carrier outcomes distinct from prefix events.
[Contribution rules](../../AGENTS.md) · [Axiom policy](../../policy.toml)

## Fixture and build evidence

### Representative reproduction

The following commands reproduce selected matrix entries with the [repository Lean toolchain](../../lean-toolchain), CPython 3.13.5
(SQLite 3.46.1), PyArrow 26.0.1 and Thrift 0.25.0. Use the
[hash-pinned Python wheels](../../tests/formats/columnar-timestamp-wire/requirements.txt)
for these selected oracles and run from the repository root. The timestamp
oracle also uses system liblz4 1.10.0 for independent raw-block decoding. The tests
cover the cited cases. Other matrix entries link their own evidence.

```sh
lake build --wfail arrow_ipc_metadata_tests \
  +Silmaril.Formats.Arrow.RecursiveSchema.Thms \
  +Silmaril.Formats.Compression.Lz4Frame.Multi.Axioms \
  +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Axioms \
  +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.Axioms \
  +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Axioms \
  +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.MixedQuery.Axioms \
  +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Thms \
  parquet-timestamp-required-lz4-dictionary-v2-regression \
  +Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Axioms \
  +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Checks \
  +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Checks \
  sqlite-projection-parquet-regression sqlite-result-text-regression

out=$(mktemp -d)
mkdir "$out/streams" "$out/files"
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures "$out/streams"
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures "$out/files"
python3.13 -I scripts/arrow-recursive-schema-oracle/check.py
python3.13 -I scripts/lz4-frame-multi-oracle/check.py
python3.13 -I scripts/arrow-ipc-lz4-multi-oracle/check.py
python3.13 -I scripts/arrow-ipc-dictionary/typed_lz4_replacements.py
python3.13 -I scripts/arrow-ipc-dictionary/typed_lz4_replacement_stream_writer.py "$out/streams"
python3.13 -I scripts/arrow-ipc-dictionary/typed_zstd_delta_file.py
python3.13 -I scripts/arrow-ipc-dictionary/typed_zstd_delta_file_writer.py "$out/files"
python3.13 -I scripts/arrow-ipc-dictionary/parquet_logical_events.py
python3.13 -I scripts/parquet-timestamp-required-lz4-dictionary-v2-oracle/check.py
python3.13 -I scripts/arrow-timestamp-ordered-gzip-to-parquet-oracle/check.py
python3.13 -I scripts/csv-utf8-oracle/check.py
python3.13 -I tests/formats/sqlite-result-text/oracle.py
python3.13 -I tests/formats/sqlite-projection-parquet/oracle.py
python3.13 -I scripts/sqlite-projection-tsv-oracle/check.py
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
```

| Representative check | Evidence direction and scope |
| --- | --- |
| Recursive Arrow schema | PyArrow produces and inspects Schema metadata, and Lean checks the typed AST and cursor. |
| Modern TIMESTAMP delta V1 writing | PyArrow 26.0.1 and Thrift 0.25.0 read seven hash-pinned whole files produced by Lean. The oracle checks tag 5, optional RLE definition levels, footer extents, millisecond/microsecond/nanosecond annotations and exact nullable signed ticks. [Profile and reproduction](parquet-timestamp-delta-v1-writer.md) |
| Linked LZ4 indexed appends | PyArrow 26.0.1 reproduces and reads the original independent-frame file. A labeled mixed-mode control retains payloads and footer extents from the reordered pin while changing selected frame flags and header checksums. Native reads check footer-order lookup and shared exact and one-under quotas. The separate liblz4 oracle exercises genuine cross-block history. [Profile and reproduction](arrow-ipc-typed-linked-lz4-file-deltas.md) |
| LZ4 replacements and ZSTD indexed appends | The native executable checks pinned producer bytes and localized refusals, including the separately pinned feature/footer edits. The corresponding Python oracles verify the original carriers and edits. Separate writer oracles read actual Lean output with compressed blocks. |
| Standalone independent LZ4 blocks | Pinned liblz4 produces two frames with a compressed block and a stored block, with and without optional fields. Lean and liblz4 recover identical bytes. The frame theorem covers exact envelope, block order and limits. |
| Standalone independent LZ4 stored writer | Pinned liblz4 v1.10.0 consumes actual Lean-emitted empty, single-block and three-block frames and recovers the exact original bytes. The oracle checks every stored word and payload extent, and pins all three hashes. [Reproduction](lz4-frame-independent-blocks.md#standalone-stored-block-writer) |
| Standalone independent LZ4 run writer | Pinned liblz4 v1.10.0 consumes the actual Lean-emitted mixed frame and returns all 196,608 source bytes. The oracle inspects two offset-one raw matches, the intervening stored block, wire extents and the empty-frame pin. [Reproduction](lz4-frame-independent-blocks.md#standalone-writer-with-run-compression) |
| Plain IPC independent LZ4 blocks | The pinned original PyArrow carrier uses a linked flag on its multi-block buffer. A labeled substitution supplies genuine independent liblz4 blocks and an Arrow literal. PyArrow verifies rows, liblz4 verifies expanded buffers, and native Lean checks exact quotas and failure prefixes. |
| Logical query and Hive | The PyArrow fixture oracle compares expanded IPC and Parquet rows and changed batch cuts. Native checks exercise checked skips, null or unknown predicates, projection and retained errors. The mixed Hive proof is relative to captured snapshots. |
| Required modern V2 LZ4_RAW TIMESTAMP | PyArrow/Thrift check original page metadata and compressed/uncompressed value sections. PyArrow reads Lean's emitted Arrow IPC and checks signed ticks and original group cuts. |
| Ordered TIMESTAMP GZIP PLAIN V1 | Genuine pinned PyArrow IPC feeds Lean; PyArrow reads Lean Parquet and compares exact signed ticks and nulls. Thrift and zlib verify annotations, headers and extents, and at least one page shrinks. The public reader theorem covers ordered readback through EOS. |
| CSV/TSV and SQLite | CPython checks the lexical dialect subset and reads and writes the stock TSV of a checked SQLite projection. The ordered SQL query verifies storage values and order, and a separate NUL control verifies Lean's typed wire refusals. PyArrow produces SQLite TEXT IPC fixtures and reads the checked SQLite projection's Lean Parquet output. |

### Reference corpus pins

These public fixtures provide immutable inputs for the indicated checks. Use
smaller generated fixtures for individual IPC schemas and Parquet page profiles. The hashes identify the inputs. The expected framing observations
do not establish reader, writer or theorem coverage.

| Pinned input | SHA-256 | Expected check |
| --- | --- | --- |
| [Arrow primitive file][arrow-file] | `7aab19247177ea959506d7b192e8e21235f082267c72f394bb788c615ce03f54` | `ARROW1` at both ends, 2,000-byte footer at 20,288. |
| [Arrow primitive stream][arrow-stream] | `ea7546616d90c9de86d9c8045d53a6ec647070121f695971d0da830a2ebac19e` | Continuation marker, 1,928-byte first metadata span and explicit EOS. |
| [Arrow primitive reference JSON][arrow-json] | `ff3aebe4380cb9f22da7e5a7356d0c0ba4ba4567a5ee94a55876701cd70d58af` | 30 fields, with 17 and 20 rows in the two batches. |
| [Parquet alltypes_plain.parquet][parquet-plain] | `12a618d20a59ee0967fef45e7ec1ff6d451e724838edc1bbeac780ca15e8fcc4` | `PAR1` at both ends, 730-byte footer at 1,113. |

Select later fixtures from the [Arrow integration corpus][arrow-corpus] at
`5a26d35785ff8761e56d79eebff971f6f737e18c` (legacy, big-endian, dictionary,
datetime and nested) and the [Parquet corpus][parquet-corpus] at
`0e00127a431f83388d38eebb22cf644d06e86a15` (including
`datapage_v2.snappy.parquet`, `datapage_v1-corrupt-checksum.parquet`,
`int96_from_spark.parquet` and `lz4_raw_compressed.parquet`).

For new profiles pin the original bytes or generation commands, hashes,
producer versions and options, then record independent read-side and
write-side checks separately. Run the touched theorem and runtime roots
with `lake build --wfail` and the corresponding `make check` targets.
Record the checked commit and any oracle-specific dependency or skip.
[Development setup](../development.md) · [Build targets](../../Makefile) ·
[CI path filters](../../.github/paths-filter.yml)

[arrow-corpus]: https://github.com/apache/arrow-testing/tree/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration
[arrow-file]: https://github.com/apache/arrow-testing/blob/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration/1.0.0-littleendian/generated_primitive.arrow_file
[arrow-stream]: https://github.com/apache/arrow-testing/blob/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration/1.0.0-littleendian/generated_primitive.stream
[arrow-json]: https://github.com/apache/arrow-testing/blob/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration/1.0.0-littleendian/generated_primitive.json.gz
[parquet-corpus]: https://github.com/apache/parquet-testing/tree/0e00127a431f83388d38eebb22cf644d06e86a15/data
[parquet-plain]: https://github.com/apache/parquet-testing/blob/0e00127a431f83388d38eebb22cf644d06e86a15/data/alltypes_plain.parquet

| Prepared mixed Parquet ordered leaves | Opt-in uncompressed V1 flat profile with signed nullable Int32 predicate followed by distinct nullable UTF-8 leaves. Preparation validates every selected leaf and all footer groups on one snapshot. Repeat reads plan the retained predicate intervals and all selected leaf windows together, preserving caller projection order and one cumulative work/window budget. | `Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves` and the scoped flat-scan regression. The independent PyArrow 26.0.1/Thrift 0.25.0 pin is `scripts/parquet-mixed-selective-leaves/Oracle.py`, SHA-256 `b03e6249106559c878bb8a650fadf0f0c3c2bbdd4c3738d0ce868c9d78a5dd0a`. | The public slice currently exposes the checked schedule and executable native coverage. Full logical equivalence proof and a public reader wrapper remain the next narrow bridge. Preparation deliberately pays complete selected-column reads and does not claim to save that admission work. |

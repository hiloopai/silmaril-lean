# Arrow and Parquet coverage

This inventory describes landed profiles at [main snapshot `23998ec59`](https://github.com/hiloopai/silmaril-lean/tree/23998ec595b1fd2948fbd90f0a40a54e364026fb).
Each claim applies to the linked entry point, its admitted input and its
observation. The specification pins describe the wire standards. The matrix
separately records executable paths, Lean laws and independent fixture evidence.

- **Specified** means the pinned standard defines the feature.
- **Executable** means a landed reader, writer or operation implements the
  stated profile. Read and write coverage can differ.
- **Proved** means the cited Lean theorem establishes the stated property,
  under its own assumptions and limits.
- **Interoperable on fixtures** means an independent producer or consumer
  checked the indicated bytes or observations. Each comparator covers its own cases.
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
| Nested and specialized layouts | Dedicated LIST and STRUCT profiles, and recursive List/Struct over Boolean, signed Int32/Int64 and ordinary Binary in the strict stream reader and writer. | `readTrace_wire` and `emit_wire` connect original frames and checked readback to the ordered declaration, batch counts and visible cells. PyArrow controls include hidden descendants, null/empty containers and opaque octets. [Reader laws and fixtures](arrow-recursive-binary-stream.md) · [Writer laws and fixtures](arrow-recursive-binary-writer.md) | The cited recursive Binary path uses signed 32-bit Binary offsets and its own recursive layout. Map, unions, LargeList, ListView, dictionary and run-end encoding are outside it. |
| Stream and file framing, indexed access | Modern continuation framing and exact EOS for the strict in-memory stream profiles. The flat IPC file reader checks the footer and ordered block index. Separate footer-only ingress and mixed-flat file/window paths have their own admission. | Stream proofs cover framing and rows. File proofs link the selected block to its exact span and relate indexed reads to materialization. Readers and writers have native PyArrow checks for the listed carriers. [Stream](arrow-ipc-stream.md) · [File and footer-only profile](arrow-ipc-file.md) · [Mixed indexed projection laws](../../Silmaril/Formats/Arrow/MixedFlat/File/Window/Projection/Thms.lean) | Exact-EOS streams reject EOF-only termination and trailing data. The flat V5 metadata parser has explicit refusals for unsupported versions, endianness, dictionaries, custom metadata/features and compression. [Metadata checks](../../Silmaril/Formats/Arrow/Metadata/Defs.lean) |
| IPC buffer compression | Little-endian V5 BUFFER/ZSTD over flat Int32 and Utf8 in standalone batches and streams, and flat typed dictionary streams and indexed files. ZSTD typed stream and indexed file readers and writers also have opt-in append-only delta profiles. The typed ZSTD stream reader and writer have an opt-in profile that interleaves appends and full replacements. Bounded BUFFER/LZ4_FRAME with at most one independent block per frame feeds typed Utf8/Int32 dictionary streams and indexed files. The LZ4 typed stream and indexed file readers and writers also support opt-in typed appends. The typed LZ4 stream reader and writer also support interleaved full replacements. Both typed writers emit empty, literal and compressed uniform-run forms. The LZ4 buffer encoder also supports stored blocks. The ZSTD buffer encoder emits empty, literal, single raw block and RLE forms. The typed ZSTD stream and indexed file writers use empty, literal and single-block RLE forms. | Proofs preserve original physical spans and exact logical bytes, and relate typed observations to stream or footer order. Pinned PyArrow fixtures exercise both codecs and read back Lean's LZ4 streams and files. [Zstd batch](arrow-ipc-zstd.md) · [Zstd stream](arrow-ipc-zstd-stream.md) · [Typed Zstd stream](arrow-ipc-typed-zstd-stream.md) · [Typed Zstd appends](arrow-ipc-typed-zstd-deltas.md) · [Typed Zstd replacements](arrow-ipc-typed-zstd-replacements.md) · [Typed Zstd replacement writer](arrow-ipc-typed-zstd-replacement-stream-writer.md) · [Typed Zstd stream writer](arrow-ipc-typed-zstd-stream-writer.md) · [Typed Zstd append writer](arrow-ipc-typed-zstd-delta-stream-writer.md) · [Typed Zstd file](arrow-ipc-typed-zstd-file.md) · [Indexed Zstd appends](arrow-ipc-typed-zstd-file-deltas.md) · [Indexed Zstd append writer](arrow-ipc-typed-zstd-delta-file-writer.md) · [Typed Zstd file writer](arrow-ipc-typed-zstd-file-writer.md) · [Zstd buffer encoder](arrow-ipc-zstd-buffer-writer.md) · [LZ4 frame buffers](arrow-ipc-lz4-frame.md) · [LZ4 buffer encoder](arrow-ipc-lz4-buffer-writer.md) · [Typed LZ4 stream](arrow-ipc-typed-lz4-stream.md) · [Typed LZ4 appends](arrow-ipc-typed-lz4-deltas.md) · [Typed LZ4 replacements](arrow-ipc-typed-lz4-replacements.md) · [Typed LZ4 replacement writer](arrow-ipc-typed-lz4-replacement-stream-writer.md) · [Typed LZ4 append writer](arrow-ipc-typed-lz4-delta-stream-writer.md) · [Typed LZ4 stream writer](arrow-ipc-typed-lz4-stream-writer.md) · [Typed LZ4 file](arrow-ipc-typed-lz4-file.md) · [Indexed LZ4 appends](arrow-ipc-typed-lz4-file-deltas.md) · [Indexed LZ4 append writer](arrow-ipc-typed-lz4-delta-file-writer.md) · [Typed LZ4 file writer](arrow-ipc-typed-lz4-file-writer.md) | The ordinary parser rejects compression. Wider LZ4 frame profiles and other compressed dictionary lifecycle profiles remain open. |
| IPC dictionary encoding | Bounded little-endian V5 streams and indexed files support flat Utf8 dictionaries, with single- and multi-ID profiles. Opt-in mixed flat profiles use signed or unsigned 8/16/32/64-bit indices. The mixed-value stream and indexed file profiles also admit signed Int32 dictionary values. | Wire proofs link original dictionary and record bodies to reference expansion by schema ID. Indexed laws link selected observations to footer descriptors and ordinal order. [Strict stream](arrow-ipc-dictionary-stream.md) · [Many-ID stream](arrow-ipc-dictionary-many-stream.md) · [Indexed file](arrow-ipc-dictionary-file.md) · [Mixed-value streams](arrow-ipc-dictionary-mixed-values-stream.md) · [Mixed-value indexed files](arrow-ipc-dictionary-mixed-values-file.md) | Mixed-value streams have an opt-in append-only reader and writer. Mixed-value indexed files have an opt-in append-only reader and writer with a per-ID dictionary footer fold. Opt-in stream replacement readers and writers cover both the Utf8-only and mixed typed value profiles. Nested and compressed dictionaries are outside these profiles. |
| Compatibility and other interfaces | Profile-specific modern file and stream paths above. | The pinned Arrow corpus includes legacy and big-endian fixtures for future targeted admission. | Pre-continuation framing and V4 metadata, extension interpretation, tensors, sparse tensors, and C Data/C Stream ownership have no checked profile documented here. [Arrow IDLs](https://github.com/apache/arrow/tree/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format) |

### Parquet file, metadata, pages and encodings

| Specified area | Executable profile on main | Proved property and independent fixture evidence | Boundary |
| --- | --- | --- | --- |
| Plaintext file envelope and Compact metadata | Checked `PAR1` footer and snapshot, with validated schema, selected chunk intervals and footer group ordinals. | `readFooter_ok_iff` links the admitted footer to the exact original slice. The pinned Impala `alltypes_plain.parquet` exercises the metadata reader. [Footer laws](../../Silmaril/Formats/Parquet/Footer/Thms.lean) · [Fixture](parquet-footer.md) | Footer admission alone carries no claim about decoded row values. External column files and encryption/authentication are outside the cited snapshot profile. |
| Page framing and checksums | Dictionary and V1/V2 data frames, checked chunk traversal and V2 level/value splits. Opt-in CRC validation is available at the serialized payload boundary. | `readChunk_chain` and `v2Spans_bounds` certify ordered extents. Independent Compact/Parquet page fixtures include truncation and checksum faults. [Framing](parquet-page-framing.md) · [CRC scan](parquet-crc-scan.md) | A checked frame still needs a compatible encoding, level, type and codec reader. CRC policy belongs to the selected reader. |
| PLAIN, encodings and levels | Bounded PLAIN and hybrid levels, selected dictionary and PLAIN fallback profiles, DELTA_BINARY_PACKED, DELTA_LENGTH_BYTE_ARRAY and DELTA_BYTE_ARRAY, BYTE_STREAM_SPLIT and RLE Boolean. Explicit legacy BIT_PACKED and dictionary paths have narrower admission. | Component laws and independent fixtures cover particular encoding/type pairs and integration paths. [Scalar pages](parquet-scalar-page.md) · [Dictionary](parquet-dictionary-chunk.md) · [Delta pages](parquet-delta-page.md) · [Byte-stream split pages](parquet-byte-stream-split-page.md) · [RLE Boolean pages](parquet-rle-boolean-page.md) · [Legacy levels](parquet-legacy-bit-packed-v1.md) | Primitive codecs do not establish every legal combination of page version, encoding, codec, logical type or nesting. ALP remains outside these profiles. |
| Flat and nested writing | Bounded uncompressed PLAIN V1 file writers include multi-group opaque BYTE_ARRAY and mixed INT32/BYTE_ARRAY with independently cut columns. The Physical Tree writer covers canonical LIST/Struct with Boolean, signed INT32/INT64 and unannotated BYTE_ARRAY. | Indexed readback laws preserve ordered slots, original groups and checked spans. Independent PyArrow and Thrift verify actual Lean output for the linked profiles. [One-leaf groups](parquet-plain-byte-array-v1-writer.md#ordered-row-groups) · [Mixed page cuts](parquet-mixed-v1-multipage-writer.md) · [Physical Tree](parquet-recursive-physical-writer.md) | The one-leaf and Physical Tree writers use one PLAIN V1 page per leaf per group. Schema-only and a framed zero-row group are distinct. Broader compression/encoding emission and general nested MAP or legacy LIST admission are separate profiles. |
| Page compression and framing | Shared exact payload dispatch handles UNCOMPRESSED, raw Snappy, GZIP and LZ4_RAW. Separate bounded Zstandard and raw Brotli routes compose with selected page readers, including named recursive signed paths. V1 expands the whole stored body and V2 keeps the raw level prefix separate from the value suffix where applicable. | Payload size, consumption and expansion laws have separate codec and integrated page evidence. [Payload dispatch](parquet-page-payload.md) · [Zstd adapter](parquet-flat-zstd.md) · [Recursive Zstd](parquet-recursive-zstd.md) · [Raw Brotli](parquet-brotli-raw.md) | Shared dispatch explicitly refuses LZO, legacy Parquet LZ4, Brotli and Zstandard. Opt-in Brotli admits raw meta-blocks with its documented terminal framing. A bare LZ4 codec ID is distinct from LZ4_RAW and Arrow LZ4 frame. [Dispatch code](../../Silmaril/Formats/Parquet/Payload/Defs.lean) |
| Logical annotations and legacy time | Named DATE and TIMESTAMP profiles bind selected physical leaves. Converted-only TIMESTAMP_MILLIS/MICROS requires opt-in. INT96 has separate Julian-day/nanoseconds-of-day and reader profiles. | Laws relate annotations, validity and exact signed values or INT96 components. Independent fixtures apply to the linked reader/producer profiles. [DATE](parquet-date-binding.md) · [TIMESTAMP](parquet-timestamp-annotation.md) · [Converted-only](parquet-converted-timestamp.md) · [INT96](parquet-int96-file.md) | INT96 carries no intrinsic timezone. Keep other logical types, legacy MAP/LIST rules, Variant, geospatial and FILE at their individually evidenced scope. |
| Indexes, statistics and filtering | OffsetIndex validates locations against original frames and plans row windows. ColumnIndex validates wire metadata. Its signed INT32 reader checks bounds and null claims against a full decode. Footer validation bounds optional Bloom intervals. The flat Arrow reader can validate modern INT32 footer bounds once and reuse them to skip groups on one immutable snapshot and leaf. | Row-window order/multiplicity and signed containment are proved. Pinned PyArrow/Thrift fixtures include loose bounds and malformed controls. [Offset index window](parquet-offset-index-row-window.md) · [Signed index](parquet-column-index-signed.md) · [Footer validation](../../Silmaril/Formats/Parquet/Footer/Validation/Defs.lean) · [Checked row-group pruning](parquet-flat-arrow.md#checked-source-validation) | Admission checks successful decoding and containment for each group with usable bounds. Other groups stay in the scan. Predicate-driven page skipping remains **pending**. Bloom interval validation supplies no split-block membership or pruning guarantee. [Page index spec](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/PageIndex.md) · [Bloom filter spec](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/BloomFilter.md) |

### Time, operations and connected profiles

| Area | Executable profile on main | Proved property and independent fixture evidence | Boundary |
| --- | --- | --- | --- |
| Arrow timestamps and exact text | The single-field reader covers Int64 seconds/millis/micros/nanos, preserving the optional timezone annotation including absent versus present-empty. The checked writer has a bounded local/UTC policy. Separate RFC 3339 and exact tick paths cover their own text domains. | Wire readback preserves unit, signed ticks, nulls, descriptor and batch boundaries through EOS. Text and tick proofs state representability and refusal conditions. [Stream reader](arrow-timestamp-stream.md) · [Writer](arrow-timestamp-stream-writer.md) · [Time and tick laws](columnar-timestamp.md) | A preserved timezone name supplies no zone resolution. ISO profiles, named-zone gap/fold handling and leap-second policy belong to their respective datetime interfaces. |
| Arrow and Parquet dates | Single-field IPC stream and indexed-file readers admit Date32 and whole-day Date64. The checked Date32 writer emits signed days, and selected Parquet DATE paths bind INT32 days and emit Date32. | Indexed span and ordered readback laws cover normalized descriptors and nullable dates. PyArrow controls include an indexed late non-whole-day Date64 refusal. [IPC file](arrow-date-file.md) · [Date32 stream writer](arrow-date32-writer.md) · [Selected Parquet DATE](parquet-date-to-ipc.md) | Non-whole-day Date64 is refused by the DATE value decoder. The cited writer uses Date32. Parquet encoding and codec admission belong to the selected DATE reader. |
| Parquet timestamps and codec combinations | Flat modern INT64 millis/micros/nanos, with UTC for adjusted ticks and local values for unadjusted ticks. Selected mixed V2 readers cover admitted uncompressed, Snappy, GZIP and Zstandard PLAIN/dictionary/fallback combinations and opt-in LZ4_RAW PLAIN and dictionaries with terminal PLAIN fallback. Opt-in LZ4_RAW covers nullable modern PLAIN V1/V2 Events, required modern PLAIN V1/V2 through IPC, and modern dictionaries with optional PLAIN fallback through IPC for nullable and required V1/V2. Ordered IPC ingress writes supported modern units as uncompressed PLAIN V1. | Indexed wire and exact IPC readback proofs cover the linked combinations. PyArrow and Thrift checks use original producer bytes and typed mutations. The datetime bridge also covers exact adjusted TIMESTAMP and DATE within its representability rules. [Mixed V2](parquet-timestamp-mixed-codec-v2-uncompressed.md) · [Mixed V2 with LZ4_RAW dictionaries](parquet-timestamp-mixed-codec-v2-lz4.md) · [Mixed V2 with LZ4_RAW PLAIN](parquet-timestamp-mixed-codec-v2-lz4-plain.md) · [Nullable LZ4_RAW](parquet-timestamp-lz4-raw.md) · [Required LZ4_RAW](parquet-timestamp-required-lz4-raw.md) · [Nullable V1 dictionaries](parquet-timestamp-lz4-dictionary.md) · [Required V1 dictionaries](parquet-timestamp-required-lz4-dictionary-v1.md) · [Nullable V2 dictionaries](parquet-timestamp-lz4-dictionary-v2.md) · [Required V2 dictionaries](parquet-timestamp-required-lz4-dictionary-v2.md) · [IPC ingress](arrow-timestamp-ordered-to-parquet.md) · [Datetime bridge](datetime-parquet-interop.md) | Codec-7 admission requires evidence for the selected leaf's repetition and modern annotation. Mixed V2 codec-7 admission covers PLAIN and dictionary-backed chunks through opt-in routes. Converted-only codec-7 annotations and compressed emission remain open. Unit conversion is conditional. Parquet has no seconds TIMESTAMP unit. |
| Basic operations and observation | `Scan.Projection` composes positional maps. `Scan.select` is stable and evaluates unknown as false. Arrow Events executes projected scans and retains the terminal outcome. The exact-EOS recursive Binary reader supports positional reorder, repetition and width zero, with explicit row counts. | `project_comp`, `scan_rechunk` and the projection-prefix laws cover their stated operations. Native projection fixtures and the indexed mixed-file proofs cover separate physical paths. [Scan laws](../../Silmaril/Semantics/Relational/Scan/Thms.lean) · [Events laws](../../Silmaril/Formats/Arrow/Events/Thms.lean) · [Prefix laws](../../Silmaril/Formats/Arrow/Events/Projection/Thms.lean) · [Recursive fixtures](arrow-recursive-binary-stream.md) | Event/row operations supply a baseline for bounded native take/filter/slice/concat. Physical offsets, validity and backend admission require their own checks. Positional repetition can be admitted as an observation while a particular sink rejects its field names. |
| Parquet ↔ Arrow | Checked ordered flat projections and independently bounded sinks. Canonical recursive Binary IPC ↔ Parquet Physical Tree bridges preserve visible cells and batch/group ordinals, including explicit empty groups and schema-only input. | The bridge laws bind source exhaustion and target readback, with source errors distinguished from target admission. The linked fixtures independently compare actual carriers and logical rows. [Flat projection](parquet-flat-projection.md) · [Physical Tree to IPC](parquet-recursive-physical-to-ipc.md) · [IPC to Physical Tree](arrow-recursive-binary-to-parquet.md) | Admission can differ by direction. Physical Tree ingress requires positive schema width, distinct sibling names and canonical LIST child names. The existing single-field BinaryView ingress flattens to one group despite the independent multi-group BYTE_ARRAY writer. [BinaryView ingress](binary-view-to-parquet.md) |
| Hive and row-group query pruning | Supplied ordered path/byte manifests support typed virtual fields, selected scans and heterogeneous Parquet-to-IPC export. Partition-constant pruning skips rejected file occurrences. The flat INT32 query can reuse checked row-group sources over a prepared immutable listing. | The prune/restrict laws state the EOF or successful decode premises for agreement with full scans. PyArrow fixtures cover ordering, repeats, typed constants and late failures. [Manifest inventory](hive-manifest-inventory.md) · [Ordered heterogeneous discovery laws](../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/Discovery/Thms.lean) · [Pruning laws](../../Silmaril/Formats/Hive/Manifest/Pruning/Thms.lean) · [Native restriction laws](../../Silmaril/Formats/Hive/WritePlan/FlatInt32/RowGroups/Events/Pruning/Thms.lean) · [Heterogeneous IPC](hive-heterogeneous-parquet-ipc.md) | Discovery starts from a supplied listing. Partition predicates do not validate skipped files. Prepared flat INT32 file skips check explicit logical rejection and cached full-reader EOF for the captured bytes. Uncertified occurrences stay on the ordinary reader path. [Prepared query](parquet-flat-arrow.md#prepared-hive-query) |
| Typed CSV and named Lean tables | RFC 4180 ASCII and configurable UTF-8 codecs. The bounded mixed IPC named bridge and CSV-to-Arrow entrypoint accept the selected separator, doubled quote byte and LF/CRLF framing. The typed profile carries an explicit ordered schema and tags `N` for null and `T` followed by the present payload. Selected IPC, Parquet and named Lean database bridges cover Int32, text, dates, declared timestamp ticks and canonical hex octets in different combinations. | Lexical and typed inversion, row equivalence after flattening, and atomic insertion into a vacant name are proved on their own domains. CPython, PyArrow and Thrift check selected native routes. [Typed CSV](typed-utf8-csv.md) · [Named closure](../../Silmaril/Formats/Csv/Typed/Utf8/MixedIpc/NamedTable/Thms.lean) · [Mixed timestamp](arrow-mixed-timestamp-csv.md) · [Opaque Parquet to hex CSV](parquet-byte-array-to-ipc.md#typed-hex-csv-interchange) · [Hex CSV to Parquet](../../Silmaril/Formats/Parquet/Plain/ByteArray/FromCsv/Thms.lean) | The mixed bridge defaults to comma/CRLF. Other conversion routes retain their documented profiles. The codecs refuse unrepresentable controls. Schema order, null versus empty and duplicate-name admission depend on the declared profile. CSV row equivalence permits changed batch boundaries. |
| SQLite | File/record decoding, selected B-tree and SQL read paths, and a typed catalog model provide SQLite-specific foundations. | The catalog and storage contracts cover resolved names, storage classes and the selected read profile. The file oracle uses pinned SQLite 3.54.1 databases. [Catalog](sqlite-relational-d2.md) · [Executor laws](../../Silmaril/Semantics/SQLite/Relational/Executor/Catalog/Thms.lean) · [File/record oracle](sqlite-file-format.md) | A checked SQLite ↔ Arrow/Parquet or configurable CSV/TSV connection is **pending**. The packed Lean database bridges have their own representation and guarantees. |

## Priorities and closure conditions

The order below favors small executable boundaries with a reference observation
and an independent comparison. The compression branch can advance separately
from the pending connections.

1. **Partial — signed row-group pruning.** The flat INT32 query covers
   equality and strict comparisons with a premise on bound containment
   and successful skipped reads. The combined Hive profile covers flat
   INT32 physical and virtual cells.
   Open work includes an executable source validation or certification
   path and predicate-driven page pruning. Other ordered scalars,
   float/NaN rules and Bloom filters need their own profiles.
   [Flat Arrow query](parquet-flat-arrow.md#row-group-pruning)
2. **Active, pending on main — Arrow IPC BUFFER/ZSTD.** Keep [#5661](https://github.com/hiloopai/silmaril-lean/pull/5661)
   at the standalone batch boundary. After it lands, reuse its checked
   descriptor/expansion result for an exact-EOS stream profile, including mixed
   compressed and uncompressed-sentinel buffers, aggregate limits and a late
   error. Typed LZ4 streams compose checked frame buffers with dictionary lookup and retain the first failed frame.
3. **Pending — configurable CSV/TSV.** Add an opt-in explicit comma or tab
   dialect with delimiter, quote, line-ending and header rules. Retain typed
   null/present tags and explicit schema. Prove lexical and typed inverses on
   representable inputs, then connect one existing ordered Arrow or Parquet
   profile. Use CPython with the same dialect and test empty tables, embedded
   delimiters/newlines, null-token collisions and malformed records.
4. **Partial — basic Arrow operations.** The bounded nullable Int32/Utf8
   row filter keeps only true rows, proves stable Scan agreement and preserves
   each batch ordinal. The IPC adapter rebuilds flat buffers with the checked
   stream writer, with actual output compared against PyArrow.
   [Row filter laws and fixtures](arrow-row-filter.md)
   The contiguous row slice preserves batch ordinals and terminal outcomes,
   proves agreement with the ordered abstract table, and has a bounded flat
   V5 IPC adapter checked with PyArrow. [Row slice laws and fixtures](arrow-row-slice.md)
   Take, concat and additional layouts remain open.
5. **Partial — Parquet timestamp and encoding coverage.** Required modern
   INT64 TIMESTAMP PLAIN V1/V2 with LZ4_RAW reads original groups through
   Events and IPC with required-leaf evidence. The fixture oracle covers
   signed endpoints, all three units, both epoch interpretations and typed
   V1/V2 refusals. Nullable and required V1/V2 LZ4_RAW dictionary routes admit
   RLE_DICTIONARY data and terminal PLAIN fallback. The required routes check
   zero level widths and cumulative expanded reference budgets. V2 uses exact
   flag-selected value extents and explicitly checks the required leaf’s empty
   level spans, zero nulls and row/value equality. Compressed writing and legacy
   LZ4 remain open.
   [Required LZ4_RAW](parquet-timestamp-required-lz4-raw.md) ·
   [Nullable V1 dictionaries](parquet-timestamp-lz4-dictionary.md) ·
   [Required V1 dictionaries](parquet-timestamp-required-lz4-dictionary-v1.md) ·
   [Nullable V2 dictionaries](parquet-timestamp-lz4-dictionary-v2.md) ·
   [Required V2 dictionaries](parquet-timestamp-required-lz4-dictionary-v2.md) ·
   [Mixed V2 with LZ4_RAW dictionaries](parquet-timestamp-mixed-codec-v2-lz4.md) ·
   [Mixed V2 with LZ4_RAW PLAIN](parquet-timestamp-mixed-codec-v2-lz4-plain.md)
6. **Pending — SQLite connection.** Start from one read-only SQLite table
   with an explicit projection, row order and admitted NULL/INTEGER/TEXT/BLOB
   mapping. Specify integer widths, UTF-8 and BLOB handling and typed refusal
   for the excluded affinities or values. Prove agreement with the SQLite
   catalog/row observation and compare pinned SQLite and PyArrow. Add import
   only with a named transaction/atomicity and constraint contract.
7. **Later — additional standard profiles.** The [single-ID dictionary
   stream](arrow-ipc-dictionary-stream.md) covers signed Int32 indices and Utf8
   with [opt-in delta append](arrow-ipc-dictionary-delta-stream.md) and
   [replacement](arrow-ipc-dictionary-replacement-stream.md). The [indexed
   dictionary file](arrow-ipc-dictionary-file.md) applies opt-in deltas in
   footer order. Track wider dictionary profiles separately. Prioritize a
   Parquet logical type or encoded-page extension with a compatible native sink.
   Track wider nested types, legacy interoperability, encryption, and Arrow C
   interfaces as separate profiles.

For each new claim record the admitted wire/profile, limits, exact
consumption, theorem scope and reproducible fixture commands. Prove reader
soundness and bounded admission where applicable, plus writer validity and
readback at the specified observation. Name intentional erasures such as
batch flattening. Keep complete-carrier outcomes distinct from prefix events.
[Contribution rules](../../AGENTS.md) · [Axiom policy](../../policy.toml)

## Fixture and build evidence

Pin corpus sources and selected bytes in a fixture manifest. Record the
fixture path or generation command, SHA-256, license, producer version,
options, expected observation and applicable profile. Check independent
writer → Silmaril reader and Silmaril writer → independent reader where a
writer is claimed. Compare ordered rows, nulls, typed metadata and exact
timestamp ticks. Use a pinned PyArrow 26.0.1 build and an independent Parquet
implementation such as parquet-java 1.16.0 or DuckDB 2.0.1
(`8d78114e90a53823803660bf821f6073ac87da8c`).
[Arrow release](https://github.com/apache/arrow/releases/tag/apache-arrow-26.0.1) ·
[parquet-java pin](https://github.com/apache/parquet-java/tree/402c3810c372d29603e181771acebfecc71bef61) ·
[DuckDB pin](https://github.com/duckdb/duckdb/tree/8d78114e90a53823803660bf821f6073ac87da8c)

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

When implementation lands, build the touched theorem roots and runtime
targets with `lake build --wfail`. Execute the fixture checks separately,
including small kernel-checked vectors and the native interoperability
suite. Register the targets and fixtures for `make check` and verify that
CI selects them on implementation and fixture-only changes. Run unscoped
`make check` on the integrated main baseline. Record the checked commit,
profile, toolchain, targets and results with the claims they support.
[Development setup](../development.md) · [Build targets](../../Makefile) ·
[CI path filters](../../.github/paths-filter.yml)

[arrow-corpus]: https://github.com/apache/arrow-testing/tree/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration
[arrow-file]: https://github.com/apache/arrow-testing/blob/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration/1.0.0-littleendian/generated_primitive.arrow_file
[arrow-stream]: https://github.com/apache/arrow-testing/blob/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration/1.0.0-littleendian/generated_primitive.stream
[arrow-json]: https://github.com/apache/arrow-testing/blob/5a26d35785ff8761e56d79eebff971f6f737e18c/data/arrow-ipc-stream/integration/1.0.0-littleendian/generated_primitive.json.gz
[parquet-corpus]: https://github.com/apache/parquet-testing/tree/0e00127a431f83388d38eebb22cf644d06e86a15/data
[parquet-plain]: https://github.com/apache/parquet-testing/blob/0e00127a431f83388d38eebb22cf644d06e86a15/data/alltypes_plain.parquet

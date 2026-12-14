# Initial Parquet 2.14.0 normative coverage inventory

This initial inventory is pinned to `apache-parquet-format-2.14.0` at commit
`04d56f291ff963e98bc37ab8100e2fc133ff583c`. It records the clause families
that must be discharged before the whole-file relation can claim broader
coverage. A listed family is not admitted by this document.

| Family | Required evidence | Current state |
| --- | --- | --- |
| File envelope and footer | `PAR1`/trailer, footer length, compact-Thrift metadata, bounds, and version policy | [`WholeFile.Ordered.V2Int32.File`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Defs.lean) composes plaintext framing, exact Compact footer bytes, flat INT32 validation and independent V2 PLAIN chunks at every leaf and group. [`Snapshot.check_flat_typed_wire`](../../../Silmaril/Formats/Parquet/Snapshot/Footer/Wire/Thms.lean) admits the corresponding mixed INT32/BYTE_ARRAY footer from exact Compact bytes and strict schema, count and interval invariants. |
| Schema tree | Ordered root and leaves, duplicate names, physical types, repetition, converted/logical annotations | Flat leaves are covered by existing bindings. Nested paths and logical annotations remain separate clauses. |
| Row groups and chunks | Every referenced row group and column chunk, source offsets, compressed/uncompressed sizes, and row counts | `WholeFile.Ordered` checks every footer row group and every leaf chunk, in footer order, for files whose leaves are all flat uncompressed PLAIN INT32 or BYTE_ARRAY (any number, any order). `readFile_valid` proves its reader sound. Other physical types and codecs are rejected there. [`V2Plain.File.read_columns`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Thms.lean) proves per-column admission for independent flat codec-0 V2 witnesses under the chunk and CRC conditions below. |
| Page framing | Page headers, V1/V2 body sizes, dictionary pages, CRC policy, and page ordering | Existing page modules cover selected profiles. Whole-file aggregation is pending outside the fixed profile. |
| Encodings | PLAIN, dictionary, RLE/bit-packed levels, DELTA_BINARY_PACKED, DELTA_LENGTH_BYTE_ARRAY, DELTA_BYTE_ARRAY, and BYTE_STREAM_SPLIT | PLAIN and selected delta/dictionary profiles are supported independently. `BIT_PACKED` is legacy and unsupported in the current whole-file profile. Cross-product completeness is pending. |
| Compression | UNCOMPRESSED, SNAPPY, GZIP, LZ4_RAW, ZSTD, Brotli, legacy LZ4, and LZO codec IDs and framing | UNCOMPRESSED and selected modern codec readers are supported by separate profiles. LZO is explicitly unsupported here. `WholeFile.Ordered.V2Int32.valid` allows independent chunk witnesses for codecs 0, 2 and 5 (Hadoop-framed legacy LZ4). Its projected conversion theorem requires codec 0 for every selected chunk. `WholeFile.Ordered.Codec` admits whole files of flat PLAIN INT32/BYTE_ARRAY leaves whose chunks independently use UNCOMPRESSED or raw SNAPPY. Each chunk is bound to its footer codec, and the reader is proved sound (`readFile_valid`). `WholeFile.Ordered.Zstd` extends that point with per-chunk ZSTD for both kinds. It reuses the proved codec-6 page support, its reader is proved sound, and the UNCOMPRESSED/SNAPPY point is proved included. `WholeFile.Ordered.Lz4Raw` further adds per-chunk LZ4_RAW for both kinds through the common column walk and PLAIN callback, with each LZ4_RAW page bound to the specified page-body relation; its reader is proved sound and the ZSTD point is included. `WholeFile.Ordered.Gzip` further adds per-chunk GZIP for both kinds through the common column walk and PLAIN callback, with each GZIP page bound to the RFC 1952 page-body relation. Its reader decodes one member per page and is proved sound, and the LZ4_RAW point is included. Joins with Brotli, LZO and legacy LZ4 remain pending; those chunks are rejected. [`PageBody`](parquet-page-body.md) specifies UNCOMPRESSED, GZIP (the RFC 1952 `ContainerSpec.GzipFile`), raw SNAPPY, single-frame dictionary-free ZSTD, LZ4_RAW and legacy LZ4 (the single-chunk Hadoop-framed profile [`Lz4Hadoop.Frames`](parquet-lz4-hadoop.md), no raw fallback) V1/V2 page bodies independently of decoders. The readers are proved sound for these and exact for UNCOMPRESSED and LZ4_RAW. Every Snappy chunk of an `Ordered.Codec` derivation and every ZSTD chunk of an `Ordered.Zstd` derivation is bound to it page by page. Multi-frame, skippable-frame or dictionary ZSTD remain open; GZIP pages are bound to it in the `Ordered.Gzip` point. |
| Repetition and definition | Required, optional, repeated leaves, level cardinality, and row reconstruction, including LIST and MAP conventions | For flat codec-0 V2 PLAIN BYTE_ARRAY, [`decodeByteArray_iff` and `columnWire`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/ByteArray/Thms.lean) connect independent required or optional level and value bytes to the actual callback and the ordered column relation. Nested LIST and MAP reconstruction is pending. |
| Logical types | DATE, TIME, TIMESTAMP, DECIMAL, UUID, JSON, BSON, interval, and modern logical-type IDs with physical constraints | Several typed profiles exist. Legacy converted annotations and modern IDs are tracked separately. They are not yet one arbitrary heterogeneous carrier. |
| Optional sections | Column indexes, offset indexes, bloom filters, encryption metadata, page checksums, and key/value metadata | Optional sections are handled only by the modules that explicitly admit them. |
| Encryption and external dependencies | Key material, AAD, external resources, and environment-indexed interpretation | Byte-only validity excludes these until an explicit environment-indexed relation is added. |
| Observation | Ordered schema, names, nullability, rows, and physical provenance | [`V2Int32.valid_lawful` and `File.convert_project`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Thms.lean) prove a unique full INT32 table at fixed snapshot and framing limits and exact IPC readback of nonempty ordered projections. Selected chunks require codec 0 and the source and output bounds. [`V2Plain.valid_lawful`, `valid_ordered` and `File.project`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Thms.lean) give a unique full codec-0 mixed table at fixed snapshot and framing limits, include it in the existing ordered relation and recover each concatenated column from its rows. Physical evidence and group boundaries remain in the witnesses. |

The [independent INT32 profile](parquet-whole-file-relation.md#independent-whole-file-int32-table)
covers the full file. For BYTE_ARRAY, the [page witness](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/ByteArray/Defs.lean)
splits the codec-0 body at the declared definition length. The mask
accounts for all rows and nulls. Only present slots contribute a
four-byte little-endian length and that many opaque bytes. The
[regression](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/ByteArray/Examples.lean)
distinguishes a null from a present empty value. The latter consumes
four zero bytes. A nonempty remainder inside an otherwise admitted
body produces the PLAIN trailing-bytes error.

Both page sizes and the slot count must fit their signed 32-bit and
configured limits. Each value length must be below `2^31` and at most
`maxValueBytes`. The page cap includes the definition bytes and every
length word. With matching chunk metadata, byte-bound frames and the
group count, `columnWire` supplies the BYTE_ARRAY premise of
`WholeFile.Ordered`. It does not establish column policy admission.

The [mixed file witness](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Defs.lean)
covers every column of every group. Physical tags 1 and 6 determine the
interpretation at each path. The schema has a single root and distinct
required or optional leaves. Strict validation checks each chunk's
interval bounds and compares ordered path/type pairs. The page witnesses
add codec 0, exact slot counts and byte-bound V2 PLAIN frames. These
conditions suffice for a derivation of `WholeFile.Ordered.valid`.
The [mixed-file regression](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Examples.lean)
witnesses both pages and all 88 footer bytes. The table keeps null
and present empty bytes distinct. A wrong chunk type at the same name
and ordinal fails validation.

At fixed snapshot and page-framing limits, `V2Plain.valid_lawful`
proves that any two independent mixed witnesses for the same bytes
denote the same ordered schema and rows. Other caps may differ.
The [shared footer law](../../../Silmaril/Formats/Parquet/Footer/Wire/Thms.lean)
identifies the span and metadata without comparing snapshot caches.
Schema position determines the chunk, its frames and the slots of each
page. The result applies to the independent mixed profile. Inclusion
in `WholeFile.Ordered.valid` is one-way.

[`ByteArray.readColumnFor_complete`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Column/Thms.lean)
shares both frame walks with INT32. Signed header widths, page counts,
null counts and required presence follow from the wire and slot witnesses.
[`File.read_columns`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Thms.lean)
derives the strict snapshot, name binding at each footer ordinal and
the exact ordered `Bound.read` result for any group at that ordinal.
The chunk must advertise PLAIN, list only PLAIN/RLE, have no dictionary
or index page offset and carry no page CRC. The group row count and both
chunk sizes must fit the configured limits. Page and value caps already
hold in the file witness. Strict interval bounds then identify the span
at the data page offset. In `mixed_read_columns` the 154-byte file
yields `[5, null]` and `[null, present empty bytes]` with a zero
value-byte cap.

Pairwise disjointness of chunk intervals within and across groups
is a separate property. Mixed `Ordered.readFile` admission still needs
the file-byte cap, traversal of all bindings and aligned groups, and
agreement of the resulting table with `File.denote`. Mixed IPC
emission and readback, compressed selected columns, logical UTF-8,
nested schemas and general Parquet completeness remain outside this proof.

Pinned references: [Parquet file and pages](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md), [Thrift IDL](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift), [Encodings](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md), and [Logical types](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md).

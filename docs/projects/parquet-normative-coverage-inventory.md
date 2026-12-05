# Initial Parquet 2.14.0 normative coverage inventory

This initial inventory is pinned to `apache-parquet-format-2.14.0` at commit
`04d56f291ff963e98bc37ab8100e2fc133ff583c`. It records the clause families
that must be discharged before the whole-file relation can claim broader
coverage. A listed family is not admitted by this document.

| Family | Required evidence | Current state |
| --- | --- | --- |
| File envelope and footer | `PAR1`/trailer, footer length, compact-Thrift metadata, bounds, and version policy | Existing `Snapshot` and footer readers cover bounded slices. Whole-file composition is pending. |
| Schema tree | Ordered root and leaves, duplicate names, physical types, repetition, converted/logical annotations | Flat leaves are covered by existing bindings. Nested paths and logical annotations remain separate clauses. |
| Row groups and chunks | Every referenced row group and column chunk, source offsets, compressed/uncompressed sizes, and row counts | The fixed two-leaf PLAIN profile checks all selected groups. Arbitrary ordered leaves are pending. |
| Page framing | Page headers, V1/V2 body sizes, dictionary pages, CRC policy, and page ordering | Existing page modules cover selected profiles. Whole-file aggregation is pending outside the fixed profile. |
| Encodings | PLAIN, dictionary, RLE/bit-packed levels, DELTA_BINARY_PACKED, DELTA_LENGTH_BYTE_ARRAY, DELTA_BYTE_ARRAY, and BYTE_STREAM_SPLIT | PLAIN and selected delta/dictionary profiles are supported independently. `BIT_PACKED` is legacy and unsupported in the current whole-file profile. Cross-product completeness is pending. |
| Compression | UNCOMPRESSED, SNAPPY, GZIP, LZ4_RAW, ZSTD, Brotli, legacy LZ4, and LZO codec IDs and framing | UNCOMPRESSED and selected modern codec readers are supported by separate profiles. Legacy LZ4 and LZO are explicitly unsupported here. Mixed-codec whole-file joins remain pending. |
| Repetition and definition | Required, optional, repeated leaves, level cardinality, and row reconstruction, including LIST and MAP conventions | Flat required/optional leaves are supported in selected readers. Nested LIST and MAP reconstruction is pending. |
| Logical types | DATE, TIME, TIMESTAMP, DECIMAL, UUID, JSON, BSON, interval, and modern logical-type IDs with physical constraints | Several typed profiles exist. Legacy converted annotations and modern IDs are tracked separately. They are not yet one arbitrary heterogeneous carrier. |
| Optional sections | Column indexes, offset indexes, bloom filters, encryption metadata, page checksums, and key/value metadata | Optional sections are handled only by the modules that explicitly admit them. |
| Encryption and external dependencies | Key material, AAD, external resources, and environment-indexed interpretation | Byte-only validity excludes these until an explicit environment-indexed relation is added. |
| Observation | Ordered schema, names, nullability, rows, and physical provenance | The shared relation preserves ordered table observations. Physical evidence remains in derivation witnesses. |

The next compositional slice should generalize the flat carrier over an ordered
schema of heterogeneous leaf interpretations. It should fold successful leaf
decoders over the source schema and preserve row and schema order, rather than
enumerating two-column permutations. Codec, encoding, nested-level, logical,
and optional-section restrictions should enter through witnessed feature sets.

Pinned references: [Parquet file and pages](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md), [Thrift IDL](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift), [Encodings](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md), and [Logical types](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md).

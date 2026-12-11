# Ordered SQLite results through mixed Parquet files

Import `Silmaril.Formats.Sqlite.ResultInterop.Parquet.Defs` for `encode`
and `decode`. Both use the [ordered SQLite result descriptor][sqlite-result].
It specifies two exact projected names, each field's nullability, and the
physical order. The output of `decode` includes the corresponding typed table
and the original SQLite storage values in result order.

| SQLite storage | Parquet physical value |
| --- | --- |
| INTEGER in −2³¹ through 2³¹ − 1 | INT32 |
| BLOB, including empty BLOB and arbitrary octets | BYTE_ARRAY |
| NULL in a nullable position | An absent slot under the leaf's definition levels |

`encode` writes one complete Parquet file with one uncompressed PLAIN V1
page per leaf and one row group. Even a zero-row result writes an explicit
empty group. Both field orders place the schema entries and chunks in the
requested order. `decode` uses the strict flat uncompressed PLAIN V1/V2 reader.
It binds both exact names, physical types and required or optional layouts,
checks that the entire leaf list is in the supplied order, and exhausts every
footer ordinal. It flattens row-group boundaries while retaining the cell
order, row order, and multiplicity. BYTE_ARRAY is interpreted as opaque octets.
[Mixed writer][writer] · [Whole-file reader][reader]

`WriteLimits` supplies separate page budgets and a common file and readback
policy. The encoder checks the result row cap before converting cells. The
writer measures the pages and bounds the file and footer before emitting
page bodies. Its certification uses the same file, footer, group, page and
value limits used by the returned decoder. The decoder checks file bytes and
the admitted footer row count before walking groups. Both report errors
without returning a partial observation.

Export refuses the wrong row width, actual storage class, out-of-range INTEGER,
and required NULL with an indexed SQLite result error. The writer rejects
empty or duplicate names and reports its original budget and layout errors.
Import refuses the wrong name, physical type, nullable layout, extra leaf or
field order. The underlying reader reports malformed framing, unsupported
page/level, compression or encoding profiles, and exceeded file, row, chunk,
page or value budgets. Group read failures retain the footer ordinal and
nested cause. The bridge operates on materialized results after SQL evaluation.
SQL ordering guarantees, affinity coercions and SQLite file writes are outside
its contract.

`decode_encode` reads the actual emitted bytes under the writer's readback
policy and recovers the exact ordered typed table and SQLite storage rows.
`decode_toTable` converts the recovered SQLite rows back to exactly the decoded
table. `decode_reencode` recovers the same ordered observation after a successful
export under another writer policy. [Theorems][theorems]

The [oracle][oracle] verifies both directions using [SQLite 3.46.1][sqlite],
[CPython 3.13.5][cpython] and [PyArrow 26.0.1][pyarrow]. SQLite provides the
ordered values, including duplicate rows, signed Int32 endpoints, NULL, empty
BLOB, and octets that are invalid UTF-8. PyArrow creates pinned V1 INT32-first
and V2 BYTE_ARRAY-first files with group sizes `[3, 3]` and `[2, 2, 2]`, and a
pinned extra-leaf refusal. Lean reads the two valid files into exact typed and
SQLite observations. PyArrow independently reads the files re-emitted from
those SQLite observations and checks their physical columns, nullable schema,
and rows. All producer digests are in the oracle.

```sh
roots='+Silmaril.Formats.Sqlite.ResultInterop.Parquet.Checks sqlite-result-parquet-regression'
make check CHECK_TARGETS="$roots"
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Formats.Sqlite.ResultInterop.Parquet \
  lake env lean tools/compiler-explorer/Replay.lean
SILMARIL_REPLAY_MODULE=Silmaril.Formats.Sqlite.ResultInterop.Parquet.Thms \
  lake env lean tools/compiler-explorer/Replay.lean
python3.13 -I tests/formats/sqlite-result-parquet/oracle.py
```

[sqlite-result]: sqlite-ordered-result-interop.md
[writer]: parquet-mixed-v1-multi-writer.md
[reader]: parquet-int32-byte-array-file.md
[theorems]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Parquet/Thms.lean
[oracle]: ../../../tests/formats/sqlite-result-parquet/oracle.py
[sqlite]: https://github.com/sqlite/sqlite/tree/f3d536d37825302e31ed0eddd811c689f38f85a3
[cpython]: https://github.com/python/cpython/tree/6cb20a219a860eaf687b2d968b41c480c7461909
[pyarrow]: https://github.com/apache/arrow/tree/dff77c5d4dced6be5209a6299b7cebe6131125e3

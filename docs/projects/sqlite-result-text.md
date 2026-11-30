# Ordered SQLite Int32 and UTF-8 TEXT results

`Silmaril.Formats.Sqlite.ResultInterop.Utf8` converts an already materialized
SQLite result with two projected columns into generic ordered Scan rows and
mixed Arrow events. The descriptor supplies names, nullability and either
Int32-first or TEXT-first order. The Arrow fields use primitive `Int32` and
`Utf8`. Each successful observation retains field order, row order, repeated
rows and the distinction between NULL and a present empty string.
[Definitions][defs] · [Theorems][thms]

| SQLite storage | Supported typed value |
| --- | --- |
| INTEGER in −2³¹ through 2³¹ − 1 | Signed Int32 |
| TEXT tagged UTF-8 with a well-formed complete payload | UTF-8 string with exact bytes, including embedded NUL |
| NULL in a nullable position | An absent slot |

Admission checks actual storage classes, width, signed narrowing and the
projected nullable flags. UTF-16 tags and malformed UTF-8 return distinct
indexed errors. Text bytes are neither terminated at NUL nor normalized.
The Arrow import verifies the exact ordered labels, primitive kinds and
nullability, validates the cells, and requires EOS. An open, read or close
failure or early close cannot produce a successful result. All admitted
batches flatten in order. Export produces one aligned batch, including when
there are zero rows. The bridge operates after SQL evaluation. SQL ordering
guarantees, affinity coercion and SQLite file writes are outside its contract.

`toTable_ok_iff` proves the exact inverse on success. `collect_toArrow` and
`fromArrow_toArrow` recover the typed observation and the original storage
rows. `fromArrow_observation` proves that the recovered SQLite rows re-encode
to the complete typed observation of any admitted event stream. The same
profile also round-trips through [annotated Parquet files][parquet].

## Bounded CSV and TSV

`Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv` uses the existing validated
UTF-8 dialects and bounded typed decoder. The default is comma-separated,
double-quoted output with CRLF. The typed fields use canonical signed decimal
or the original UTF-8 bytes after `T`, with `N` for NULL. Present empty text is
`T`. The byte cap includes the header and delimiters. The row cap counts data
rows and is enforced before export conversion and during import. Both caps
are inclusive.

The [CSV wire alphabet][csv-wire] restricts the transport subset. A NUL in a
header or a present TEXT field gives `unrepresentableWire` on export or
`malformedWire` on import. Quoting preserves CR and LF. A tab is representable
when tab is the selected separator, and is quoted. These refusals leave the
full supported TEXT payload available through Scan rows and Arrow events.
`decode_encode` proves exact readback of successful CSV or TSV exports under
the same limits and dialect. [CSV theorem][csv-thm]

## Independent replay

The [oracle][oracle] uses [SQLite 3.46.1][sqlite], [CPython 3.13.5][cpython],
and [PyArrow 26.0.1][pyarrow]. The SQLite query compares each TEXT value and
its complete `CAST(... AS BLOB)` payload, including `E9 9B AA 00 F0 9F 99 82`,
and checks a malformed TEXT control. PyArrow generates pinned Int32-first and
TEXT-first IPC streams with batch sizes `[2, 0, 5]`. They contain multibyte and
combining Unicode, embedded NUL, empty text, NULL, and duplicate rows. Native
Lean reads them through the existing Arrow event reader and checks the exact
SQLite result. The separately pinned CPython TSV exercises an apostrophe quote
and LF framing on the representable rows. Native regressions cover the CSV and
TSV refusal for the embedded NUL row.

```sh
roots='+Silmaril.Formats.Sqlite.ResultInterop.Utf8.Checks sqlite-result-text-regression'
make check CHECK_TARGETS="$roots"
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Table \
  lake env lean tools/compiler-explorer/Replay.lean
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv \
  lake env lean tools/compiler-explorer/Replay.lean
python3.13 -I tests/formats/sqlite-result-text/oracle.py
```

[defs]: ../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Defs.lean
[thms]: ../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Thms.lean
[csv-wire]: utf8-csv.md
[csv-thm]: ../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Csv/Thms.lean
[oracle]: ../../tests/formats/sqlite-result-text/oracle.py
[sqlite]: https://github.com/sqlite/sqlite/tree/f3d536d37825302e31ed0eddd811c689f38f85a3
[cpython]: https://github.com/python/cpython/tree/6cb20a219a860eaf687b2d968b41c480c7461909
[pyarrow]: https://github.com/apache/arrow/tree/dff77c5d4dced6be5209a6299b7cebe6131125e3
[parquet]: sqlite-result-text-parquet.md

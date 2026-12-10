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

## Checked table projection to TSV

`Utf8.Csv.Projection.encode` takes the same resolved INTEGER/TEXT selection
and checked D2 SQLite snapshot as the [Parquet projection][projection].
It uses the selected normalized names and enforced nullability, and
observes the stored rows in the order of the supplied snapshot. Either
column order is supported. The adapter uses the stock `Dialect.tsv`
profile with a tab separator, doubled double quotes and CRLF records.
The first row is the ordered header. `N` denotes NULL, `T` denotes
present empty TEXT, and literal `N` and `T` are encoded as `TN` and `TT`.
Unicode is preserved without normalization, and present signed Int32
values use canonical decimal after the `T` tag. Quoted fields preserve
tabs, quotes and newlines.

The inclusive defaults are 1,048,576 data rows and 128 MiB of wire bytes.
`Csv.Projection.encodePreflight` checks the row cap before allocating
the ordered projection and checks the exact wire byte cap before calling
the stock typed writer. `Csv.Projection.measure` takes the row cap and
returns the complete canonical size, including a header-only file for
zero data rows. Measurement scans original UTF-8 string bytes and counts
the inserted tags, decimal digits and sign, doubled quotes, field
enclosures, tabs and CRLFs, including the final CRLF. Every field uses
quotes in this profile.

Projection and SQLite storage-class, UTF-8 and nullability validation can
already materialize projected lists, the typed table and decoded strings.
The byte cap covers the serialized wire. It is distinct from the size of
the source snapshot and those intermediate values. Counting uses byte
indices and numeric widths without constructing serialized fields. To
report the exact size on byte-budget refusal, counting can scan all the
projected TEXT bytes even when the limit is small.
`measure_of_encode` proves the count equals the length of successful
canonical output. `encodePreflight_byteLimit` identifies the guard that
returns the exact over-limit error before the writer call.
`encodePreflight_eq_encode` preserves the original API's bytes and errors.
The original `encode` applies its wire cap after rendering. For readback, use
`Utf8.Csv.decode limits selection.descriptor wire .tsv`. The descriptor
supplies the field types and nullability, and the decoder checks the
ordered header. `Csv.Projection.encodePreflight_readback` recovers the exact
typed table and selected SQLite rows from every successful preflight export.
`Parquet.Projection.observe_eq` identifies those rows as a map over the
original checked row list. [Readback law][tsv-thm] · [Projection law][projection-thm]

Embedded NUL survives the checked SQLite observation and is refused at
TSV export as `wire unrepresentableWire`. An input TSV containing NUL
gives `wire malformedWire`. These are the existing lexical refusals.
Wrong storage class, malformed UTF-8, Int32 narrowing and limit failures
keep their respective error tags. The adapter consumes a supplied ordered
snapshot and performs no SQL evaluation.

The checked projection oracle reuses the pinned SQLite
`SELECT payload, n FROM fixture ORDER BY seq` with scrambled insert order.
CPython 3.13.5 (SQLite 3.46.1) writes and reads the stock TSV dialect and
compares the header, signed endpoints, NULL, empty and literal marker
values, duplicate rows, exact Unicode and quoting with Lean. Lean reads
CPython's wire, verifies the preflight count and one-under refusal against
its length, and emits byte-identical TSV at that exact cap. The native
regression also checks a header-only file with multibyte text and quoting.
The NUL control uses the
original SQLite query's complete NUL-bearing TEXT and is refused on both
export and import. The TSV oracle reuses the original Parquet oracle's NUL-bearing query data.
[TSV oracle and fixture hashes][projection-oracle] · [Parquet oracle][projection-parquet-oracle]

Run the oracles in the pinned CPython environment with the
[hash-pinned PyArrow wheel](../../../tests/formats/columnar-timestamp-wire/requirements.txt).

```sh
lake build --wfail +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Checks sqlite-projection-parquet-regression
.lake/build/bin/sqlite-projection-parquet-regression
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Thms
python3.13 -I scripts/sqlite-projection-tsv-oracle/check.py
python3.13 -I tests/formats/sqlite-projection-parquet/oracle.py
```

### Shared preflight for stock comma CSV

`Csv.Projection.encodePreflightWith .csv` uses the same checked
INTEGER/TEXT selection, ordered projection and typed cell codecs with
the stock comma delimiter. Both stock choices use doubled double
quotes, CRLF after every record, and the same `N` and `T` tags.
`measureWith` shares one byte-counting traversal for both choices.
The traversal uses each stock dialect's alphabet. A tab gives
`unrepresentableWire` in comma CSV and is admitted inside stock TSV.
NUL gives `unrepresentableWire` in both.

The row cap precedes the projection. Projection and typed validation
can already allocate projected lists, the typed table and decoded
strings. The byte cap applies to the complete serialized output and is
checked after counting those original values, before creating wire
fields or serializing the output. Counting retains the stock error
order. Source conversion errors precede wire checks, and a later
typed print error takes precedence over an earlier lexical refusal.
Wire errors precede the byte cap.

`measureTableWith_eq` proves the same typed and lexical error payloads
and exact byte count as the stock writer. `encodePreflightWith_eq_encodeWith`
extends that equality to the checked projection. `encodePreflightWith_atSize`
and `encodePreflightWith_byteLimit` give exact-cap admission and
over-cap refusal with the measured extent. `encodePreflightWith_readback`
recovers the ordered projection with the supplied descriptor. These
laws apply to the stock comma and tab choices.
[Definitions][tsv-defs] · [Readback and preflight laws][tsv-thm]

Pinned CPython 3.13.5 and SQLite 3.46.1 run the ordered SQLite query and
write and parse the stock CSV. Lean measures and emits the same
150-byte carrier at its exact cap. The fixtures cover signed Int32
endpoints, NULL, empty text, literal tags, duplicate rows, UTF-8, comma,
doubled quotes and embedded CRLF. The independent NUL-bearing SQLite
query supplies the refusal control. Native controls also cover a
header-only CSV and error precedence after a later out-of-range value.
[CSV oracle and fixture hashes](../../../scripts/sqlite-projection-csv-oracle/check.py)

```sh
lake build --wfail +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Checks sqlite-projection-parquet-regression
.lake/build/bin/sqlite-projection-parquet-regression
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Thms
python3.13 -I scripts/sqlite-projection-csv-oracle/check.py
python3.13 -I scripts/sqlite-projection-tsv-oracle/check.py
```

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

[defs]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Defs.lean
[thms]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Thms.lean
[csv-wire]: utf8-csv.md
[csv-thm]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Csv/Thms.lean
[oracle]: ../../../tests/formats/sqlite-result-text/oracle.py
[sqlite]: https://github.com/sqlite/sqlite/tree/f3d536d37825302e31ed0eddd811c689f38f85a3
[cpython]: https://github.com/python/cpython/tree/6cb20a219a860eaf687b2d968b41c480c7461909
[pyarrow]: https://github.com/apache/arrow/tree/dff77c5d4dced6be5209a6299b7cebe6131125e3
[parquet]: sqlite-result-text-parquet.md
[projection]: sqlite-projection-parquet.md
[projection-thm]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Parquet/Projection/Thms.lean
[tsv-thm]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Csv/Projection/Thms.lean
[projection-oracle]: ../../../scripts/sqlite-projection-tsv-oracle/check.py
[projection-parquet-oracle]: ../../../tests/formats/sqlite-projection-parquet/oracle.py

[tsv-defs]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Csv/Projection/Defs.lean

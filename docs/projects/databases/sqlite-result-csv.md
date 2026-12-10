# Ordered SQLite results through typed UTF-8 CSV and TSV

Import `Silmaril.Formats.Sqlite.ResultInterop.Csv.Defs` to encode materialized
SQLite result rows and decode them into a typed table and SQLite storage rows.
The caller supplies the ordered two-column descriptor from the
[SQLite result adapter](sqlite-ordered-result-interop.md). It carries the field
names, order and nullability and must also be supplied to the decoder. The UTF-8
header carries the names in that order. The shared lexical codec controls
[representable header bytes and dialects](utf8-csv.md).

| SQLite storage value | Typed table cell | Wire field before quoting |
| --- | --- | --- |
| INTEGER in −2³¹ through 2³¹ − 1 | Int32 | `T` followed by canonical signed decimal |
| BLOB | List of octets | `T` followed by two uppercase hex digits per octet |
| NULL in a nullable field | Absent cell | `N` |

An empty BLOB is `T` and a BLOB containing the byte for `N` is `T4E`.
The default dialect writes comma-separated, double-quoted records with CRLF.
The existing validated TSV dialect and its selectable quote and record-ending
options use the same typed format. The decoder accepts an optional final
terminator under the selected lexical profile.

The byte cap counts the entire wire, including the header and framing. Decode
checks it before parsing. Encode checks it after rendering. The row cap counts
data rows, excluding the header. Encode checks it before converting any cells.
Decode stops when it has retained the permitted rows and sees a nonempty
suffix. Both caps are inclusive. Errors retain the byte or row cap, typed CSV
failure, or indexed SQLite result validation failure. SQLite conversion checks
actual storage classes, signed narrowing and projected nullability.

[`decode_encode`][theorem] recovers exactly the table obtained by converting the
source result and exactly the original SQLite storage rows, including order and
multiplicity. The round trip uses the same limits, descriptor and dialect.
This API operates on supplied result rows after SQL evaluation. Database file
writes, SQL ordering guarantees and SQLite affinity are outside its scope.

The [oracle][oracle] uses [SQLite 3.46.1][sqlite] and [CPython 3.13.5][cpython].
It selects BLOB first with a UTF-8 header containing a tab, LF and the selected
apostrophe quote. It compares the two writers byte for byte, reads across both
implementations, and checks the typed and SQLite observations. The canonical TSV
SHA-256 is `f662dd6b7a4a2a450e37c3072636ae45bcffa11ce2d850ede177fe58a1d2e334`.

```sh
roots='+Silmaril.Formats.Sqlite.ResultInterop.Csv.Checks sqlite-result-csv-regression'
make check CHECK_TARGETS="$roots"
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Formats.Sqlite.ResultInterop.Csv \
  lake env lean tools/compiler-explorer/Replay.lean
SILMARIL_REPLAY_MODULE=Silmaril.Formats.Sqlite.ResultInterop.Csv.Thms \
  lake env lean tools/compiler-explorer/Replay.lean
python3 -I tests/formats/sqlite-result-csv/oracle.py
```

[theorem]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Csv/Thms.lean
[oracle]: ../../../tests/formats/sqlite-result-csv/oracle.py
[sqlite]: https://github.com/sqlite/sqlite/tree/f3d536d37825302e31ed0eddd811c689f38f85a3
[cpython]: https://github.com/python/cpython/tree/6cb20a219a860eaf687b2d968b41c480c7461909

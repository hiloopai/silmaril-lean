# Ordered SQLite results and mixed Arrow tables

Import `Silmaril.Formats.Sqlite.ResultInterop.Defs` for executable conversion
and `Silmaril.Formats.Sqlite.ResultInterop.Thms` for the proofs.

The input is a completed, materialized SQLite result in the order supplied
by the caller. Each row contains two positional `SqlValue` cells. The
existing mixed descriptor specifies the projected names, whether each field
is nullable, and which field comes first. Actual SQLite storage classes
determine admission. [SQLite storage classes and affinity][sqlite-types] ·
[Mixed IPC named tables][mixed]

| SQLite result storage | Typed table and Arrow event cell |
| --- | --- |
| INTEGER in −2³¹ through 2³¹ − 1 | Signed Int32 |
| BLOB | BinaryView octets, including empty BLOB and embedded zero bytes |
| NULL at a nullable position | Absent cell |

`toTable` and `fromTable` are exact inverses on success. Both check field
nullability. Export rejects the first malformed row with its zero-based
index and a typed cause for width, storage class, integer range, or
required NULL. `toArrow` produces one batch ending at EOS.
`fromArrow` accepts an exact ordered schema at EOS and reads the rows
across any batch partition. Open, read and close failures and early close
remain errors. The theorem statements cover schema, ordered rows,
multiplicity and exact storage values. [Definitions][defs] · [Theorems][thms]

The adapter operates at the result boundary after evaluation. SQLite
affinity, SQL ordering guarantees, table constraints beyond the supplied
projection, database writes and SQLite file bytes are outside its contract.
REAL, TEXT and INTEGER outside Int32 are outside the supported value profile.
Arrow IPC and Parquet byte admission remain governed by the existing codecs.
The same descriptor and storage rows also work with [typed UTF-8 CSV and TSV][csv]
and [mixed Parquet files][parquet]. The separate [Int32 and UTF-8 TEXT profile][text]
uses primitive Arrow Utf8 cells.
[Mixed named interchange][interchange]

The Lean regression checks both field orders, both integer endpoints and
overflows, mismatched storage classes, nullability, schema and terminal
errors. It sends SQLite rows through the named table and existing Arrow
IPC codec with batch sizes `[1, 0, 3]`, and reads the existing projected
Parquet fixture through the named table into SQLite result storage values
with group sizes `[3, 0, 2]`. The fixture SHA-256 is
`4417fe68ce84210af4979a2f7ef19d05764fc3ce3bf71f83b25b546658e76f48`.
[Regression][tests] · [Parquet fixture][fixture]

```sh
lake build --wfail +Silmaril.Formats.Sqlite.ResultInterop.Checks +Silmaril.Formats.Sqlite.ResultInterop.Tests
```

[sqlite-types]: https://sqlite.org/datatype3.html
[mixed]: arrow-mixed-named-table.md
[interchange]: mixed-named-interchange.md
[defs]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Defs.lean
[thms]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Thms.lean
[tests]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Tests.lean
[fixture]: ../../../data/parquet-int32-byte-array-file/empty-middle-v2.parquet
[csv]: sqlite-result-csv.md
[parquet]: sqlite-result-parquet.md
[text]: sqlite-result-text.md

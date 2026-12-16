# SQLite record images and result rows

Start with the complete [record payload](https://www.sqlite.org/fileformat2.html#record_format)
after cell framing and overflow reconstruction. Keep the rowid, database
encoding and schema separately. A record stores serial codes and column
bodies, without result labels, affinity rules or rowid-alias substitution.

## Keep the exact bytes

Import [Record.Wire.Thms](../../../Silmaril/Formats/Sqlite/Record/Wire/Thms.lean).
In `Silmaril.Formats.Sqlite`, use `Snapshot.read? Record.Wire.record? data`
on a `ByteArray`, or `Snapshot.readFrom?` on a bounded `File.View`, `Formats.Bytes`
or another executable byte carrier. A snapshot holds the original bytes,
the reader's value and a proof of acceptance. Reading a view materializes
only the visible slice and rebases offsets to zero.

| Carrier in `Record` | Byte image and extent |
| --- | --- |
| `Parsed` | Visible source, including the header. Hand-built metadata can disagree with it. |
| `Column` | Visible payload alone. No storage class can be inferred from those bytes. |
| `Wire.RecordSnapshot` | Accepted persistent record, with exact header and serial-width sum. |
| `Wire.HeaderSnapshot` | Header size varint and ordered serial varints only. Does not require bodies. |
| `Wire.SerialSnapshot` | One persistent serial varint, 1–9 bytes. `SerialType` admits all its readable spellings. |
| `Wire.PayloadSnapshot code` | Exactly the external code's payload width. Codes 10 and 11 are reserved. |

`s.header` constructs a validated header without reparsing. `readBoth_headerSnapshot`
and `readBoth_column` certify checked contiguous reads. `Parsed.deparse_eq_bytes`
uses the existing stream reader's `WellFormed` premise. Retaining bytes preserves
overlong varints, nonminimal integer widths, malformed text and every REAL bit.
A manually assembled `Parsed` or `Column` has a source image but no validation
or injectivity guarantee.

[Snapshot](../../../Silmaril/Formats/Sqlite/Snapshot/Thms.lean) provides
`Blob.Bytes`, `BlobLike`, `Blob.DynSized`, `Header.Faithful`, and a
`Blob.Decoder` for `Snapshot.codec reader`. `read?_data` roundtrips the
entire snapshot. `readFrom?_iff` characterizes success by heterogeneous
`Blob.ValEq`. `Snapshot.valid_iff` and `Sources.valid_iff` characterize
`Valid` by reader success.

Import [Wire.Layout](../../../Silmaril/Formats/Sqlite/Record/Wire/Layout.lean)
for dynamic alignment-one wire geometry, selectors and agreement with Blob
membership. For a payload, install `letI := Wire.payloadSized code` locally
or use `s.fixed` to obtain `Blob.FixedBytes (serialType code).width`.
[Snapshot.ByteList](../../../Silmaril/Formats/Sqlite/Snapshot/ByteList.lean)
supplies the older byte-list interface. None of these models specifies
the native memory layout of a SQLite object.

## Ask which records yield a row

The [row readers](../../../Silmaril/Formats/Sqlite/Record/Row/Defs.lean)
support the following observations. The encoding argument belongs to the
database or caller.

| Reader in `Record.Row` | Existing carrier | Interpretation |
| --- | --- | --- |
| `raw?` | `Array Record.RawValue` | Original TEXT octets, binary64 bits and storage tags |
| `decoded? enc` | `Array Sqlite.Value` | Strict Unicode, exact binary64 bits |
| `values? enc` | `List Sqlite.Value` | Same projection in VDBE and typed shell result order |
| `result? enc` | `List SQLite.Relational.SqlValue` | Encoded TEXT with its tag, NaN observed as NULL |
| `sql? enc` | `List SQLite.Value?` | Strict Unicode, NaN observed as NULL |

Use `Row.rawImage`, `decodedImage`, `valuesImage`, `resultImage` or
`sqlImage` as a local instance on the original carrier. To keep multiple
contexts in scope, wrap the value in `Row.Raw`, `Decoded enc`, `Values enc`,
`Result enc` or `SQL enc`. These are `Sources reader`. The relation includes
exactly the records that the selected reader maps to the row. It may be
empty, for example for a result with incompatible TEXT encoding tags.

```lean
module
import Silmaril.Formats.Sqlite.Record.Row.Thms

open Silmaril Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Record

example (s : Wire.RecordSnapshot) (xs : List SQLite.Relational.SqlValue) :
    letI := Row.resultImage .utf8
    Blob.IsImage xs (s : Blob) ↔ Sources.Reads (Row.result? .utf8) s xs :=
  (Sources.reads_iff_image s xs).symm

example (s : Wire.RecordSnapshot) :
    Blob.ReadBoth (Blob.segment ⟨0, s.value.headerSize⟩) s s.header :=
  s.readBoth_headerSnapshot
```

`Sources.Reads` requires an image to exist and every image to yield the
specified observation. `Sources.range` also works with independent output
carriers via `ReadBoth`. An outer `none` from `sql?` means failure.
`some [none]` is a successful row with one NULL. Scalar `RawValue`,
`Sqlite.Value` and `SqlValue` have intrinsic partial blob images only
for the BLOB tag. A serialized field or row does not confer that SQL tag.

## Select a spelling

[Row.write?](../../../Silmaril/Formats/Sqlite/Record/Row/Write.lean)
uses the existing UTF-8 format-4 local writer on `List Sqlite.Value`.
It returns a snapshot only after checking the actual byte budget and
decoding back to the requested values. It need not reproduce another
accepted spelling. For integer zero, both `02 08` and `02 01 00` are
valid. The [consumer proofs](../../../Silmaril/Formats/Sqlite/Record/Row/Examples.lean)
rule out a single per-row length for this relation.

The adapters do not encode cell keys, pages, schema-aware integrity rows,
virtual tables, Arrow descriptors, whole query results, C object subtypes
or pointers. The record reader checks structural admission. It does not
validate the database schema, file-format version or column affinities.

## Reproduce

The [fixture check](../../../tests/formats/sqlite-record-images/check.py)
creates fresh SQLite databases, checks the SQL results and extracts local
leaf payloads. The [Lean checks](../../../Silmaril/Formats/Sqlite/Record/Row/Checks.lean)
use these bytes and additional synthetic boundary and rejection cases.
Run in Bash with the pinned Lean dependencies and Python's SQLite module.

```sh
set -e
python3 tests/formats/sqlite-record-images/check.py
lake --wfail build +Silmaril.Formats.Sqlite.Record.Row.Axioms
export LEAN_NUM_THREADS=1
driver=tools/compiler-explorer/Replay.lean
targets="Silmaril.Formats.Sqlite.Snapshot Silmaril.Formats.Sqlite.Record.Row Silmaril.Formats.Sqlite.Record.Wire Silmaril.Proofs.Formats.Sqlite.Record.Wire"
modules=$(SILMARIL_REPLAY_TARGETS="$targets" lake env lean "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```

# Flat PLAIN Parquet bytes as Arrow batches

`Parquet.Snapshot.FlatInt32.readAll` opens one immutable Parquet byte value
against a caller-declared, ordered `Scan.Schema String Unit`. Cells are
nullable `Int32` values. The open first validates the plaintext footer and
then checks the flat schema and its ordered column names. Its binder reuses
the [flat row-group assembler](parquet-flat-scan.md) and the
[PLAIN scalar page decoder](parquet-scalar-page.md) on the snapshot's same
bytes and each indexed row-group descriptor. Successful groups contribute one
Arrow batch in footer order. A bad group yields its ordinal and typed error
after the earlier batches. [Arrow adapter](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32/Defs.lean)

The accepted profile is the intersection of the plaintext snapshot footer
checks and the row-group assembler's flat required and optional INT32,
uncompressed PLAIN V1/V2 profile. The values are physical INT32 cells, with
logical annotations left uninterpreted. The profile rejects compressed or
dictionary columns, nested or repeated leaves, and CRC-bearing pages. The
snapshot limits bound the footer. The group and scalar limits bound assembly
and page decoding.
The byte values and their lifetime follow the
[snapshot contract](parquet-snapshot.md).

## Row-group pruning

`FlatInt32.Pruning.Query.readAllPruned` runs one signed INT32 comparison
(`=`, `<`, or `>`) at a physical column ordinal. Comparisons with null
return unknown. The shared `Scan.Projection.scan` keeps true rows and
projects them in input order, including when the projection drops the
predicate column or selects zero columns.

The reader uses the modern footer `min_value` and `max_value` at the
original group and column ordinals. It requires an unannotated, flat INT32
leaf with a `TYPE_ORDER` marker and two ordered four-byte PLAIN bounds.
A declared null count must be in range and leave at least one non-null
slot. An absent count is allowed. Missing bounds, explicitly inexact
bounds, unusable statistics in a traversable footer, and ineligible columns
keep the group. An all-null group without bounds also stays in the scan.
[Parquet Statistics IDL](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L265-L321) ·
[Bounds reader](../../../Silmaril/Formats/Parquet/Footer/Statistics/Int32/Defs.lean)

`Query.InputSound` requires that every omitted group would decode
successfully under the same reader limits and that its bounds contain
every present value of the query column. Footer checks alone establish
the shape and type of the claims. The source must establish containment
and successful decoding. Under this premise, `readAllPruned_equivalent`
preserves the exact Arrow observation, including schema, ordered rows
with duplicates, and the original outcome or retained error ordinal.
Batch boundaries and bounded pull behavior lie outside this observation.
[Query laws](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32/Pruning/Thms.lean) ·
[Checked source validation](#checked-source-validation) ·
[Hive composition](#combined-hive-and-row-group-query)

The four-group nullable fixture covers signed comparisons, retained order
and duplicates, malformed or absent claims, and a retained group error.
A damaged group with excluding bounds illustrates the successful-read
premise. With unusable bounds that group is read and reports its error.
The PyArrow 26.0.1 oracle regenerates the exact bytes and independently
checks ordered query results. The fixture SHA-256 is
`54de0e9bf69701028c48be18eb150829146c1958a8f40637ab2a9eea1052221d`.
[Lean checks](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32/Pruning/Checks.lean)

```sh
lake build --wfail +Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Checks
python3 scripts/parquet-int32-row-group-pruning/Oracle.py
```

### Checked source validation

`FlatInt32.Pruning.Validation.validate limits schema bytes column` admits
one immutable byte value and one physical leaf ordinal. It opens with the
flat INT32 reader, reads the selected leaf's footer bounds once, and runs
the original ordinal decoder for every group with usable bounds. Each
successful decode checks the whole row group, including the other columns.
Every present value in the selected leaf must lie inside the signed bounds.
Nulls need no containment test, and loose containing bounds are accepted.
[Runtime API](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32/Pruning/Validation/Defs.lean)

Admission defaults to 128 MiB of input and 1,024 row groups. The byte cap
is checked before footer parsing and the group cap before group decoding.
The existing reader limits govern footer traversal, group assembly and
page decoding. An eligible group's decode failure or containment violation
rejects admission with its original ordinal. Missing, inexact or otherwise
ineligible statistics keep their groups, which may still report a read
failure when queried.

The successful `Checked` value is constructed privately and indexed by
the exact bytes, schema, selected column and admission and reader limits.
`Checked.scan` takes a comparison, literal and projection. The public
proofs discharge `Query.InputSound` and apply the existing byte-reader
observation law. The result has the same projected schema, ordered rows
with duplicates, and terminal outcome, including the original ordinal of
a retained failure. Batch boundaries remain outside the observation.
[Theorems](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32/Pruning/Validation/Thms.lean)

Admission is a one-time pass over all candidates, which can require
decoding the entire snapshot. The checked value keeps the snapshot,
decoder and bounds. Each subsequent query filters ordinals with the cached
bounds and decodes only the retained groups reached before EOF or an error.
The regression observes fewer batches for excluding queries on the pinned
fixture and compares the resulting ordered rows against PyArrow.

```sh
lake build --wfail +Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Checks parquet-flat-scan-regression
lake env leanchecker --fresh Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Thms
.lake/build/bin/parquet-flat-scan-regression > /tmp/parquet-source-validation.tsv
python3 scripts/parquet-int32-row-group-pruning/Oracle.py /tmp/parquet-source-validation.tsv
```

## Hive scans

`Manifest.flatInt32SnapshotOpener` supplies the concrete decoder to the
existing manifest opener, using the original declared path to look up bytes.
`Manifest.scan` opens each reached declaration and stops after the first
failed file or group. Projection operates after row-group decoding, and
partition filtering sees the unprojected nullable virtual values.
[Hive adapter](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/FlatInt32/Defs.lean)

`scanSnapshotsThenFilter` reads all reached files through the first
non-EOF outcome and then filters and projects. The strict scan has the same
ordered rows and terminal outcome, including the selected prefix after a
failure. Skip-open produces that same observation under
`SnapshotReachesEOF` for each rejected declaration. This premise observes
real standalone snapshot exhaustion under the same binder, including lookup,
open and every group read. A rejected file that opens and later fails can
distinguish the two scan policies. [Composition laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Scan/Thms.lean)

### Combined Hive and row-group query

`Manifest.FlatInt32Query.runOrdered` checks a supplied listing using the
bounded Hive inventory reader, then orders accepted occurrences by the
literal lookup key. Repeated paths contribute repeated occurrences. The
physical schema is the flat INT32 profile above and the virtual partition
fields are nullable INT32. The query keeps a row only if both its typed
partition predicate and its physical comparison return true. Projection
can reorder or repeat columns and can have width zero.

The optional partition decision is computed from the typed manifest cells.
Only explicit false skips an occurrence before lookup. An unavailable or
ineligible decision returns unknown and keeps the occurrence eligible for
reading. The default caller pattern uses the typed partition predicate as
the decision. For an opened file, the existing Parquet pruner removes
excluding group ordinals before page decoding. Groups with unavailable
or ineligible bounds stay in the source. The logical query still runs
on all available rows, including rows from partition and statistics
fallbacks. [Executable profile](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/FlatInt32/Query/Defs.lean)

`PartitionSound` requires each skip decision to agree with the logical
partition predicate on its admitted virtual values, and the rejected
file to open and reach EOF in the full reference. The manifest and
lookup describe the caller's immutable dataset. Admission validates the
supplied listing and its typed bindings. `BoundsSound` requires that
each skipped group in a retained, opened file would decode successfully
and that its bounds contain the present query values. Outside these
premises a skipped lookup, open or read error can be absent from the
optimized observation. A retained failure carries the original literal
path, open or source stage, and original group ordinal when applicable.

The theorem preserves the full ordered rows with their projected schema
and terminal outcome, or the original indexed listing admission error.
Empty batches and physical batch boundaries are outside the observation.
The PyArrow 26.0.1 oracle compares Lean's ordered output with independent
Hive path binding and full group reads, including the prefix before a
damaged retained group. The schema-only fixture has SHA-256
`126591d5de60c8516dd4de70d5752688d98b20a9e979aaf875edf9a146bdd98f`.
[Observation laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/FlatInt32/Query/Thms.lean)

```sh
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Checks
lake env lean --run Silmaril/Formats/Hive/Manifest/ParquetSnapshot/FlatInt32/Query/Checks.lean > /tmp/hive-query.tsv
python3 scripts/hive-flat-int32-query/Oracle.py /tmp/hive-query.tsv
```

### Prepared Hive query

`FlatInt32Query.Prepared.prepare` applies the same bounded ordered listing
admission, then captures a source for each data occurrence at its literal
lookup key. Repeated paths remain separate occurrences. The prepared value has
a private constructor and fixes the flat INT32 schema, selected leaf,
reader limits, and immutable byte lookup. This entry point uses the standalone
validator's `Unit` lookup error profile. Its query reports the original
literal path, open or source stage, and group ordinal when available.
[Runtime API](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/FlatInt32/Query/Prepared/Defs.lean)

**Preparation.** The application supplies the immutable byte lookup, including
any I/O needed to capture the files. Preparation resolves every occurrence
once, including repeats and files a later query may reject. It checks
containment and full-group decoding for groups with usable bounds at the
selected leaf. After successful group admission, an EOF check reuses the
evidence of those decodes and checks the remaining groups for decoder
success under the same limits. It discards decoded rows and records whether
the full reader would finish. This work is query-independent and can decode
every group once per occurrence. The validation caps default to 128 MiB and
1,024 groups per
snapshot, with the existing footer, page and decoder limits. Exceeding a cap
or failing group admission leaves the occurrence ineligible for file
skipping and caches the original full opener's result. An open or lookup
failure stays at its original position.

**Warm queries.** A query traverses the prepared occurrences and reuses the
captured sources. Checked sources consult cached bounds and decode retained
groups. Fallback sources use the full decoder. The runner omits a file
only when the partition decision and logical partition predicate are both
explicitly false and the captured source has checked EOF. Unsuccessful EOF
checks and unknown decisions leave the file on the ordinary reader path,
where original failures remain observable. Warm queries reuse the captured
bytes in memory and can vary the comparison, literal, decision and
projection. File omission saves warm decoder work for this immutable
capture. The cost of obtaining the bytes belongs to preparation.

The observation theorem uses the full reader on the same ordered listing and
lookup. It preserves the projected schema, ordered rows with duplicates, and
the first terminal outcome. The prepared query establishes its own group
and file skip conditions. The EOF proof uses the exact captured bytes,
schema, original group order and reader limits. [Observation laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/FlatInt32/Query/Prepared/Thms.lean)

```sh
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Checks parquet-flat-scan-regression
lake env leanchecker --fresh Silmaril.Formats.Hive.Manifest.ParquetSnapshot.FlatInt32.Query.Prepared.Thms
.lake/build/bin/parquet-flat-scan-regression > /tmp/hive-prepared-query.tsv
python3 scripts/hive-flat-int32-query/Oracle.py --prepared /tmp/hive-prepared-query.tsv
```

## Prepared mixed UTF-8/Int32 Hive query

`MixedQuery.prepare` combines the bounded URI inventory and stable
literal-path ordering with the shared mixed Parquet Int32 query. The
profile declares the ordered selected physical names and kinds, their
footer ordinals, the typed partition schema, the reader limits, and one
signed comparison. Listing admission checks partition names against
those selected logical columns. Successful file reads must match the
declared physical schema. The supplied byte lookup fixes an immutable
snapshot per occurrence.

Preparation resolves each occurrence once, including repeated paths.
The existing skip rule requires explicit false results from both the
partition decision and the partition predicate. For such a candidate
preparation verifies an empty successful reference trace through EOF.
Otherwise it attempts the mixed bounds admission from #7218. Missing
bounds retain their groups. Unsuccessful validation leaves the ordinary
reader in the plan, and a lookup failure retains its literal path and
cause. An unknown partition value keeps the occurrence in the traversal
and contributes zero rows under the keep-true predicate.

`Checked.run` visits the retained occurrences in admitted order.
Certified files use their original decoder at the retained group
ordinals, then append their constant virtual cells and apply the caller's
logical projection. The projection can omit both the comparison and
partition columns. The plan fixes the predicates and comparison, and may
be reused for different output projections. Source capture, EOF checking
and candidate-group decoding belong to preparation. Query-time omitted
files avoid a decoder open, and omitted groups avoid another group
decode. All query paths use the captured lookup results.

`prepare_files` relates the plan to the existing ordered listing
admission. `Checked.run_equivalent` gives the same ordered projected rows
and first terminal outcome as opening all reached files and running the
unpruned shared query. Its file premise is checked empty EOF on the exact
captured bytes. Its group premise is the validated mixed certificate,
which allows retained failures. The native test uses the pinned mixed
Parquet companion to cover both skip levels, a null partition, ordered
nullable rows, a retained late group error, and a rejected file that
retains an error when its EOF check fails.
[Prepared mixed query](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/MixedQuery/Defs.lean) ·
[Observation laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/MixedQuery/Thms.lean)

## Fixtures and checks

The existing PyArrow 26.0.1 V1 and V2 files provide two row groups each,
including required values and nullable cells. The checks run both full Arrow
reads, then project and prune a manifest with multiple files, repeated
paths, and false and unknown partition results. Each all-clean declaration
independently reaches EOF through `Snapshot.readAll`.

The late-error regression changes byte 234, the first PageHeader byte of
the second V2 group, to the Compact STOP octet. The original footer remains
intact. The read preserves the first group and reports the second group's
header error. The Hive cases distinguish failure in a retained file from
failure hidden by skip-open in a rejected file. The fixture hashes, producer
recipe and independently checked page spans are in the
[row-group fixture guide](parquet-flat-scan.md#independent-fixtures).
[Lean checks](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32/Checks.lean)

```sh
lake build --wfail +Silmaril.Formats.Parquet.Snapshot.FlatInt32.Checks
make check CHECK_TARGETS='+Silmaril.Formats.Parquet.Snapshot.FlatInt32.Checks parquet-flat-scan-regression'
```

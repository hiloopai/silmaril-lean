# Ordered Hive manifest over heterogeneous Parquet Events

`Hive.Manifest.Heterogeneous.readAll` takes an ordered list of literal
relative paths paired with immutable Parquet bytes. The caller declares
the physical fields by zero-based leaf ordinal, name, nullability and
type, and declares the partition schema separately. The adapter binds
all selected physical fields through `FlatProjection.Events` and
checks that each file agrees with the declared schema. The output lists
physical fields in request order and virtual fields in partition schema
order. Repeated paths and field positions retain their occurrences.
The caller supplies the manifest and schema from outside this API.

The adapter uses the default Hive URI directory parser and typed binding
for nullable or required INT32 and UTF8 path constants. It preserves the
literal filename. Missing keys and explicit nulls follow the declared
policy and configured Hive options. A required virtual column refuses
both an explicit null marker and a synthesized null. Duplicate or
unknown keys, invalid signed decimal INT32, and collisions with any
physical leaf are refused. This slice supports INT32 and UTF8 partition
declarations. TIMESTAMP columns come from physical modern Parquet leaves
and retain their independent unit and UTC/local descriptor.

The dataset checks the declared schema once, then binds and reads each
reached file in order. It opens one checked snapshot per occurrence of
a file. Each completed group receives the file's typed constants.
The trace preserves the explicit group row count at any selected width.
A path, open or read failure identifies the original manifest index
and literal path. A read failure also retains the original Parquet
group, output position, physical column and decoder cause. The trace
keeps all earlier files and the completed groups of the failing file.

## Laws and projection

The laws relate every successful file to an independent
`FlatProjection.Events.readAll` call and the shared Hive typed binding.
At dataset EOS those per-file batches concatenate in the supplied order.
The first-error law retains the full earlier prefix. Logical projection
commutes with the existing ordered Hive scan and preserves its terminal
outcome and every batch row count, including at width zero. The projection
uses the declared physical selection. Changing that declaration can skip
an omitted physical fault and reach EOS.

[Public laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/Thms.lean) ·
[Typed Hive binding](hive-typed-partitions.md) ·
[Physical projection](parquet-timestamp-heterogeneous-events.md)

## Discovery from a supplied listing

`Discovery.discover` takes file declarations relative to the caller's dataset
root. The listing order is the manifest order, and repeated paths keep distinct
zero-based listing ordinals. After the schema check, every occurrence counts
toward the inventory entry and UTF-8 path byte limits. Every in-budget path must
pass the shared lexical file split, including paths later dropped. A missing
filename, including a trailing slash, is an error.

A safe path is a candidate exactly when its literal leaf ends in lowercase
`.parquet`. This excludes the three ordinary control leaves and names such
as `part.PARQUET` and `part%2Eparquet`. Dot and underscore prefixes have no
special rule. Only candidates undergo the heterogeneous reader's Hive URI
directory parsing, typed binding and required-null checks. The directory
and filename prefix profiles below use the same listing checks.
The first rejection reports its original spelling and ordinal.

`Discovery.entry` attaches bytes at the exact literal key.
`Discovery.scan` uses the existing reached-file reader and carries those same
listing ordinals through its errors. It accepts a pure function supplying bytes.
Successful discovery retains exactly the filtered indexed listing.
The scan uses tail-recursive assembly over the admitted occurrences. It reads
one occurrence at a time and retains the completed batches in reverse order
until exhaustion or the first failure. `ParquetScan.assembleTR_eq` proves
exact equality to the reference assembler, including explicit zero-row batches.
Varying bytes only at dropped paths leaves the trace exactly equal.

[Discovery API](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/Discovery/Defs.lean) ·
[Discovery laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/Discovery/Thms.lean) ·
[Inventory admission](hive-manifest-inventory.md)

## Positional directory prefixes

`Heterogeneous.PositionalPrefix.scan` combines the heterogeneous reader
with the DirectoryPartitioning prefix parser. The caller supplies an
ordered listing, an immutable byte supplier, and the physical and virtual
schemas. Each admitted directory segment binds the next virtual INT32 or
UTF8 field in declaration order. Trailing omissions use the field's
`.asNull` or `.reject` policy, and required fields reject an absent value
even under `.asNull`. URI mode decodes segments after splitting the
directory. Literal mode preserves percent text. The filename is opaque and
byte lookup uses the original path, including escapes and repetitions.

The scan retains the heterogeneous listing's original ordinals and
case-sensitive `.parquet` candidates. It checks the entire listing before
reading the reached files. Logical projection keeps the selected reader's
terminal outcome, even when projecting away the failing selected column
or selecting zero columns. The exact trace law compares per-file projection
with projecting the reference ordered file scans. A direct-read law relates
each opened file to the selected Parquet Arrow events at its literal key.
[Definitions](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/PositionalPrefix/Defs.lean) ·
[Theorems](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/PositionalPrefix/Thms.lean)

The pinned PyArrow oracle compares URI and literal `DirectoryPartitioning`
over Unicode paths, an omitted nullable field, and repeated occurrences.
It checks reordered and repeated projected fields, batch counts, and a
late TIMESTAMP failure at the original listing ordinal. The fixture also
exercises width-zero projection after the same failure.
[Fixture hashes](../../../scripts/hive-heterogeneous-parquet-events-oracle/positional-fixtures.json)

```sh
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Checks
lake env leanchecker --fresh Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Thms
python -I scripts/hive-heterogeneous-parquet-events-oracle/check.py
```

## Positional filename prefixes

`Heterogeneous.FilenamePrefix.scan` uses the same ordered selected INT32,
UTF8, and modern TIMESTAMP reader with the FilenamePartitioning prefix
parser. The parser bounds the original leaf's UTF-8 bytes and splits at its
last literal underscore. The parent and required nonempty suffix are
opaque to partition decoding. URI mode decodes the prefix tokens after
splitting, so an escaped underscore stays in its token. Literal mode
preserves percent text. Omitted trailing virtual cells use their declared
missing policy, and required virtual fields must be present.
[Filename parser](hive-filename-partition.md#omitted-trailing-filename-positions)

The shared listing check retains literal lowercase `.parquet` candidates
with their original ordinals and repeats. The scan uses the full literal key
to obtain each reached file's supplied bytes. Its projected Arrow trace
equals the projection of the reference ordered selected scans, including
repeated output columns, exact batches, and the first terminal outcome.
Logical projection preserves a selected reader error even when the
projection omits the failing column.
[Definitions](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/FilenamePrefix/Defs.lean) ·
[Theorems](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/FilenamePrefix/Thms.lean)

The PyArrow oracle compares URI and literal `FilenamePartitioning` with
escaped and raw Unicode values, a missing nullable UTF8 tail, and repeated
paths and columns. The corrupted TIMESTAMP variant fails in its second
group at the abbreviated filename's original listing ordinal. Both
the reordered projection and the zero-width projection preserve that
failure and the completed batch counts.
[Fixture hashes](../../../scripts/hive-heterogeneous-parquet-events-oracle/filename-fixtures.json)

```sh
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Checks
lake env leanchecker --fresh Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Thms
python -I scripts/hive-heterogeneous-parquet-events-oracle/check.py
```

## Prepared partition pruning

`Discovery.Prepared.prepare` uses the same caller-ordered discovery and
fixed heterogeneous physical selection. It captures every admitted literal
occurrence, including repeats, and binds its immutable bytes once with the
existing selected reader. The checked value fixes the listing, selected field
order, partition schema, options and reader limits.

Preparation checks full-reader EOF with the original ordinal decoder for the
declared INT32, UTF8 and modern TIMESTAMP fields. It decodes one group at a
time and discards its batch. The reader already bounds bytes, rows, selected
fields and groups. The additional `maxCheckGroups` argument bounds EOF
certification per occurrence. Files beyond that cap and files with open or
decode failures stay on the ordinary query path. The application supplies
the immutable bytes, so any I/O to capture them happens before warm queries.

`Checked.run` reuses the captured bindings. It omits an occurrence only when
the partition decision and the logical partition predicate are both
explicitly false and EOF was checked for that reader and capture. Unknown
decisions retain the occurrence. Retained files decode the original selected
groups before logical filtering and projection. The observation law
preserves projected schema, ordered rows and the first terminal outcome,
including the original listing ordinal, path and typed cause. It also
preserves discovery errors at the prepared entry point.

The independent fixture compares the prepared query with the full selected
scan and PyArrow. It exercises reordered and repeated fields, repeated literal
paths, clean EOF, an unknown decision, the certification cap, and a late
TIMESTAMP decode failure in an explicitly rejected file.
[Prepared API](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/Discovery/Prepared/Defs.lean) ·
[Observation laws](../../../Silmaril/Formats/Hive/Manifest/ParquetSnapshot/Heterogeneous/Discovery/Prepared/Thms.lean)

## Independent comparison

Pinned PyArrow writes three genuine Parquet V1/V2 files in Hive-style
paths. Its Hive partition formatter produces the directories and its
dataset parser independently recovers their typed keys, including a
URI-escaped Unicode string with a slash, an explicit null marker and
an absent optional key. PyArrow reads the physical groups and compares
their values, schema and row counts in the supplied order, including one
repeated path. Tests cover reordered and repeated fields, virtual-only
reads, width zero and an empty manifest.

The labeled error case changes one byte of a Zstandard TIMESTAMP
dictionary in the second manifest file at group 1. Lean retains the first
file and group 0 of the second, and reports the original dictionary offset
and typed cause. Logical projection omitting the damaged column retains
that failure. A narrower physical declaration reads all files. Separate
controls exercise missing and required-null partition keys, out-of-range
INT32 text, an unselected collision and a mismatched physical timezone.
The discovery regression inserts controls and an unrelated suffix into the
supplied listing. Reaching the same late failure retains the identical batch
prefix and reports its original listing ordinal.

[Comparator](../../../scripts/hive-heterogeneous-parquet-events-oracle/check.py) ·
[Fixture hashes](../../../scripts/hive-heterogeneous-parquet-events-oracle/fixtures.json) ·
[Pinned Python wheels](../../../tests/formats/columnar-timestamp-wire/requirements.txt)

```sh
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Thms
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Checks
lake build --wfail +Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Checks
lake env leanchecker --fresh Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Prepared.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/hive-heterogeneous-parquet-events-oracle/Axioms.lean
python3 -m venv /tmp/hive-heterogeneous-parquet-events
/tmp/hive-heterogeneous-parquet-events/bin/pip install --no-deps --require-hashes -r tests/formats/columnar-timestamp-wire/requirements.txt
/tmp/hive-heterogeneous-parquet-events/bin/python -I scripts/hive-heterogeneous-parquet-events-oracle/check.py
```

## Native discovery stress test

The opt-in [native regression](../../../tests/formats/HiveParquetDiscoveryStress.lean)
builds one schema-only Parquet file with zero row groups. It checks admission
and then scans 300,000 occurrences of the same literal path at the entry bound.
The two mixed controls each supply 300,008 declarations, interleaving dropped
paths and files with data around those same 300,000 occurrences. The success
case checks the exact ordered batches, including duplicates and explicit
zero-row batches. The failure case sets the per-group row limit to one, keeps
the first two batches of the failing file and reports the third group's error
at listing ordinal 300,006. The byte supplier aborts on dropped paths and, in
the failure case, on the candidate after the failing file.
`LEAN_MAIN_USE_THREAD=0` runs the native entry point on the stack set by `ulimit`.

```sh
lake build --wfail hive-parquet-discovery-stress
(
  ulimit -s 8192
  export LEAN_MAIN_USE_THREAD=0 LEAN_STACK_SIZE_KB=8192 LEAN_ABORT_ON_PANIC=1
  for mode in admit empty success late; do
    /usr/bin/time -p .lake/build/bin/hive-parquet-discovery-stress "$mode" 300000 || exit "$?"
  done
)
```

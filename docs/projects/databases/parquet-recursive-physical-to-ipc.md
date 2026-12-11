# Checked recursive Parquet Physical Tree to Arrow Binary IPC

`Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.convert`
reads the existing checked native Physical Tree profile and writes a
strict uncompressed little-endian Arrow V5 stream. The source admits
canonical Parquet LIST and Struct declarations over unannotated opaque
BYTE_ARRAY, BOOLEAN, and signed INT32 and INT64. Opaque BYTE_ARRAY
uses the existing unindexed UNCOMPRESSED PLAIN V1/V2 path. The target
uses ordinary Arrow Binary with signed 32-bit offsets. The signed and
BOOLEAN/signed bridge entry points keep their existing profiles.
[Physical Tree](parquet-recursive-physical-tree.md) · [Binary IPC writer](arrow-recursive-binary-writer.md)

The bridge passes the ordered selected declaration to the Binary writer.
Its value translation copies the visible octets in order. A missing
cell remains absent, present empty binary carries zero octets, and
present empty lists retain their container. Structs and lists translate
their child cells in order. Each original group contributes one batch
with its explicit row count, including a physical zero-row group.
Schema-only sources keep their declaration and reach EOS with zero
batches. Identity, reordered, repeated, subset and empty views use the
existing positional Events projection. A zero-width selection keeps the
original batch row counts.

`convert_readback` retains the original projected Events witness and the
strict native Binary stream certificate. It gives the exact declaration,
ordered logical observations, original IPC frame chain and full EOS.
`Readback.groups` relates every decoded batch to its original checked
Parquet group in ordinal order. Those group results carry typed
per-leaf reprojection, original level and value witnesses, and the
original length and octet spans for BYTE_ARRAY. The theorem statements
are conditional on the checks succeeding under the supplied limits.
[Public theorem header](../../../Silmaril/Formats/Parquet/RecursiveSchema/Tree/Physical/Rows/Events/ToIpc/Thms.lean)

The reader validates all source leaves before the selected observations
reach writer admission. The original open error or the first reached
leaf or join error takes precedence over target limits under every view.
A late refusal returns the exact selected prefix in the writer's logical
observation type and retains the original typed group error.
`convert_writer_error` requires source EOS and the original projected
source certificate. The conversion scope is one forward direction with
the existing source and target profiles.

## Verification

~~~sh
targets='+Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Thms +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.Thms'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-physical-to-ipc-oracle/Axioms.lean
python3 scripts/parquet-recursive-physical-to-ipc-oracle/check.py
~~~

The oracle reuses the pinned genuine PyArrow Parquet V1/V2 and
schema-only inputs and the labeled physical zero-row fixture. PyArrow
compares each emitted stream with the ordered original row groups.
Independent wire inspection compares the Binary tag and declaration,
validity, signed offsets, exact octets, primitive payloads, padding and
EOS. The typed controls check a late addressed binary CRC and shared
LIST disagreement under every view with exhausted target caps,
a duplicate-path open error, and target batch and row caps.
[Input pins](../../../scripts/parquet-recursive-physical-events-oracle/fixtures.json) · [Output pins](../../../scripts/parquet-recursive-physical-to-ipc-oracle/fixtures.json)

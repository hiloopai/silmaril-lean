# Bounded flat Arrow IPC stream concatenation

`StreamConcat.concat` takes two complete modern, little-endian, uncompressed
Arrow IPC V5 streams in the stock flat signed Int32/Utf8 profile. It admits
each source with its own byte, IPC and materialized-row limits. The left
source is checked first. A source refusal carries its side and original
reader cause, and no output is returned. Both sources must finish at exact EOS
before comparing their ordered checked schemas, including field names, types
and nullability.

The operation uses the same row observation and packing as [positional take](arrow-row-take.md).
The stock stream writer emits one schema, the left record batches in order,
the right record batches in order, and one EOS. Schema-only inputs contribute
zero batches. Explicit zero-row batches retain their positions, and a
zero-column batch retains its row count. Present empty text, Unicode and
null slots retain their exact logical values. The source reader applies
the flat profile's existing metadata and layout refusals.

[Adapter](../../../Silmaril/Formats/Arrow/StreamConcat/Defs.lean) · [Stock reader](../../../Silmaril/Formats/Arrow/Body/Defs.lean) · [Stock writer](../../../Silmaril/Formats/Arrow/StreamWriter/Defs.lean)

## Limits and laws

The default source byte cap is 64 MiB per source. Each source and the
output use the independently configurable `ObservationLimits` defaults,
including 4,096 batches, 1,048,576 total rows and 8,388,608 total cells.
Before packing, the adapter checks the aggregate output batch, field,
row and cell limits. The per-batch output row limit also applies during
packing.

The whole output cap defaults to 128 MiB. Preflight measures the canonical
bytes before calling the stock stream writer. It counts the schema metadata,
each record's metadata and padded body, every eight-byte envelope, and EOS.
Planning may materialize the checked source observations, transposed batch
columns and size lists. The whole output byte cap applies to the emitted
carrier.

The default work cap is 167,772,160 accounting units. For `f` fields,
`b` batches and `r` rows, the structural charge is
`f + (f + 1) * (b + r)`. This covers the schema positions, each batch
and its field positions, and each row and its cells. It applies before
transposition. The full check adds one unit per measured output byte
before serialization. The charge bounds the structural and serialized
sizes used by packing and assembly. Source parsing and materialization
use their own limits. The accounting units do not express elapsed time
or peak allocation.

`emit_size` proves the exact measured length for successful stock
emission. `concat_readback` proves the exact schema and batch sequence
through EOS, the EOS location, and the aggregate row, cell, batch,
byte and work bounds. `concat_table_append` proves that collecting those
batches yields the ordered append of the two source tables.
[Public laws](../../../Silmaril/Formats/Arrow/StreamConcat/Thms.lean)

## Reproduction

Use the [hash-pinned PyArrow 26.0.1 environment](../../../tests/formats/arrow-ipc/requirements.txt).

```sh
roots='arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.StreamConcat.Axioms'
make check CHECK_TARGETS="$roots"
lake env leanchecker --fresh Silmaril.Formats.Arrow.StreamConcat.Thms
out=$(mktemp -d)
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures "$out"
python3 -I scripts/arrow-stream-concat-oracle/check.py "$out"
```

The native regression checks two nonempty sources, schema-only and
explicit empty batches, zero-column row counts, order and nullability
mismatches, side-specific missing or trailing EOS bytes, and exact and
one-under aggregate quotas. PyArrow regenerates the original source with
batch sizes `[4, 0, 1, 1]` and the new right source with sizes `[2, 0, 1]`.
It reads the actual 2,008-byte Lean carrier, checks the exact schema and
batch sequence, and compares the logical result to `concat_tables`.
It also checks the final carrier position at EOS and the source and
output hashes.
[Native tests](../../../Silmaril/Formats/Arrow/StreamConcat/Tests.lean) · [Oracle](../../../scripts/arrow-stream-concat-oracle/check.py)

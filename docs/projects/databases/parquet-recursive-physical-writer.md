# Checked Parquet Physical Tree writer

`Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.emit` writes
a canonical Parquet LIST/Struct tree with opaque unannotated BYTE_ARRAY,
BOOLEAN, and signed INT32 and INT64 leaves. It takes the ordered
recursive Binary declaration and positional native Physical Tree
observations. Each observation supplies an explicit row count and its
visible cells. This API uses the Binary declaration for opaque bytes
without opening an IPC stream.
[Physical Tree reader](parquet-recursive-physical-tree.md) · [Forward IPC bridge](parquet-recursive-physical-to-ipc.md)

The writer uses the existing Tree projection, native frame builder and
Compact footer assembler. Each supplied group contributes one physical
row group, with one unindexed UNCOMPRESSED PLAIN V1 data page per
leaf. Explicit zero-row groups retain their page frames and counts. A
valid declaration with zero groups emits a schema-only file. The
existing signed and Boolean/signed entry points retain their profiles
and schema errors.

The projection writes physical values only for fully defined slots.
Present empty Binary writes a zero length word, and an absent cell
contributes no length word or octets. Null and empty LISTs retain their
different definition levels. A null Struct contributes no child values.
The input observations describe visible cells, so values hidden by
parent validity do not enter the projection. Each present BYTE_ARRAY
value uses a four-byte, little-endian, nonnegative signed 32-bit length
and its opaque octets. The existing PLAIN byte and page caps are checked
before assembly. Optional CRC covers the exact stored page body.

`emit_wire` certifies the bounded construction and reopens the actual
file with the Physical Tree reader. The reopened declaration and group
counts agree with the input. `GroupReadback.original_group` identifies
the exact visible observations and typed slots in original physical
column order. `Readback.events` also recovers the original ordered
declaration, logical group batches and EOS through the existing Events
reader. The contract is conditional on successful emission under the
supplied limits.
[Proof API](../../../Silmaril/Formats/Parquet/RecursiveSchema/Tree/Physical/Writer/Thms.lean)

The schema planner retains the canonical nonempty-root and named,
unique-sibling requirements. Every LIST uses a repeated group named
`list` and a child named `element`, including nested LISTs. A different
child name gives `.schema (.listElementName path)` with its full Parquet
path. Successful readback preserves the supplied names. Binary leaves
have no children.
[Pinned Parquet LIST layout](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L876-L896)

## Verification

~~~sh
targets='+Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Thms +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Thms +Silmaril.Formats.Parquet.PlainByteArrayV1Writer.File.Groups.Checks +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Thms parquet-physical-writer-regression'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/parquet-recursive-physical-writer-oracle/Axioms.lean
python3 scripts/parquet-recursive-physical-writer-oracle/check.py
~~~

The compiled regression runs with an 8 MiB stack. It exercises the
default limits with 1,048,576 null Binary rows, 1,048,576 elements in one
LIST and 1,024 ordered groups. It also checks last-row and last-element
mismatches, noncanonical LIST refusal and signed/mixed predecessor behavior.

The oracle reuses the pinned genuine Parquet V1/V2, schema-only and
labeled zero-row inputs. It compares native output with PyArrow and
independently reads the Compact footer, LIST names, level sections,
length words, PLAIN payloads and CRC. A genuine pinned PyArrow Binary
IPC fixture supplies the visible rows. The oracle checks refusal of
its original LIST child names and supplies a canonical declaration
for the same rows. Its hidden byte windows are absent from the emitted
Parquet pages. Separate controls exercise exact byte caps and typed
resource errors.
[Output pins](../../../scripts/parquet-recursive-physical-writer-oracle/fixtures.json)

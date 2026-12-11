# Recursive Arrow V5 Binary stream writer

`Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.emit` writes
uncompressed little-endian V5 IPC using the supplied ordered declaration
and logical batches. The supported kinds are ordinary Binary, Boolean,
signed Int32 and Int64, Struct, and List. Schema metadata uses the same
recursive Field emitter as the signed and Boolean/signed writers.
The shared RecordBatch planner owns nullability, shapes, validity,
slot admission, and preorder buffer placement.

Each Binary node writes its validity bitmap, a signed 32-bit offsets
buffer, and an opaque data buffer. Offsets start at zero and include the
terminal byte count. Nulls, present empty Binary values, and hidden slots
under null Structs each add zero bytes. Their visibility and validity
retain the logical distinctions. A zero-row Binary node writes one zero
offset and empty data. Every List uses the existing canonical prefix sums.

The planner checks field, depth, row, slot, and metadata limits before
the corresponding expansion. The Binary planner checks the signed offset
extent and the cumulative padded body cap before flattening or packing
the bytes. The stream checks the batch budget before serializing the
Schema. The shared packer emits canonical aligned buffer descriptors and
zero padding.

`emit_wire` certifies the actual Schema and ordered frame construction
and strict same-profile readback under the supplied limits. It retains
one native RecordBatch for each input observation, including explicit
zero rows, and exact terminal EOS. Schema-only streams keep their supplied
declaration. `binary_window` certifies both canonical offset words and
the corresponding exact bytes in the planned Binary buffer.
The runtime comparison checks ordered fields, explicit row counts,
and typed logical values, including the distinction between a null
and a present zero-length byte string.

The scope is ordinary opaque Binary and the shared recursive primitive
and container layouts. Signed and Boolean/signed writer entry points
keep their existing admission and behavior.

## Verification

~~~sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-binary-writer-oracle/Axioms.lean
python3 scripts/arrow-recursive-binary-writer-oracle/check.py
~~~

The pinned PyArrow oracle uses the recursive Binary reader fixtures as
independent logical inputs. It checks the emitted schema and rows with
PyArrow, then independently inspects every original descriptor, bitmap,
signed offset, byte window, primitive payload, padding region, and exact
EOS. It includes nullable and required nested Binary fields, hidden
descendants, a physical zero-row batch, a schema-only carrier, a body at
the exact byte cap, and typed resource and value refusals.

[Fixture pins](../../../scripts/arrow-recursive-binary-writer-oracle/fixtures.json)

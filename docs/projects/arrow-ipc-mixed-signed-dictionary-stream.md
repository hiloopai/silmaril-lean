# Mixed Arrow IPC streams with signed dictionary widths

`Dictionary.Stream.Mixed.Signed.read` admits flat, uncompressed V5 streams
with at least one plain value field and one Utf8 dictionary field. Plain
fields remain Utf8 or signed Int32. Each dictionary independently declares
signed Int8, Int16, Int32 or Int64 indices and has one full base per
distinct ID before records or EOS. An omitted index type follows the
Arrow default of signed Int32.

The reader uses the existing frame, row, entry, and dictionary lifetime
checks. Dictionary fields use two descriptors. The value descriptor has
exactly the schema width in bytes times the row count. The bitmap has
exactly the logical bitmap length, or is omitted for an all-valid column.
Alignment padding can appear between descriptors. The body and wire caps
bound all payload bytes. Each record charges its structural work plus
its row count times the schema width and the summed dictionary index
widths in bytes before decoding any field.

A single little-endian decoder sign-extends each complete wire word into
Lean `Int`. Valid nonnegative indices are looked up in the base bound to
the schema ID. Negative or out-of-range indices report their exact value
and row. The observation distinguishes null indices from valid indices that
select a null dictionary cell. Completed batches survive a later failure,
whose reported position includes the post-Schema frame ordinal, absolute
offset, and field position where applicable.

The wire theorems identify each original field span and its width,
prove signed word recovery and exact expansion, and account for the
first error in field and frame order.
[Public theorems](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Signed/Thms.lean)

PyArrow 26.0.1 produces and independently reads the pinned six-column
stream, which mixes all four widths, uses Int8 index 127 and Int16
indices 256 and 257, and includes a zero-row batch. A labeled mutation
at byte 4320 sets a live Int64 index to 2³². PyArrow validation and the
native reader reject the value while preserving earlier observations.
The native controls also cover both signed endpoints at every width,
Int64 endpoint refusals, hidden null payloads, exact descriptor lengths,
and work limits.
[Producer and oracle](../../scripts/arrow-ipc-dictionary/fixtures.py)

## Checked writer

`Dictionary.Stream.Mixed.Signed.Writer.emit` takes caller-ordered fields
and record columns, a full base for each dictionary ID, and a permutation
of those IDs for the base frame order. The dictionary indices are supplied
as nullable Lean `Int` values. Before serialization, the writer checks
signed representability for the declared width and looks up each live
index in its own base. It also checks shape, nullability, UTF-8 offsets
and shared limits, including the reader's width-dependent record work.

The encoder writes the entire signed word at the selected width. The
index word theorem proves that every representable value fits and
decodes to the same integer. Successful output recovers the declared
schema widths, original signed slots, ordered bases and exact typed
batches through the public reader and EOS.
[Writer theorems](../../Silmaril/Formats/Arrow/Dictionary/Stream/Mixed/Signed/Writer/Thms.lean)

PyArrow 26.0.1 reads the native writer fixture and compares its records
against the independent producer fixture above. The oracle also checks
base order, frame extents and the exact width-specific dictionary buffer
lengths. Native tests include a 129-entry base where index 128 exists
but exceeds the signed Int8 wire range.

The 4,800-byte `mixed-signed-dictionary-writer.arrows` has SHA-256
`32b1707955c9bd112a310c49ba2ea66c28c9a1085e83284f80695a7863db5207`.

```sh
lake build arrow_ipc_metadata_tests
mkdir -p /tmp/arrow-signed-writer-fixtures
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/arrow-signed-writer-fixtures
python -I tests/formats/arrow-ipc/read_writer_fixtures.py /tmp/arrow-signed-writer-fixtures --streams
```

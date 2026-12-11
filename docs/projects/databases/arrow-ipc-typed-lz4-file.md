# Bounded indexed Arrow V5 files with typed LZ4 dictionaries

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.readIndex` opens
a little-endian flat V5 file with plain UTF-8 and signed Int32 fields and
one full UTF-8 or signed Int32 dictionary base for each distinct schema
ID. Dictionary indices use the existing signed or unsigned 8-, 16-, 32-
or 64-bit layouts. Each data message selects BUFFER/LZ4_FRAME. Buffer
descriptors admit empty buffers, the `-1` literal sentinel and an exact
LZ4 frame with zero or one independent block. The file profile covers
full bases only. [Definitions][defs] · [Checked frame profile](arrow-ipc-lz4-frame.md)

The matching writer assembles canonical files with full bases followed by
caller-ordered records and matching Schema features.
[Indexed writer](arrow-ipc-typed-lz4-file-writer.md)

The file specification requires its footer Schema to match the embedded
opening Schema. It recommends putting footer descriptors in physical
order and explicitly allows initial dictionary blocks to occur after
records. The reader checks both normalized schema copies, including the
compression feature. Each feature vector may be absent or empty, or may
contain the sole `COMPRESSED_BODY` value. PyArrow 26.0.1 omits both vectors
while marking the individual data messages BUFFER/LZ4_FRAME. Physical
block ranges are sorted for alignment, extent and overlap checks. The
original dictionary and record vectors govern base and record order.
[Arrow file specification][columnar] · [Schema features][schema] · [Message codec][message]

Opening reuses the typed file's wire, metadata, entry, row, dictionary
body and structural work checks. Before any expansion it reserves
cumulative padded physical body bytes, declared logical bytes and work
across both footer vectors. It charges the padded metadata payload,
physical body and descriptor count for the opening scan and selected
read, plus the declared bytes once. Per-body and per-buffer codec caps
retain their scope. The reader loads all validated bases before returning
the index. The immutable index uses each record's own allowance for
selected reads.

Malformed record body plans are retained as errors at their footer
ordinal and original file offset. They spend their physical and fixed
work allowance. Payload, checksum and typed slot errors surface on the
selected read. A failed structural header, base, or aggregate reservation
refuses index opening. Sequential observation stops at the first failed
record, while a later ordinal remains independently readable.

The Lean proofs recover the original footer and embedded schema,
nonoverlapping physical block ranges, the base selected by schema ID
and the logical field and index buffers for a selected record. The
physical provenance theorem identifies the exact source slice for each
logical descriptor and relates it to the checked LZ4 expansion. The slot
proof retains the original width-sized word and validity bit, including
the distinction between a null index and a live reference to a null
base cell. Sequential observation agrees with indexed reads throughout
its complete prefix and at its first failed ordinal. [Proofs][thms]

## Reproduce

PyArrow 26.0.1 produces and reads both pinned files with the same mixed
schema, bases and three batches. Actual compressed LZ4 blocks appear
in dictionary and record bodies. The independent replay compares all
expanded buffers with the corresponding uncompressed file. A labeled
relocation moves a record before the bases and swaps the first two
record-footer entries. Both PyArrow and the native reader follow footer
ordinal. Native controls also cover matching and mismatched features,
the exact cumulative limits, and both planning and decode failures in
the second record with the third still readable. [Native tests][tests] ·
[Producer and pins][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Axioms
lake build --wfail +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Axioms
make arrow-ipc-metadata-check
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Thms
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_file.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_file.py
[columnar]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/docs/source/format/Columnar.rst#ipc-file-format
[schema]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Schema.fbs
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs

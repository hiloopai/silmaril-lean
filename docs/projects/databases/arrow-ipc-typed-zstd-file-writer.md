# Bounded indexed Arrow V5 file emission with ZSTD

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.emit`
takes the existing indexed typed writer input and the typed stream's buffer
policy. It writes flat plain UTF-8 and signed Int32 columns alongside UTF-8
and signed Int32 dictionary values with signed or unsigned 8-, 16-, 32- and
64-bit indices. One full base per distinct ID appears in schema order.
Records appear in caller order. The indexed reader uses the same bases at
every record ordinal. [Writer][defs] · [Indexed reader](arrow-ipc-typed-zstd-file.md)

Both Schema copies use the same payload and advertise `COMPRESSED_BODY`.
Every dictionary and record block has BUFFER/ZSTD metadata and descriptors
measured from the padded encoded body. The footer lists the exact block offsets and extents. The shared indexed
assembler writes full bases first, then records, then EOS before the footer.
[Indexed assembly][assembly] · [Arrow file format][ipc]

The codec uses the typed ZSTD stream writer's policy. Empty descriptors
occupy no bytes. The literal policy uses the signed `-1` sentinel for
nonempty buffers. The uniform-run policy selects a single RLE block for
uniform data within the 128 KiB block cap when it saves padded bytes.
The frame is dictionary-free, single-segment and checksum-free, with a
four-byte content size equal to the window size. Other nonempty buffers
use literal sentinels. The selected frame must fit the reader's codec caps.
[Typed stream writer](arrow-ipc-typed-zstd-stream-writer.md) ·
[Bounded buffer encoder](arrow-ipc-zstd-buffer-writer.md)

The shared file planning checks layout work, schema IDs and typed packing.
The encoder checks matching base kinds, nullability, record shape and
live indices at their full signed or unsigned wire widths. Indexed
preflight reserves both Schema copies, the footer vectors, exact physical
wire and body bytes, and cumulative padded dictionary bytes. Bodies
share the reader's expanded byte, codec row and cell, block and frame
payload limits. Each body reserves two scans plus expansion work, matching
the indexed reader's opening and selected read. RLE has zero retained
history and entropy work. [Reader accounting](arrow-ipc-typed-zstd-file.md)

The roundtrip proof recovers the normalized schemas from their original
slices, exact footer extents, typed bases with original block witnesses,
original optional indices and typed expanded batches. Indexed and
sequential views agree at every ordinal. The checked record and base
witnesses connect the original physical descriptor spans to logical
buffers, distinguishing null indices from live references to null cells.
Successful emission checks the public indexed reader against the expected
observations. [Proof interface][thms]

PyArrow 26.0.1 reads the pinned file and independently expands type-1 RLE
blocks in a UTF-8 dictionary base and the plain Int32 record data. The
oracle checks both schema copies, footer extents and all logical buffers
against the existing pinned uncompressed typed file. Both readers check
original indices, nulls and values over two batches, including an empty
batch. Native controls check exact and one-under caps, including the
same indexed work refusal in the writer and reader.
[Native controls][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-file-fixtures /tmp/typed-zstd
python3 -I scripts/arrow-ipc-dictionary/typed_zstd_file_writer.py /tmp/typed-zstd
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Writer/Defs.lean
[assembly]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Compressed/Writer/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Zstd/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_zstd_file_writer.py
[ipc]: https://arrow.apache.org/docs/format/Columnar.html#ipc-file-format

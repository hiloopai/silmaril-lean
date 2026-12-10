# Checked Arrow IPC ZSTD buffer emission

`Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.emit` encodes an
ordered list of Arrow BUFFER/ZSTD inputs into one padded body and its
physical descriptors. Offsets are eight-byte aligned and descriptor
lengths exclude padding. A caller pairs the result with IPC metadata.
[Encoder][writer] · [Arrow Message schema][message]

| Input | Wire representation |
| --- | --- |
| `.empty` | Zero-length descriptor with no prefix |
| `.literal bytes` | Signed little-endian `-1` followed by the input bytes |
| `.raw bytes` | Expanded length and one ZSTD frame with a last raw block |
| `.run byte count` | Expanded length and one ZSTD frame with a last RLE block holding one byte |

Both frame forms are single-segment, dictionary-free standard frames with a
four-byte Frame_Content_Size and no checksum. The declared content size is
also the window. The raw block accepts 1 through 131,072 bytes. The RLE
form accepts 14 through 131,072 copies of one byte and encodes them as a
13-byte frame before the Arrow prefix. It uses the RFC's type-1 block.
This profile emits only raw and RLE blocks inside a frame.
[RFC 8878 frame header][header] · [Block format][blocks]

Preflight checks the signed 64-bit extent domain, maximum block size,
window cap and source representation. It caps physical bytes including
padding, expanded bytes, ZSTD frame bytes, per-buffer materialization,
descriptor count and aggregate block headers. The work charge counts one
unit per descriptor plus physical, expanded and frame bytes. A single raw
or RLE block has zero retained-history visits and zero entropy table work.
All sizes are checked before materializing the encoded pieces and
expanded buffers. The public body expander shares the decoder and
budget checks used by existing batch, stream and file readers.
[Public expander][expander] · [Existing ZSTD reader](arrow-ipc-zstd.md)

`piece_size` identifies the exact preflight wire size. `emit_sound`
establishes that a successful emission passed preflight and the public
expander returns the intended encodings and logical bytes. The checked
writer performs this readback before returning success.
`Readback.packed` proves the padded descriptor layout and
`Readback.buffer_at` relates the original encoded span and exact
expanded buffer to the same caller ordinal. [Proof interface][thms]

The native fixture builds a test-only Int32 V5 stream from all four
buffer forms. It advertises `COMPRESSED_BODY` and sets the batch codec
to ZSTD with method BUFFER. PyArrow 26.0.1 reads the exact rows with nulls
and both Int32 endpoints. Its codec also independently expands the raw
and RLE frames. The oracle checks the SHA-256, descriptor extents,
prefixes, zero padding and frame headers. Native tests include exact and
one-under byte, window, block and work caps and a malformed descriptor
control. [Native tests][tests] · [PyArrow oracle][oracle]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Thms
.lake/build/bin/arrow_ipc_metadata_tests --write-stream-fixtures /tmp/arrow-zstd-writer
python3 -I scripts/arrow-ipc-dictionary/zstd_buffer_writer.py /tmp/arrow-zstd-writer/zstd-buffer-writer.arrows
```

[writer]: ../../../Silmaril/Formats/Arrow/BodyCompression/Zstd/Writer/Defs.lean
[expander]: ../../../Silmaril/Formats/Arrow/BodyCompression/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/BodyCompression/Zstd/Writer/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/BodyCompression/Zstd/Writer/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/zstd_buffer_writer.py
[message]: https://github.com/apache/arrow/blob/apache-arrow-26.0.1/format/Message.fbs
[header]: https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1
[blocks]: https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.2

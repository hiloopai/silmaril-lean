# Bounded Arrow V5 BUFFER/ZSTD streams

`Silmaril.Formats.Arrow.BodyCompression.Stream.read` accepts an immutable
`KBytes` carrier with modern continuation framing, one bodyless little-endian
V5 Schema for flat signed Int32 and Utf8, zero or more BUFFER/ZSTD RecordBatch
messages, and an eight-byte EOS at the end of the carrier. The Schema can
signal `COMPRESSED_BODY`. The standalone batch decoder supplies the checked
validity, value and offset interpretation and the same dictionary-free
single-frame Zstd profile. The ordinary Arrow stream reader still returns its
compression refusal. Flat typed dictionary streams have a separate
entry point. [Typed dictionary streams](arrow-ipc-typed-zstd-stream.md) ·
[Standalone batch profile](arrow-ipc-zstd.md) ·
[Arrow IPC at the 26.0.1 source pin][arrow]

A successful schema opening returns a trace of completed records in wire
order, with their frame offsets, padded metadata lengths, row counts and
ordered nullable columns. An explicit empty record occupies one batch slot.
The trace ends at exact EOS or at the first record or framing failure. A
failure carries its zero-based record ordinal, absolute frame start, and
typed cause. The cause distinguishes envelope and body failures from the
original record decoder's metadata, buffer and column errors. Schema-only
streams require EOS. File, dictionary and writer APIs are outside this slice.

The cached wire length is checked against `wireBytes` (64 MiB by default)
before checking the carrier's byte-tree representation. The Schema is
parsed once. The stream shares one remaining budget for rows, cells,
expanded bytes, compressed input materialized as lists, Zstd block headers,
history visits and entropy work. It passes the remaining caps into batch
preflight. Preflight checks the current record's charges before any expansion
or column allocation, then the reader debits the charges once on successful
publication. Per-message IPC extents, per-buffer materialization, Zstd window
and per-block command caps retain their scopes. History and entropy are
the conservative charges defined by the standalone batch preflight.
[Definitions][defs]

`read_sound` relates the executable trace to the original Schema and
contiguous record intervals, exact metadata and body slices, typed batch
observations, and exact EOS or failure position. `TraceWire.bounds` relates
the whole completed prefix to the initial batch-count and seven aggregate
budgets. [Theorems][thms]

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Arrow.BodyCompression.Stream.Thms +Silmaril.Formats.Arrow.BodyCompression.Stream.Tests arrow_ipc_zstd_resource
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-ipc-zstd/StreamAxioms.lean
python3 -m pip install pyarrow==26.0.1 flatbuffers==25.12.19
python3 -I scripts/arrow-ipc-zstd/check_stream.py /tmp/arrow-ipc-zstd-stream
```

The native oracle compares three PyArrow-written compressed batches,
including an explicit empty batch, against PyArrow readback. It independently
checks frame extents and budget charges. A separate two-record carrier with
two raw Zstd blocks per record exercises the shared history cap. The controls
cover truncated metadata, body and EOS, bytes after EOS, a late bad descriptor
prefix, and exact and exceeded aggregate limits. [Oracle][oracle]

| Carrier | SHA-256 on the tested Linux wheel |
| --- | --- |
| PyArrow Zstd | `745b184b711f3b79b49be5d56c6aa259389f820837f4102a70bc45dbf7d3eb3a` |
| PyArrow uncompressed | `270794cad58b38cd60561418e53cb8765796620d90f894157e43494b734d9440` |
| Independent multiblock | `504fdaa83c0cffb58259dd34be1653ee49df3ca0a7add7ba59c52645cef49656` |

[arrow]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs
[defs]: ../../../Silmaril/Formats/Arrow/BodyCompression/Stream/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/BodyCompression/Stream/Thms.lean
[oracle]: ../../../scripts/arrow-ipc-zstd/check_stream.py

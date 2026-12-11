# Bounded linked LZ4 raw-block history

`Compression.Lz4Raw.History` is the reusable prerequisite for dependent
LZ4_FRAME blocks. It keeps the standard 64 KiB suffix of the concatenated
decoded history and current output. A match copies from that joined source,
so matches may cross the previous block boundary and overlap bytes emitted
by the current match. Stored blocks contribute their bytes through the same
`advance` operation.

The profile accepts exact raw block bytes and caller-supplied compressed and
decoded limits. `decode` parses one block with the existing checked raw
grammar and expands it against `recent history`. `advance` returns the next
bounded history. Existing independent raw, one-block frame and independent
multi-block frame APIs are unchanged. This slice does not parse linked frame
flags, frame checksums or Arrow buffers.

`recent_length_le`, `advance_length_le` and `expand_cross_block` expose the
history size and joined-source contract. The native regression exercises a
genuine cross-block match followed by an overlapping match from the evolved
history. The next slice will add a checked linked frame envelope and aggregate
block/work accounting.

## Reproduction

```sh
lake build --wfail +Silmaril.Formats.Compression.Lz4Raw.History.Thms parquet-flat-scan-regression
.lake/build/bin/parquet-flat-scan-regression
```

The regression uses a prior stored byte and raw match bytes. The standalone
`liblz4` oracle in [raw-block reproduction](../../../scripts/lz4-raw-oracle/check.py)
remains the independent encoder/decoder pin. The existing unedited Arrow
PyArrow fixture is documented in [the independent-block profile](../databases/arrow-ipc-lz4-multi-stream.md)
and intentionally remains outside this raw-history prerequisite.

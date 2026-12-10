# Bounded Arrow V5 indexed LZ4 files with typed dictionary appends

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.readIndex`
opens flat little-endian V5 files with BUFFER/LZ4_FRAME dictionary and
record bodies. Plain fields and dictionary values may use UTF-8 or signed
Int32. Dictionary indices may use signed or unsigned 8-, 16-, 32-, or
64-bit layouts. Each declared ID has one full typed base followed by
optional typed appends in dictionary-footer order. [Entry point][defs]

The opening schema and footer schema must agree after normalization,
including the compression feature. Both may omit the feature or
advertise `COMPRESSED_BODY`. PyArrow 26.0.1 omits both feature vectors
and selects LZ4_FRAME in each compressed batch's metadata. Empty
descriptors and signed `-1` literal buffers use the shared IPC body
rules. An LZ4 frame can contain at most one independent stored or
compressed block. Linked blocks, multiple blocks, concatenation,
skippable frames and external dictionaries are outside this profile.
[Indexed LZ4 reader](arrow-ipc-typed-lz4-file.md) · [LZ4 frame checks](arrow-ipc-lz4-frame.md)

Original descriptor extents are checked in physical order. The shared
append traversal reads the dictionary vector in footer order. It
refuses an unknown ID, an append before its full base, a second full
dictionary for an ID or a mismatched update layout. It charges the
dictionary entry, decode, copy and physical byte allowances before
loading dictionary values. The LZ4 planner reserves two body scans and
the declared expansion across the two footer vectors. A record's
selected read has its own checked allowance. [Shared traversal][traversal]

Every record uses the final dictionary for its schema ID, including
when its physical position precedes all dictionaries. Proofs recover
the original schema, footer, block and descriptor slices, and their
decoded bases, appends and typed slots. A null index and a live index
selecting a null dictionary cell remain distinct in the recorded slots,
including live selections in required fields. The sequential prefix
agrees with direct indexed reads through the first refusal. A later
direct read can still use its own descriptor and allowance.
[Proof interface][thms]

PyArrow produces the pinned compressed file and reproduces the existing
uncompressed reference byte for byte. The oracle verifies genuine
compressed blocks in both typed update layouts and all four record
bodies, compares every logical buffer, and checks the final dictionary
and slot values in both files. A separately pinned synthetic relocation
moves an intact record ahead of all dictionaries and reverses the
two Int32 append descriptors in the footer. Native controls also check
a literal delta bitmap, later direct reads after a localized buffer
refusal, and exact and one-under limits. [PyArrow oracle][oracle] · [Native tests][tests]

```sh
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Thms
.lake/build/bin/arrow_ipc_metadata_tests
python3 -I scripts/arrow-ipc-dictionary/typed_lz4_delta_file.py
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Defs.lean
[traversal]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Compressed/Delta/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Thms.lean
[tests]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Delta/Tests.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_delta_file.py

# Indexed typed dictionary appends with linked LZ4

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.readIndex`
opens bounded little-endian Arrow V5 files with plain UTF-8 and signed Int32
fields, UTF-8 or signed Int32 dictionary values, and the existing signed and
unsigned 8-, 16-, 32- and 64-bit index layouts. It checks both normalized
schemas and absolute file block extents. Each declared ID has one full base
followed by type-correct append updates in dictionary-footer order. Duplicate
full dictionaries are refused. Each record uses the final dictionaries even
when its physical bytes precede the bases and appends. [Definitions][defs] ·
[Strict indexed append profile](arrow-ipc-typed-lz4-file-deltas.md)

The same file-wide reservation covers all dictionary and record bodies.
Opening charges padded physical body bytes, both fixed scans, declared
expansion, and the counted codec work of encoded payload bytes, expanded
bytes and data blocks. Envelope scanning uses the same mode dispatch and
block fuel as expansion. Typed base and append decoding happens at opening.
Records expand on selection under their reserved allowances, so a sequential
pass is bounded by the same reservation. Each repeat direct read uses that
record's fixed allowance. A malformed record plan is retained with its
original offset and ordinal. A successfully planned record can still refuse
on payload decoding or typed validation. Sequential observation stops at
the first record refusal, and later ordinals remain independently readable.
Codec quota exhaustion during reservation refuses opening.

The counted codec admits the existing dictionary-free linked and independent
LZ4_FRAME modes, including stored blocks, checksums supported by the
underlying decoder, empty descriptors and the signed `-1` literal sentinel.
The linked history is local to an individual frame. Reader defaults include
64 MiB cumulative physical bodies, 64 MiB cumulative expanded bytes, and
4,096 data blocks under a separate 128 MiB codec work allowance. Typed file,
per-body and per-buffer checks also apply. External codec dictionaries and
concatenated or skippable frames are outside this profile.
[Codec and layout profile](arrow-ipc-typed-linked-lz4-file.md)

`Index.update_exact` and `Index.readBatchAt_exact` relate observations to
the original footer ordinal, checked message and body. `Index.readBatchAt_slot`
relates the validity bit and full-width index to a cell in the per-ID footer
fold, distinguishing a null index from a live index selecting a null cell.
`Index.final_appended` identifies the cell sequence as the full base followed
by the append cells in footer order. `Index.observe_indexed` and
`Index.observe_failure` relate direct reads to the sequential prefix and
first refusal. [Lean laws][thms]

## Reproduce

PyArrow and Arrow C++ 26.0.1 regenerate and read the original unedited producer
file and its plain companion. The producer emits independent one-block
frames, including compressed blocks in all three appends and all four records.
The existing reordered pin reverses the two Int32 appends in the dictionary
footer and places a record before its bases. The new, labeled control derives
from that reordered pin by clearing the block-independence flag and recomputing
the header checksum on every frame except those in the last physical record.
The control retains all payloads, metadata and extents. PyArrow reads both
footer orders and checks the final dictionaries, original indices and rows.
Each altered frame has one block. A separate pinned liblz4 v1.10.0 oracle
exercises real prior-block history from a stored block and current overlap.
[Producer][producer] · [Control and new pin][control] ·
[Linked history oracle](../formats/lz4-linked-frame.md)

The native suite checks both modes, reverses same-ID append slots via the
relocation, and exercises exact and one-under limits on the mixed-mode
control. Its exact caps are 2,880 physical body bytes, 9,934 expanded bytes,
24,385 structural and expansion work units, and 44 blocks with 12,312 codec
work units. It checks a localized linked-header checksum refusal and direct
access to a later record.

Run the Python commands with the pinned PyArrow 26.0.1 environment active.

```sh
python -I scripts/arrow-ipc-dictionary/typed_lz4_delta_file.py
python -I scripts/arrow-ipc-dictionary/typed_lz4_linked_delta_file_control.py
python3 scripts/lz4-linked-frame-oracle/check.py
lake build --wfail arrow_ipc_metadata_tests +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Axioms
make arrow-ipc-metadata-check
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Delta.Thms
```

[defs]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Linked/Delta/Defs.lean
[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Linked/Delta/Thms.lean
[producer]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_delta_file.py
[control]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_linked_delta_file_control.py

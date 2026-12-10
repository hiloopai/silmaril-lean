# Opt-in linked LZ4 typed dictionary files

`Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.readIndex`
opens the existing bounded indexed V5 mixed UTF-8/Int32 dictionary file profile
with one full base per schema ID. It reuses the footer and absolute block checks
from the indexed reader and dispatches each BUFFER/LZ4_FRAME buffer by its actual
frame mode. Independent blocks use the existing path. Linked blocks use the
bounded dictionary-free 64 KiB history decoder. Empty buffers and the signed
`-1` literal sentinel retain their existing meanings. Dictionary replacements and
file writers remain outside this entry point.

The index charges one cumulative physical body, declared expansion, structural
work and linked-frame block/work quota while opening all bases and planning all
records. A selected record consumes its reserved allowance. The strict indexed
LZ4 reader and its refusals are unchanged. Accepted observations retain the
footer ordinal, original descriptor offset and checked body slice. The linked
profile is opt-in through its separate namespace and does not alter stream or
file dispatch elsewhere.

The public laws in [the checked header][thms] relate a successful base or record
to its original footer descriptor and exact IPC body span. `base_exact` resolves
the typed full base by schema ID. `readBatchAt_exact` and the observation laws
preserve footer order and the first selected error. The body relation records the
successful counted linked/independent expansion against the original block slice.

## Independent evidence

PyArrow 26.0.1 produces the pinned compressed file and its uncompressed reference.
The producer's frames advertise independent blocks, which is checked by the
existing [file oracle][oracle]. The separately labeled [linked file control][control]
clears only the independent flag, recomputes each frame-header checksum, and is
read back by PyArrow with equal batches. This control exercises linked dispatch
interop but does not claim a cross-block history reference. Genuine cross-block
history remains covered by the separate liblz4 oracle in
[`lz4-linked-frame-oracle`][history]. Existing fixture bytes are unchanged.

```sh
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4_file.py
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4_linked_file_control.py
python3 scripts/lz4-linked-frame-oracle/check.py
lake build --wfail arrow_ipc_metadata_tests
.lake/build/bin/arrow_ipc_metadata_tests
lake build --wfail +Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Axioms
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked.Thms
```

[thms]: ../../../Silmaril/Formats/Arrow/Dictionary/File/Mixed/Values/Lz4/Linked/Thms.lean
[oracle]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_file.py
[control]: ../../../scripts/arrow-ipc-dictionary/typed_lz4_linked_file_control.py
[history]: ../formats/lz4-linked-frame.md

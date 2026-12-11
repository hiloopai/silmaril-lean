# Opt-in linked LZ4 typed dictionary appends

`Mixed.Values.Lz4.Linked.Delta.read` composes the existing append-only typed
UTF-8/Int32 dictionary traversal with the linked LZ4 body profile. Full bases,
appends and records use the same cumulative physical, expanded, block and work
allowance. The strict delta reader and replacement, indexed-file and writer
profiles remain unchanged.

The delta traversal exposes each event at its active dictionary prefix. Later
appends therefore extend the named ID without changing earlier record slots.
`event_at` carries that active-prefix relation through the profile's counted
frame witness, and native tests cover base, record, append, record, EOS and the
aggregate zero-quota refusal.

The pinned PyArrow delta producer uses independent frames. Its exact hashes and
logical readback pass through `typed_lz4_deltas.py`. The separately labeled
`typed_lz4_linked_delta_control.py` clears only the independent flag and
recomputes LZ4 header checksums. PyArrow reads that control successfully. It
does not prove that a producer match uses prior history. The genuine history
evidence remains the independent liblz4 oracle from #7313.

## Reproduction

```sh
lake build --wfail arrow_ipc_metadata_tests \
  +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Axioms
.lake/build/bin/arrow_ipc_metadata_tests
lake env leanchecker --fresh \
  Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Thms
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4_deltas.py
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4_linked_delta_control.py
python3 scripts/lz4-linked-frame-oracle/check.py
```

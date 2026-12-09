# Opt-in linked LZ4 typed dictionary replacements

`Mixed.Values.Lz4.Linked.Replacement.read` composes the existing bounded
typed UTF-8/Int32 replacement traversal with linked and independent LZ4 frame
dispatch. Full bases, replacements, permitted appends and records share one
cumulative physical, expanded, block and work allowance. The strict
replacement reader, indexed files and writers remain unchanged.

The profile-specific `event_at` theorem exposes the replayed active snapshot
at each accepted event. `dictionary_stable` preserves earlier generation
observations under later lifecycle events. Native coverage uses the pinned
base → record → replacement → record stream, then checks EOS and aggregate
quota refusal.

The original PyArrow 26.0.1 replacement producer uses independent frames. Its
hash-pinned readback passes through `typed_lz4_replacements.py`. The separately
labeled linked replacement control clears only independent flags and recomputes
header checksums. PyArrow reads that control successfully. The genuine
cross-block history evidence remains the independent liblz4 oracle.

```sh
lake build --wfail arrow_ipc_metadata_tests \
  +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Axioms
.lake/build/bin/arrow_ipc_metadata_tests
lake env leanchecker --fresh \
  Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Thms
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4_replacements.py
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4_linked_replacement_control.py
python3 scripts/lz4-linked-frame-oracle/check.py
```

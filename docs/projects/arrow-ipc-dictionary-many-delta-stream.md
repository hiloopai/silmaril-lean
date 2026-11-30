# Checked Arrow IPC append-only streams with multiple dictionaries

`Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.read` is the opt-in
append-only reader for the nonempty, bounded list of flat Utf8 dictionary
fields with distinct signed IDs and signed Int32 indices. It uses the
[strict dictionary list profile](arrow-ipc-dictionary-many-stream.md)
for Schema and the full base for each declared ID, in any base arrival
order. Once the bases are complete, a delta can append to its active ID
before or between records. A post-base full DictionaryBatch is refused as
a replacement. [Reader](../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Delta/Defs.lean)

The trace preserves the original bases in arrival order and the following
append and record events in wire order. Each record retains its nullable
indices and expanded values in schema order. An append updates only its
named dictionary, and every record uses the dictionaries at its frame.
The first refusal reports its zero-based post-Schema ordinal and absolute
byte offset alongside the completed prefix. EOS must end the input.

The profile shares the strict reader's wire, field, metadata, body, entry,
row, record and work limits. The delta count is a separate shared cap.
Base admission and record layout use the same checks as the strict reader.
A delta debits its new entries against the remaining global entry capacity.
It also charges `1 + 6n` for a frame and ID scans at schema width `n`, plus
the new size of the affected dictionary for decoding and the possible
array copy. The single-ID delta decoder checks these limits before it
decodes the append body. All updates and records share one work budget.

The wire theorem connects every completed event to the original frame
and its byte boundary. The reference replay proves that a record uses
only preceding updates. Replay through later appends preserves its
valid indices and expanded values. The runtime snapshot update also
proves equality of every lookup at another ID.
[Theorems](../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Delta/Thms.lean)

Pinned PyArrow 26.0.1 produces the original stream, with append frames for
IDs 0 and 1 at different record boundaries and a third, stable dictionary.
The oracle retains all batches through EOS and verifies their individual
dictionary snapshots. It labels the replay with permuted base frames and
the mutation that tries a future index before ID 1's delta. The fixtures
use nonnegative IDs for PyArrow interoperability. In the earlier writer
probe PyArrow 26.0.1 refused ID `-1` even though the checked Lean reader
accepted it. [Producer and replay](../../scripts/arrow-ipc-dictionary/fixtures.py) ·
[Fixture hashes](../../scripts/arrow-ipc-dictionary/SHA256SUMS) ·
[Native tests](../../Silmaril/Formats/Arrow/Dictionary/Stream/Many/Delta/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Axioms arrow_ipc_metadata_tests'
lake env leanchecker --fresh Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Thms
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
python -I scripts/arrow-ipc-dictionary/fixtures.py
```

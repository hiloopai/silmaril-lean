# Checked Arrow IPC multi-dictionary replacements

`Dictionary.Stream.Many.Replacement.read` reads uncompressed V5 streams with a
bounded, nonempty list of flat Utf8 dictionary fields with signed Int32 indices
and distinct IDs. Each ID must receive one full base before the first update,
record or EOS. Base frames can arrive in any order. After the bases, an append
extends its dictionary without advancing the generation. A full update requires
the Schema's `DICTIONARY_REPLACEMENT` feature and starts the next generation for
that ID. The new dictionary can be smaller or empty.

The checked trace includes original bases in frame order, updates in wire
order, and typed records with their original indices and generation numbers in
schema order. Indices address the dictionary active at the record frame.
The trace ends at exact EOS or the first refused frame, with its post-Schema
ordinal and absolute byte offset. Index failures also identify the ID and row.

The reader shares the many-field wire, metadata, layout, row and work checks.
The active entry budget spans IDs and credits only the replaced dictionary's
retired entries. The cumulative decoded entry budget receives no credit.
Both kinds of updates consume the shared update count and charge work for the
target's old and incoming entries. The generation cap applies separately to
each ID. The strict and append-only entry points retain their existing profiles.

The Lean theorems in `Dictionary.Stream.Many.Replacement.Thms` link each accepted
event to its original frame and budget transition. They show that the ordered
typed observation agrees with ID-keyed replay of the preceding events, an
update leaves other IDs unchanged, and an observed record is independent of
later updates.

## PyArrow fixtures

PyArrow 26.0.1 produces `many-dictionary-replacements.arrows` with three
nonnegative IDs, a shrinking and an empty replacement of ID 0, and appends
to IDs 0 and 1. Its producer omits the replacement feature, so this reader
refuses the first replacement at post-Schema ordinal 4 and offset 1264.
`many-dictionary-replacements-advertised.arrows` is a labeled mutation of
the Schema to advertise the feature. Its post-Schema bytes are unchanged.
Both streams are independently replayed by PyArrow, which verifies the
original dictionaries, typed values and nullable indices after reading
through EOS. The oracle also mutates a record index to address a retired
entry and verifies that PyArrow rejects it with full batch validation.

From the repository root with PyArrow 26.0.1 installed:

```sh
python scripts/arrow-ipc-dictionary/fixtures.py
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
```

# Strict recursive Arrow V5 Binary streams

`Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.read` reads a modern
little-endian V5 Schema, zero or more ordered RecordBatches, and exact
EOS. It accepts ordinary Binary with signed 32-bit offsets alongside
Boolean, signed Int32 and Int64, List, and Struct. Each batch passes the
[checked Binary batch reader](arrow-recursive-binary-batch.md). The shared
stream reader owns envelope inspection, batch fuel, absolute cursor
progression, and the completed prefix.

`readTrace` retains each completed batch's original ordinal, frame
offset, metadata size, body length, and logical observation. An opening
failure returns the original typed schema error. After opening, the
trace ends at the first reached refusal or at EOS. Exact EOS exhausts
the original bytes. A missing or incomplete marker is an envelope
refusal, and trailing bytes are a terminal refusal at the EOS cursor.
At zero remaining batch fuel, the reader still inspects the envelope
and can accept exact EOS.

The shared recursive row traversal uses the checked validity, ancestor
visibility, and List windows. It indexes physical leaves before
projecting rows. A visible valid Binary slot reaches the same opaque
byte window checked against the original frame, including a present
empty window. Null cells and hidden descendants contribute no visible
bytes. The reader checks each complete logical observation against its
original declaration before constructing typed Events.

`Binary.Stream.Events.readProjected` uses the common Arrow Events
projection. Selection is positional and supports ordering, repetition,
and zero width. Every original field is decoded before a view is applied.
A physical zero-row RecordBatch still has one batch event. A width-zero
view retains the original count of each batch, and a schema-only stream
retains its declaration and EOS.

`readTrace_wire` ties the original declaration and ordered cursor chain
to the single-frame layout and logical observations. `ReadWire.batch_at`
links each Events batch to the checked original frame at the same
ordinal and identifies its projected rows and count. `ReadWire.failure`
ties the original typed cause to the end of the completed prefix, even
after selection. `ReadWire.eos` certifies the original terminal marker
and exact end. The signed and Boolean/signed entry points use the same
shared reader with their existing batch observers.

The profile reads uncompressed ordinary Binary streams. Writing,
cross-format conversion, compression, and other binary layouts are
outside its scope.

## Verification

~~~sh
lake build --wfail +Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-binary-stream-oracle/Axioms.lean
python3 scripts/arrow-recursive-binary-stream-oracle/check.py
~~~

Pinned genuine PyArrow inputs contain three original RecordBatches,
including one explicit zero-row batch, and a schema-only stream. The
independent wire inspection compares preorder descriptors, validity
and hidden windows, offsets and byte slices, exact frame boundaries,
and EOS. Five positional views exercise full, reverse, repeated,
Boolean-only, and empty output. Labeled controls check a late Binary
offset error before a later terminal error, a truncated body, missing
and short EOS, trailing data, exhausted batch fuel, and the original
opening error.

[Fixture pins](../../../scripts/arrow-recursive-binary-stream-oracle/fixtures.json)

# Checked Arrow IPC dictionary stream

`Silmaril.Formats.Arrow.Dictionary.Stream.read` reads a modern, uncompressed,
little-endian V5 stream with one top-level dictionary-encoded Utf8 field.
The Schema declares a signed 64-bit dictionary ID and signed Int32 indices,
including the IDL default when the index type is absent. The observation
preserves the field name, nullability and ordered flag. It retains the
dictionary entries, each record's nullable indices, and its expanded
nullable strings, in wire order and with empty records preserved.
[Arrow Schema and Message IDLs](https://github.com/apache/arrow/tree/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format)

The [delta append reader](arrow-ipc-dictionary-delta-stream.md) is a separate
entry point for streams that update the dictionary. The [two-dictionary
reader](arrow-ipc-dictionary-two-stream.md) accepts two distinct IDs.

After the Schema, exact EOS is valid immediately. Otherwise the first
message must load a non-delta dictionary for the declared ID. Every record,
including an empty or all-null record, requires that load. The reader
checks the ID before the delta flag on a decoded DictionaryBatch. A
subsequent non-delta batch with the same ID is a typed replacement refusal.
Schema features, additional fields, nested dictionaries, other index or
value types, compression, legacy framing, and IPC files are outside this
profile. [Reader](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Defs.lean)

The existing flat-layout checks validate the node and ordered buffer
descriptors. Index validity determines whether to look up a slot. A valid
index must be nonnegative and strictly below the dictionary length. A null
index and a valid index that selects a null dictionary entry both expand to
null, and the retained indices distinguish them. The field's nullability
constrains the index validity. Dictionary entries can themselves be null.
The dictionary uses checked signed 32-bit Utf8 offsets and the existing
UTF-8 decoder. [Physical column checks](../../../Silmaril/Formats/Arrow/Body/Defs.lean)

The wire-byte cap applies before parsing, including Schema and EOS. The
carrier admits checked trees of depth at most 32, with positive-length
children and at most 4096 bytes per leaf. The entry limit bounds the single
dictionary, and stream-wide row and record budgets count null rows and empty
records, respectively. The IPC metadata, body, and per-message row limits
also apply. The reader checks metadata before lifecycle and allocation
guards, and checks row and entry budgets before decoding the body.

An opening failure returns `OpenError`. After Schema, the trace retains
only completed messages. A terminal failure identifies the byte offset of
the first refused message or marker and its zero-based ordinal after Schema.
The initial dictionary occupies ordinal 0, and each completed record
consumes one ordinal. Success identifies a modern EOS marker whose eight
bytes finish the carrier. EOF in place of EOS is a truncation, and any
bytes after EOS trigger a trailing-byte failure.

`expand_reference` relates array lookup to list-based reference expansion,
including invalid indices. `read_wire` links the decoded dictionary and
indices to the original message and body spans and gives the expansion
equation for each completed record. `TraceWire.summary` states the
aggregate record and row bounds, failure ordinal, and per-record
observation. [Theorem headers](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Thms.lean)

The fixtures pin PyArrow **26.0.1** output for multiple and empty records,
nullable and empty dictionaries, a Schema-only stream, genuine delta and
replacement messages, and a narrower index width. The native test also
checks byte mutations for lifecycle, validity, offsets, bounds, truncation,
EOS and limits. Its ordinary-reader controls exercise dictionary refusal
and acceptance of the existing plain stream. [Fixture hashes](../../../scripts/arrow-ipc-dictionary/SHA256SUMS) ·
[Native tests](../../../Silmaril/Formats/Arrow/Dictionary/Stream/Tests.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Arrow.Dictionary.Stream.Thms arrow_ipc_metadata_tests'
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Formats/Arrow/Dictionary/Stream/Axioms.lean
(cd tests/formats/arrow-ipc/dictionary && sha256sum -c ../../../../scripts/arrow-ipc-dictionary/SHA256SUMS)
python3.14 -m venv /tmp/arrow-ipc-venv
/tmp/arrow-ipc-venv/bin/pip install --require-hashes -r tests/formats/arrow-ipc/requirements.txt
/tmp/arrow-ipc-venv/bin/python -I scripts/arrow-ipc-dictionary/fixtures.py
```

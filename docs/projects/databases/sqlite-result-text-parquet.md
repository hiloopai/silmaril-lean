# Ordered SQLite Int32 and TEXT results through annotated Parquet

`Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet` composes the materialized
[SQLite TEXT result adapter][sqlite-text] with the checked heterogeneous
[Parquet writer][writer] and [Events reader][reader]. Use the same two-column
descriptor for field names, required or optional layout, and physical order.
The bridge starts after SQL evaluation and produces Parquet bytes.

The [checked table projection](sqlite-projection-parquet.md) supplies this
bridge with two selected columns from a logical SQLite snapshot.

| SQLite storage | Parquet leaf |
| --- | --- |
| INTEGER in −2³¹ through 2³¹ − 1 | Physical INT32 using the signed Int32 decoder |
| TEXT tagged UTF-8 with a well-formed payload | Physical BYTE_ARRAY with STRING/UTF8 annotation |
| NULL at a nullable position | A null slot under the leaf's definition levels |

`encode` checks the source row cap and applies the existing SQLite storage,
width, nullability, narrowing and UTF-8 checks. It writes one uncompressed
PLAIN V1 group with one page per leaf. An empty result writes an explicit
zero-row group. The writer emits both modern LogicalType.STRING and legacy
ConvertedType.UTF8 and certifies the result through the annotated reader.

`readStream` checks the exact two-leaf descriptor before reading groups and
observes all footer groups in ordinal order, including explicitly empty groups.
The TEXT column must carry an admitted modern STRING or legacy UTF8 annotation.
When both are present they must agree. Each present value goes through the
strict full-payload UTF-8 decoder. The INT32 column uses the existing physical
signed INT32 interpretation. The reader admits the existing flat uncompressed
PLAIN V1/V2 page and level profile. `decode` flattens the completed observation
into the typed table and SQLite rows while preserving order and duplicates.
The full UTF-8 payload retains multibyte sequences, embedded NUL and present
empty text. [STRING annotation and decoding contract][string-reader]

The shared readback limits cover file bytes, footer and field admission,
group count, total rows, per-group rows, pages, chunks and value bytes.
Writer admission applies the same readback policy and requires distinct, nonempty,
NUL-free field names. Refusals include mismatched
fields, missing or incompatible TEXT annotations, malformed framing or UTF-8,
and unsupported page profiles or exceeded limits. A UTF-8 failure carries its
original group and logical slot. The reader returns an error instead of a
partial table when a later group fails. The scope is the caller's supplied
result order and materialized values. SQLite file writes, affinity coercions
and SQL ordering guarantees are outside this contract.

`decode_encode` proves that reading the emitted binary Parquet recovers the
same ordered typed table and original SQLite storage rows. `decode_toTable`
and `decode_reencode` prove that the imported SQLite rows reconstruct the
exact typed observation, including after a successful re-export with different
group cuts. `readStream_eos` ties the stream observation to the original checked
snapshot and its exact ordered schema at EOS. [Theorem header][thms]

The [oracle][oracle] uses CPython 3.13.5, SQLite 3.46.1 and PyArrow 26.0.1. It
reuses the landed SQLite fixture, including the full bytes around NUL, and
pins independently emitted INT32-first V1 and TEXT-first V2 files. Native Lean
reads their ordered groups, re-emits the SQLite observations, and PyArrow
checks the exact rows, both TEXT annotations and physical column order in the
returned files. A raw BYTE_ARRAY and a JSON-annotated BYTE_ARRAY exercise
annotation refusals. A one-byte mutation in the second group of the pinned
V2 file preserves its framing and gives an indexed invalid UTF-8 refusal.

```sh
roots='+Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Checks sqlite-result-text-parquet-regression'
make check CHECK_TARGETS="$roots"
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Readback \
  lake env lean tools/compiler-explorer/Replay.lean
SILMARIL_REPLAY_MODULE=Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Thms \
  lake env lean tools/compiler-explorer/Replay.lean
python3.13 -I tests/formats/sqlite-result-text-parquet/oracle.py
```

[sqlite-text]: sqlite-result-text.md
[writer]: ../../../Silmaril/Formats/Parquet/MixedV1Writer/FromIpc/WithTimestamp/Thms.lean
[reader]: parquet-timestamp-heterogeneous-events.md
[string-reader]: parquet-utf8-view.md
[thms]: ../../../Silmaril/Formats/Sqlite/ResultInterop/Utf8/Parquet/Thms.lean
[oracle]: ../../../tests/formats/sqlite-result-text-parquet/oracle.py

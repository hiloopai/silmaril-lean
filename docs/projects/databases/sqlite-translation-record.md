# DASL translation records for SQLite leaves

A v1 object proposes a set of translations inside one named artifact and
scope. The consumer selects a manifest and a typed body checker independently
of the object. The manifest fixes the provenance, required declarations,
profiles, source bytes and target references. A record can list the required
rows in any order. Every function ID must occur exactly once on both sides.

## Wire format

The canonical DRISL value is an array with three fields.

```text
["silmaril/translation-record/v1", [sha256, modelId, scopeId], [row, ...]]
row     = [decl, [witnessId, ...], [assumptionId, ...], status]
decl    = [functionId, kind, extent, profile, sourceBytes, targetRef]
extent  = [elfSymbolTableSection, symbolIndex, virtualAddress, fileOffset, byteCount]
profile = [sourceRepresentation, targetRepresentation, signature, abi, importState, effect]
status  = ["candidate"] | ["residual", [residualId, ...]]
```

IDs, kinds and profile entries are text. V1 supports the kind tags `pure`
and `buffer`. Source bytes are an inline DASL byte string in address order.
The field position supplies the role. The target field is a catalog reference
whose meaning is fixed by the consumer's typed resolver. The five coordinate
fields are unsigned 64-bit bit patterns carried by the DASL i64 atom. Values
above the signed maximum use their signed two's-complement spellings. Both
address spans are half-open and may end at 2⁶⁴. Each extent is nonempty and
its length equals the inline byte count.

The call graph codec supplies the provenance shape and lowercase SHA-256
check. Like #5507, this replay has an exact canonical byte fixture, a kernel
decode equality, and a separate whole-file digest premise. The #5507 graph
describes the `-O2` Open9 varint prefix with its own model and scope. The
mixed leaf fixture below describes the `-Og` X86.Ext image. The regression
checks both the distinct wire tags and the wrong-provenance case. The buffer
checker also rejects the real frame-using `-O0` `sqlite3Get4byte` body against
a matching manifest. [Call graph codec](../../../Silmaril/Formats/Dasl/CallGraph/Defs.lean) ·
[#5507](https://github.com/hiloopai/silmaril-lean/pull/5507)

`wireDecode?` recovers the proposal. `checkWire` also decides the
manifest and per-kind syntactic relation. Unknown tags, unresolved targets,
wrong provenance, changed declarations, extra or missing rows, duplicate
function IDs and residual rows fail that entry point. The witness and
assumption IDs are producer labels. The validator checks rows marked `candidate` against the manifest and the typed body relation.

## Lean replay

The generic interface proves that checked decode implies both the wire
equality and `Syntactic`. The ELF adapter resolves pure targets to existing
accumulator programs and buffer targets to the `get4` and `put4` recipes.
It checks the appropriate signature, SysV ABI, closed import state and
effect profile. The pure body uses the existing complete instruction decode
and IR matcher. The buffer body uses equality with the exact returning recipe.
[Generic interface](../../../Silmaril/Formats/Dasl/TranslationRecord/Thms.lean) ·
[ELF adapter](../../../Silmaril/Elf/TranslationRecord/Thms.lean)

A proof can apply the checked-wire theorem through the tactic.

```lean
  dasl_replay exportWire as record against manifest using Elf.TranslationRecord.sound
    decoded_by export_decodes
  case model => rfl
  case binding => exact actual_binding invoke digest
  case coverage => exact covered invoke
  case memory => exact ready
```

Here `decoded_by` supplies a kernel proof of the exact decode equality and
the tactic decides the remaining syntactic check with `decide +kernel`.
The shorter form decides the whole checked decode. Both leave the model,
artifact binding, scope coverage and per-invocation memory obligations as
proof goals. The selected interpretation and its row soundness theorem
determine the semantic claim. The pure claim is a first-return trace with
the full modeled frame. The buffer claim uses the addressed access trace
and includes its read or write and disjointness premises. Placement, initial
RIP, the stack slot, and the runtime memory guards remain part of the
machine contract.

`Semantics.Offers` fixes the full declaration (including profile and
source) and the typed target family. `within` gives inclusion in the
consumer's explicit semantic ceiling. `Relation.union_within` bounds
alternative claims in the same typed universe and under one common ceiling.
`Relation.compose_within` uses a common typed middle value and an explicit
law from the input ceilings to an output ceiling. Artifact co-membership, linking, and compatibility of invocations require their own witnesses.

The value-level replay uses `True` for model, binding and memory while proving
the same scope coverage. It proves the accumulator's flag-independent value
projection and the buffer recipe's endian data-path equality. The machine
replay proves a first-return execution under its invocation premises.
[Value-level replay](../../../Silmaril/Elf/Corpus/SqliteTranslationRecord/Checks.lean)

## Pinned mixed fixture

Both symbol records are in static table section 26 of SQLite 3.54.1 GCC
`-Og` `libsqlite3.so`, SHA-256
`2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6`.

| Function | Symbol index | VA and file offset | Bytes |
| --- | ---: | ---: | --- |
| `sqlite3_threadsafe` | 2854 | `0x1cb2e` | `b8 01 00 00 00 c3` |
| `sqlite3Get4byte` | 1294 | `0x29c41` | `8b 07 0f c8 c3` |

The host replay checks the digest, symbol records, unique executable
file-backed mapping and exact offsets, then regenerates and compares the
561 canonical DASL bytes. The kernel independently binds both executable
spans and file slices with the ELF byte oracle and reuses the existing
buffer symbol proof. The combined result is conditioned on the digest
identity and admitted runtime invocations. Its coverage is the two named
leaves. The fixture SHA-256 is
`18d8b9d725062d1eb15a4bae3313a3accc373d895cd1df30d0dfba64cc41f7f8`.

```sh
make check CHECK_TARGETS='+Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks'
python3 -I scripts/check-sqlite-translation-record.py --out /tmp/sqlite-leaves-v1.dasl
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Elf.Corpus.SqliteTranslationRecord.Replay \
  lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
SILMARIL_REPLAY_MODULE=Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks \
  lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

# SQLite one-byte varint ELF proof

The proof uses the existing unstripped SQLite 3.54.1 x86-64 Linux library built with
Debian GCC 14.2.0-19 at `-O2`. The archive and ELF identities are recorded in the
[compiler manifest](../../../corpus/sqlite/equivalence/native-compilers/manifest.json).
The file and ELF virtual offsets coincide for these spans.

| Pin | SHA-256 |
| --- | --- |
| Official `sqlite-amalgamation-3540100.zip` | `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9` |
| `corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped/libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| `btreeParseCellPtrNoPayload`, `[0x117b0, 0x117e2)` | `e51e80745b69d060c89aa80ab417ec3c4214e13adbdfd07eac96f6c677acdef0` |
| `sqlite3GetVarint` through the common return, `[0x10a40, 0x10a78)` | `98d4342657a0a7833bdc244b0593229a582dd13bd3a2938b1164e59500a35566` |

[Definitions and contract](../../../Silmaril/Elf/Corpus/SqliteOneByteVarint/Defs.lean) ·
[Public theorems](../../../Silmaril/Elf/Corpus/SqliteOneByteVarint/Thms.lean)

`firstReturn` begins with the caller at the supplied load bias in the modeled
read-only image of this file. The entry has a System V stack and readable saved
return word. RSI points to the cell and the byte at RSI+4 is backed, readable and
less than 128. RDX points to a writable 24-byte `CellInfo`. The private slot
`[RSP-8, RSP)` is writable and readable after the CALL writes its continuation.
The output and private slot are disjoint from each other, the input byte, the saved
outer return word and both executable windows. The addresses used for the input,
output and stack are bounded. The four bytes preceding the varint and the
`MemPage *` argument play no role in this compiled path.

| Order | Data access | Size |
| --- | --- | --- |
| 1 | Write the call continuation at RSP−8 | 8 |
| 2 | Read the input at RSI+4 | 1 |
| 3 | Write the zero-extended key at RDX | 8 |
| 4 | Read the call continuation at RSP−8 | 8 |
| 5 | Write zero payload length at RDX+16 | 4 |
| 6 | Write the null payload pointer at RDX+8 | 8 |
| 7 | Write cell size five at RDX+22 | 2 |
| 8 | Write zero local payload length at RDX+20 | 2 |
| 9 | Read the outer return word at the original RSP | 8 |

The exact data-event trace is attached to successfully decoded and executed
`Open9` steps. The final state has the popped outer stack, the saved return PC,
preserved callee-saved registers and the expected bytes of `CellInfo`. All other
memory outside the two write spans and all mapping metadata are preserved.

`file_codeAt` kernel-checks executable segment containment and exact file
bytes. `symbol_at` checks the two named local function symbols and that their
file windows start at those symbols and stay within their extents. The run checks each retired instruction at its biased PC, the immediate
displacement of the direct CALL, the callee's conditional branch to the common
return, the callee RET to the pushed continuation and the caller's first
return. The path has no dynamic symbol or PLT transfer. The ELF placement and
read-only mapping are supplied through `Placement` and `RoLoaded`. Dynamic
relocation application, live Linux loading and hardware adequacy are outside
the theorem. The standalone example uses two modeled executable windows at a
nonzero bias and an input mapping with exactly one readable byte.

## Semantic call-graph refinement

For every admitted execution of the pinned ELF, `firstReturnWithCalls` reaches the
outer first return and emits exactly one call observation. Its site is ELF VA
`0x117ba` in `btreeParseCellPtrNoPayload` and its target is ELF VA `0x10a40` at
`sqlite3GetVarint`. `callTrace_prefix` proves that every finite execution prefix
through that return has either the empty call list or that singleton list.
`observedCall_iff` identifies the site-target relation of those prefixes with
the singleton edge. [Call graph theorem statements](../../../Silmaril/Elf/Corpus/SqliteOneByteVarint/CallGraph/Thms.lean)

The observation model is sequential `Silmaril.X86.Open9` over a core and one
modeled memory. `Open9.step` exposes the successor state. The memory events at
the CALL expose its stack store. The adapter pairs each successful step with
its instruction from `MemEvent.open9Fetch`. For either modeled CALL form, it
records the pre-step and successor RIPs as site and target, subtracting the
same 64-bit load bias to recover ELF VAs. Jumps and returns emit no call
observation. `callTrace_iff_runsIn` establishes that each guarded Open9 run admits
this projection. Because fetch and step are deterministic, an arbitrary prefix
agrees with the projected run to the first return. The outer return guard uses
both the saved entry return PC and the entry RSP plus eight.
[Call observation definitions](../../../Silmaril/Elf/Corpus/SqliteOneByteVarint/CallGraph/Defs.lean)

The call theorem uses the ELF above, a common page-aligned `ET_DYN` bias with
each load extent bounded by `2^47` and file size at most memory size
(`Placement`), and file-backed reads and executable fetches at that bias for
the applicable read-only load spans (`RoLoaded`). At entry the caller RIP is
`bias + 0x117b0`, RSP is eight modulo sixteen, and the outer return word is
readable. The buffer and separation obligations are the `Entry` fields above.
In particular, `RSP ≥ 8`, `RSP + 8 < 2^64`, `RSI + 4 < 2^64`, and
`RDX + 24 ≤ 2^64` as natural address bounds. The only input byte used is the
readable byte below 128 at RSI+4. The private call slot and the write-only
`CellInfo` permitted by the contract suffice for the run.
[Entry contract](../../../Silmaril/Elf/Corpus/SqliteOneByteVarint/Defs.lean)

For the provisional `silmaril/call-graph/v1` contract, use the ELF SHA-256
above as the artifact identity, sequential Open9 as the model, and `Entry`
through the outer first return as the scope. The singleton characterization
reduces refinement to presence of site `0x117ba`, with either a finite target
set containing `0x10a40` or explicit open targets at that site. The result
covers the admitted one-byte slice. Other inputs, other SQLite control flow,
ELF loading and relocation behavior, and hardware adequacy are outside its scope.

## Replay

```sh
(cd corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped && sha256sum -c SHA256SUMS)
lake build --wfail +Silmaril.Elf.Corpus.SqliteOneByteVarint.Checks
for mod in Silmaril.Elf.Corpus.SqliteOneByteVarint.Defs \
  Silmaril.Elf.Corpus.SqliteOneByteVarint.Thms \
  Silmaril.Elf.Corpus.SqliteOneByteVarint.CallGraph.Defs \
  Silmaril.Elf.Corpus.SqliteOneByteVarint.CallGraph.Thms \
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.Run \
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.CallGraph \
  Silmaril.Elf.Corpus.SqliteOneByteVarint.Checks; do
  SILMARIL_REPLAY_MODULE="$mod" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit 1
done
```

The build prints the transitive axioms of the public theorems. The example checks
the singleton call at nonzero bias with a single readable input byte, using kernel
decision for the bounded memory witness.
[Example and axiom audit](../../../Silmaril/Elf/Corpus/SqliteOneByteVarint/Checks.lean)

The [GCC matrix replay](sqlite-varint-matrix-reuse.md) checks the one-byte path
on a second pinned ELF with different addresses and a different call immediate.

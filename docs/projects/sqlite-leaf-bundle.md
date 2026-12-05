# SQLite AMD64 leaf bundle

The bundle checks a named, finite inventory of SQLite 3.54.1 functions. It uses
the signature-indexed bodies, named interface, and pointwise module relation
from [typed module translation](module-translation.md). The source module
holds the observed slice at each slot. The target module holds a typed IR body
at each translated slot. Missing and unsupported rows stay visible in the
inventory, and all builds share the same declaration order, signature, ABI,
and frame. The closed-leaf profile requires an empty import list. The
[function-bag linker](function-bags.md) handles interprocedural wiring and
open ports. These leaves use the typed module interface and have no such wires.

| Logical ID | SQLite symbol | Signature and frame |
| --- | --- | --- |
| `sqlite.threadsafe` | `sqlite3_threadsafe` | Register state, return slot read |
| `sqlite.get4byte` | `sqlite3Get4byte` | Four readable bytes at RDI, result in EAX, return slot read |
| `sqlite.put4byte` | `sqlite3Put4byte` | ESI stored big endian to four writable bytes at RDI, return slot read |
| `sqlite.setlk-timeout` | `sqlite3_setlk_timeout` | Register state, return slot read |

| Pinned artifact | Translated | Missing | Unsupported |
| --- | ---: | ---: | ---: |
| GCC `-Og` shared object | 4 | 0 | 0 |
| GCC `-O2` shared object | 2 | 2 | 0 |
| GCC `-O0` shared object | 0 | 0 | 4 |
| GCC 14 `-O2 -fno-inline` ET_REL (optional input) | 4 | 0 | 0 |

The two buffer symbols disappear from the `-O2` static symbol table.
The `-O0` bodies have stack frames and remain in the manifest with their
extents and blockers. In `-Og`, the CFG for `sqlite3_setlk_timeout` has a
conditional branch with two distinct return sites. The `-O2` and ET_REL
versions use CMOV. The `-Og` threadsafe body exercises the straight-line
register checker. [Exact artifact pins](../../tools/sqlite-leaf-bundle/profile.json)

### Framed `-O0` bodies

The Lean checker also accepts three bodies for frame-pointer code:

- `RegisterBody.framed`: register operations inside the
  `push rbp; mov rbp, rsp` prologue and the `pop rbp; ret` epilogue, checked
  by the [standard-frame checker](x86-framed-leaf.md).
- `RegisterBody.spilled`: a [pinned spill rule](x86-framed-leaf.md#pinned-spill-bodies)
  whose result is observed in EAX, accepted when the slice is exactly its
  encoding. Of the three rules, only `setlkTimeout` has the register profile.
- `BufferBody.spilled`: the buffer rule's pinned spill encoding, with the
  rule's recipe IR as its data path. Buffer bodies otherwise take the
  `BufferBody.recipe` form, which still rejects the `-O0` slices.

`Silmaril.Elf.LeafBundle.Framed.Checks` rebuilds the gcc `-O0` build from the
host reader's inventory and offers every row as translated:

- `sqlite3_threadsafe` as `mov eax, 1` in a framed body;
- `sqlite3_setlk_timeout` as the spilled `setlkTimeout` rule;
- `sqlite3Get4byte` and `sqlite3Put4byte` as spilled buffer bodies.

Lean checks the bundle, derives each row's contract, including the threadsafe
result 1, and binds each row's bytes to the pinned shared object.

The replayed fixture still reports every `-O0` row as unsupported. Its
producer, profile and expected statuses are inputs of the
[SQLite replay ledger](../../tools/sqlite-replay-ledger/README.md), so
translating the rows there needs a new ledger baseline.
[Framed row checks](../../Silmaril/Elf/LeafBundle/Framed/Checks.lean)

## Producer and replay

```sh
python3 -IB tools/sqlite-leaf-bundle/check.py --out .lake/sqlite-leaf-bundle/checked
```

This builds the proposer and theorem headers with `--wfail`, runs the
proposer on each observed slice, reflects bundle acceptance in Lean, and
kernel-replays the new proof modules and concrete certificates. The default
profile also runs the negative cases and axiom audit.

An independent replay can consume a saved candidate. Its inventory comes from
the pinned ELF inputs again. Use a separate output directory for each run
whose evidence you want to retain.

```sh
python3 -IB tools/sqlite-leaf-bundle/check.py --propose-only --out .lake/sqlite-leaf-bundle/proposed
python3 -IB tools/sqlite-leaf-bundle/check.py \
  --candidate .lake/sqlite-leaf-bundle/proposed/candidate.json \
  --out .lake/sqlite-leaf-bundle/replayed
```

The host file reader checks the whole-file SHA-256, a unique sized
`STT_FUNC` definition in the static symbol table and its exact file span.
A linked symbol must agree with its executable, read-only PT_LOAD mapping.
The reader checks dynamic relocation-table targets and text-relocation flags.
For ET_REL, it computes the file span from the defining executable section
and conservatively skips translations in sections with relocation entries.
Ambiguous symbols and malformed ELF evidence fail ingestion. A producer may
abstain on any present row with an explicit reason. Unsupported outcomes
are reports of abstention, so they carry no impossibility theorem.

The optional ET_REL artifact uses the repository's pinned SQLite amalgamation.
The following command reproduced it on Debian 13 with GCC package
`14.2.0-19`, binutils `2.44-3`, and libc6-dev `2.41-12+deb13u4`.
The replay checks the resulting object against the exact SHA-256 in
`profile.json`.

```sh
bundle_object="$PWD/.lake/sqlite-leaf-bundle/sqlite3.o"
mkdir -p "$(dirname "$bundle_object")"
(cd corpus/sqlite && sha256sum -c upstream.sha256)
(
  cd corpus/sqlite/upstream/sqlite-amalgamation-3540100
  LC_ALL=C SOURCE_DATE_EPOCH=0 gcc -O2 -fno-inline -ffunction-sections -fdata-sections \
    -fPIC -m64 -march=x86-64 -mtune=generic \
    -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION=1 \
    -DSQLITE_MAX_MMAP_SIZE=0 -DSQLITE_DEFAULT_MMAP_SIZE=0 \
    -c sqlite3.c -o "$bundle_object"
)
python3 -IB tools/sqlite-leaf-bundle/check.py --et-rel "$bundle_object" \
  --out .lake/sqlite-leaf-bundle/checked-rel
```

## Adapter boundary

The full [DASL v1 replay and coverage report](sqlite-leaf-bundle-dasl.md)
uses the per-row entry point below.

Import `Silmaril.Elf.LeafBundle.Thms`. The per-row entry point is
`checkBody (signature : Signature) (slice : Slice) (body : Body signature) : Bool`.
`Slice` supplies the exact `Extent`, independently read bytes and the
relocation flag. `checkBody_sound` yields `BodySyntax` for every accepted
proposal. The register relation uses the independent full decode or the
ranked CFG partition, entry flag and edge checks. The buffer relation
checks the entire instruction encoding through RET and exact typed
`BufferLeaf.IR` recipe. `Bundle.check_sound` lifts the per-row relation to
every build under the shared interface. `Bundle.row_checked` recovers
the admitted slice, exact extent equality, and check result for a selected
translated row.

The tool retains `candidate.json`, `inventory.json`, and the generated Lean
certificate. After successful replay it also writes `manifest.json`, a
pure projection with the bundle name, ordered declarations, imports, build
identities, and row outcomes. For a present row, the extent records the
artifact SHA-256, symbol-table section and symbol index, defining section
index, file offset, virtual address or ET_REL section-relative value, and
byte length. A downstream DASL adapter can consume this projection, supply
the independent slice, and invoke the typed row checker. The host reader
establishes file binding for the general pipeline. The Lean proposition is
relative to the supplied inventory. The GCC `-Og` get fixture also reuses
the existing kernel-checked ELF layout receipt. [Checker API](../../Silmaril/Elf/LeafBundle/Thms.lean) ·
[Operational and negative tests](../../tools/sqlite-leaf-bundle/SqliteLeafBundleChecks.lean)

## First-return contracts

`checkBody_runtime` reuses the existing machine contracts. Register and CFG
runs require exact mapped executable bytes at a nonwrapping lower-canonical
entry, SysV stack alignment, and a readable backed return slot with a
bounded RSP increment and exit address. They terminate at the first RET,
make no pre-return data accesses, and preserve memory while accounting for
the register and flag effects. [Register contracts](sqlite-pure-translation.md)
Framed runs additionally require a readable and writable frame slot below the
entry RSP, apart from the code. Their only pre-return data accesses are the
store and reload of the caller's RBP in that slot, they restore RBP, and they
change memory only in the slot. [Standard-frame contract](x86-framed-leaf.md)
Spilled runs use the buffer leaves' entry state and require a readable and
writable frame below the entry RSP, apart from the code. Their trace lists the
exact frame and buffer accesses, and they restore RBP. They change memory only
in the frame and, for the put body, the destination. A spilled buffer body's
IR also implements the endian effect.
[Spill contracts](x86-framed-leaf.md#pinned-spill-bodies)

The buffer data-path IR implements the endian result or store bytes. Machine
execution additionally requires an entry and runtime binding of the exact
bytes. Get requires a backed readable four-byte span and preserves memory.
Put requires a writable four-byte span disjoint from the checked code and
live return slot, and preserves memory outside the destination. Ordinary
MOV and RET use the byte-permission model and permit unaligned accesses.
Each buffer trace records the four-byte data access and eight-byte RET
read, including the RIP and RSP updates and the associated register frame.
The GCC `-Og` get case takes the modeled ELF placement and loaded read-only
segments as premises. [Buffer contracts](sqlite-buffer-leaves.md)

These are sequential, first-return results. ET_REL execution uses the same
contracts after a caller supplies runtime placement and the final mapped
bytes. The syntactic theorem covers admitted receipts across arbitrary
bundle inputs, and the runtime theorems retain their entry and memory
premises. Compiler completeness and source-level C equivalence are outside
this prototype.

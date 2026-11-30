# SQLite x86-64 call-graph exporter

The exporter reads the unstripped SQLite 3.54.1 default x86-64 Linux SysV
shared library at [the corpus path](../../corpus/elf/sqlite/x86_64/libsqlite3.so).
It checks SHA-256
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`
before ELF parsing. The corpus used Debian GCC 14.2.0-19 at `-O2 -g0 -fPIC`
with `SQLITE_THREADSAFE=1` and GNU ld 2.44. The full flags and inputs are
in the [build receipt](../../corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped/receipt.json).

The ELF and decoder routines adapt [PR #5406 at `a29561a4a16ee37a98e569412a4b8ede52e47793`](https://github.com/hiloopai/silmaril-lean/tree/a29561a4a16ee37a98e569412a4b8ede52e47793/reports/sqlite/elf-comparison).
This tool has its own lockfile and runs on `main` independently of the comparison
report. The report matrix's GCC `-O2` artifact (`31d32767…`) has a separate build
profile and is outside this replay. The corpus artifact shares its digest with
[PR #5410's pinned proof input](https://github.com/hiloopai/silmaril-lean/pull/5410).

## Replay

Run from the repository root with Rustup, Python 3, GNU objdump and LLVM objdump.
Verification used Rust 1.85.1, GNU objdump 2.44 and LLVM objdump 19.1.7.

```sh
elf="$PWD/corpus/elf/sqlite/x86_64/libsqlite3.so"
output="$(mktemp -d)/sqlite-call-graph"
cd tools/sqlite-call-graph
cargo fmt --check
cargo clippy --locked --release --all-targets -- -D warnings
cargo test --locked --release
cargo build --locked --release
target/release/sqlite-call-graph "$elf" "$output"
python3 check.py target/release/sqlite-call-graph "$elf" --llvm llvm-objdump-19
```

The verifier runs two exports and checks byte equality of all four JSON files.
It checks v1 row ordering and references, and compares seven instruction windows
with both disassemblers, including each transfer's bytes, operand class, direct
destination and RIP-relative memory operand where present. A file mutation of
the varint call's displacement fails the SHA-256 gate. A Rust test separately
checks that the changed displacement fails the scoped target check on a
standalone code window. Other tests reject an absent site and
a wrong finite target, and accept an unlisted target at an explicit open site.

## Outputs

| File | Contents |
| --- | --- |
| `inventory.json` | All discovered graph candidates, with open target mode |
| `inventory-evidence.json` | Decoded regions, skipped symbols, coverage gaps, transfers and dynamic relocations |
| `one-byte-varint.json` | Two nodes and one finite site under the sample scope |
| `one-byte-varint-evidence.json` | Exact windows, byte hashes, CALL bytes, continuation and target |

The two graph files use the provisional v1 interchange unchanged. Each contains
the JSON spelling of one DASL data-model value, with strings and ordered arrays.

```text
["silmaril/call-graph/v1", [provenance, nodes, sites]]
provenance = [artifactSha256, modelId, scopeId]
node       = [nodeId, label]
site       = [callerNodeId, siteId, kind, targetMode, targetNodeIds]
```

The provenance strings identify the bytes, model and scope. Node IDs, pairs
`(callerNodeId, siteId)`, and target IDs are sorted lexicographically and unique
in their respective arrays. All listed targets and callers reference nodes.
The generic codec can treat IDs as strings. Here `siteId` is a lowercase,
16-digit link-time VA. Node IDs use `va:` for a discovered function or linker
region, `plt:` for a PLT region, and `import:` for a dynamic relocation's symbol
name qualified by version when present. The kinds are `call`, `tail`, `import`
and `unknown`. The modes are `finite` and `open`. The evidence files use
ordinary diagnostic JSON objects. Canonical DASL wire serialization belongs to
the repository's [DASL wire profile](../../Silmaril/Formats/Dasl/Wire/Profile/Defs.lean).
This exporter supplies data-model rows for the separate Lean codec integration.

## Inventory scope

The inventory linear-sweeps nonempty defined `.symtab` function spans
(`STT_FUNC`, including aliases, and `STT_GNU_IFUNC`) with file-backed executable
section and `PT_LOAD` agreement. It collapses same-span aliases, rejects
overlapping extents, and stops each scan at the first invalid instruction.
The linker-region sweep covers `.init`, `.fini` and `.plt{,.got,.sec}` when
present. A PLT entry is identified by a RIP-relative jump through a slot with
a matching JUMP_SLOT or GLOB_DAT relocation, optionally preceded by ENDBR64.
The section start bounds the initial region and successive identified entries
bound subsequent regions. The decoder is iced-x86 1.21.0, bitness 64, option
`NONE`; ELF parsing uses object 0.36.7. Both dependencies and their transitive
versions are locked.

Every decoded call, jump and other transfer class reported by the sweep appears
in the sidecar. Local direct jumps to decoded boundaries are sidecar rows only.
Direct unconditional exits are tail candidates; conditional exits and indirect jumps
are unknown unless a dynamic symbol hint applies. Known direct entry
destinations are hints, including a PLT entry for a call or jump into a thunk.
A relocated indirect transfer gets an `import` row. Defined dynamic symbols can
also be interposed. Both these and undefined symbols are reported in the
relocation table, and the loader's final resolution remains open. Returns and
ordinary fallthroughs are outside the call-graph inventory.

The run found 1,796 decoded regions, 213,136 decoded instructions, 1,972 graph
nodes, and 12,324 open sites. Of these sites, 781 have empty hint lists. The
evidence includes 32,718 local branches, six zero-size function records, and
1,493 uncovered executable ranges totaling 12,369 bytes. All coverage
intervals are half-open. Gaps can contain alignment, unlabeled code or
zero-size functions. The executable file-backed `PT_LOAD` ranges are the
coverage denominator. The inventory does not recover entry points from unwind
tables, jump tables or runtime values.

The sidecar includes 1,642 dynamic relocations. It reports candidate code
pointers for RELATIVE and locally defined symbol-plus-addend 64-bit
relocations, including the init/fini array pointers to omitted zero-size
functions. A relocated pointer names an address in the image, with a node hint
when that address is a scanned non-PLT entry. The exporter does not bind these
pointers to individual indirect transfers. For example, the indirect jump at
`0xff55` reads a slot in `sqlite3Config`, and the indirect call at `0xb47bd` in
`sqlite3VdbeExec` uses a register. Both are visible with open targets. The
computed jump at `0xb46d2` also stays open.

## Event abstraction and the finite sample

Take an execution admitted by #5410's modeled first-return contract. It starts
at `btreeParseCellPtrNoPayload`, with both windows loaded read-only at a common
64-bit bias, a one-byte input below 128, the prescribed SysV stack and output
state, and writes separated from the code and input. The source observations are
successfully retired Open9 steps in that execution. The scope selects **near
CALL** steps whose pre-step RIP is in either pinned window. It excludes local
branches, RETs and data accesses. Subtract the common bias from the pre- and
post-step RIP modulo `2^64`. The source window supplies the caller ID, the
normalized pre-step RIP supplies the site ID, and the normalized post-step RIP
supplies the `va:` target ID. This projection is independent of graph lookup.

The containment obligation quantifies over the projected events. Each event
must find its exact caller and site and an agreeing kind. At a finite site
the event's target must be in the listed set. At an open site any target is
allowed, including one absent from the nodes. A missing site fails containment.

The exporter hashes the two ELF windows, checks their symbol bounds, and
decodes both. It independently interprets the five bytes `e881f2ffff` as
`E8 rel32`, and checks iced-x86 agrees that `0x117bf + signExtend(0xfffff281)
= 0x10a40`. Under the modeled placement and unchanged code, a retired CALL
at that instruction therefore lands at the biased `sqlite3GetVarint` entry.
Under #5410's one-byte path premises it is the only retired CALL in the
windows before the outer return. These are the premises of the finite sample.
A Lean refinement certificate connecting the projected Open9 trace to the
exported graph is still separate work. The broad inventory carries no SQLite
runtime refinement or feasibility claim.

## Function-object handoff

The sample's ELF adapter binds each named symbol to its window and checks the
pinned bytes. The call checker then takes one window's bytes and placed start
address, plus an optional window-relative call offset and its bound destination.
The caller and callee are checked separately. A test exercises a placed window
at a nonzero bias from literal bytes. The exporter remains the end-to-end ELF
fixture for the same check.

For a downstream Lean bridge, the byte object can be an
[existing `Decompile.Region`](../../Silmaril/X86/Decompile/Region.lean)
(`base`, `bytes`), with [`FunctionSpec`](../../Silmaril/X86/Decompile/Functions.lean)
for a named function extent and separate context for external code or data
bindings. The PC within the object is relative to its base. The graph ID can
join this object to the inventory using the original entry VA. Where the ABI
and C signature are known, [`AbiFunction`](../../Silmaril/X86/AbiFunction/Defs.lean)
also carries a body and metadata, with `Placement`, a symbol valuation, and
`placedIn` for exact assembly-to-bytes checking.

Bind these inputs upstream. The staged [SQLite decomposition](../../Silmaril/Elf/Staged/Corpus/Sqlite/X8664/Libsqlite3So/Decomp.lean)
and its `sym_26_74` and `sym_26_27` records already ground the two local
symbol extents. Use [`CodeAt` and `SymbolAt`](../../Silmaril/Elf/Facts/Defs.lean)
to certify bytes and indexed local symbols, as in [#5410](https://github.com/hiloopai/silmaril-lean/pull/5410).
For supported named definitions, `Binds` packages selector lookup and code
bytes. The file adapter can use `Placement` and `ElfBind.RoLoaded` to discharge
loaded-byte premises. `Relocs` attests to the file's relocation records.
Any use of a relocated target also needs evidence of the applied relocation
and its binding in the modeled layout. This export records relocation
observations and leaves those targets open.

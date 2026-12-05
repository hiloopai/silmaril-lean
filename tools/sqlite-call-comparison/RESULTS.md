# Measured SQLite source and ELF call comparison

SQLite 3.54.1's pinned GCC corpus ELF has **3,194 of 8,971 distinct in-unit
source pairs** represented by direct machine transfers with DWARF-attributed
endpoints. The same Clang atlas against a controlled Clang build has
**2,813 of 8,971**. The tool measures observations of C syntax and decoded
machine code. The ratios do not estimate recall of a semantic call graph.
[Replay and evidence model](README.md)

## Profile and provenance

| SQLite | ELF | SHA-256 |
| --- | --- | --- |
| 3.54.1 | Pinned GCC 14.2.0-19 `-O2 -g0` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| 3.54.1 | Controlled Clang 19.1.7 `-O2 -g` | `f2203a5fcb3fc1683c5c72012433606930f9c9f9c29e3d1946a5cb86f381470f` |
| 3.50.4 | Pinned GCC 14.2.0-19 `-O2 -g0` | `dfc45cf9e1d1ab67562159b5ee4beeb430313f6ca2cfee96e26a17f4c873d552` |
| 3.46.1 | Pinned GCC 14.2.0-19 `-O2 -g0` | `1e26aff84da4e2a1910e613167d08d72ff93d9557e14d151cd11845763135c47` |

The three GCC builds reproduce the pinned ELFs byte-for-byte from SHA-256
verified upstream release archives. Each profile uses its own amalgamation,
the pinned Debian snapshot's system headers, `-fPIC` and the sole explicit
SQLite define `SQLITE_THREADSAFE=1`. Extension loading is enabled and the
maximum mmap size is `0x7fff0000`, with default mmap size zero. For 3.54.1 the
replay also compares the archive's `sqlite3.c` and `sqlite3.h` to the vendored
bytes. That GCC ELF has 23 allocated sections, excluding the build-ID note,
and 1,626 defined function symbols equal to the debug companion. The older
GCC companions pass the same checks. [3.54.1 corpus receipt](../../corpus/elf/sqlite/x86_64/receipt.json)

The GCC-axis source view uses libclang with the same amalgamation, SQLite
defines and OS header environment. The compilers select their own resource
includes and conditional branches. The 3.54.1 manifests contain 150 GCC and
163 Clang dependency paths. In `sqlite3Get4byte`, GCC preprocessing emits
`memcpy(&x,p,4)` and `__builtin_bswap32(x)`. Clang emits shifts and ORs.
The Clang-axis run uses the same target, defines, preprocessing and resource
directory as the Clang source capture and build. [Atlas profile](https://github.com/hiloopai/silmaril-lean/pull/5404)

## Atlas observations

Denominators are distinct source pairs for the pair column, eligible machine
sites for the machine column, and syntactic in-unit direct sites for the two
point columns. Rows count unique source sites with at least one unique matching
point per machine instruction or inline instance. Those two sets can overlap.

| Profile | AST sites | In-unit direct sites | DWARF pairs / source pairs | Machine sites on those pairs / eligible sites | Source sites with machine points | Source sites with inline points |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3.54.1 pinned GCC | 13,855 | 12,844 | 3,194 / 8,971 | 7,946 / 8,285 | 4,526 | 6,313 |
| 3.54.1 controlled Clang | 13,855 | 12,844 | 2,813 / 8,971 | 8,323 / 8,359 | 3,953 | 7,996 |
| 3.50.4 pinned GCC | 13,340 | 12,391 | 3,077 / 8,620 | 7,673 / 7,994 | 4,381 | 6,092 |
| 3.46.1 pinned GCC | 13,238 | 12,303 | 3,038 / 8,548 | 7,610 / 7,923 | 4,328 | 6,062 |

The 3.54.1 atlas has 2,635 definitions. Of its 13,855 sites, 269 are unresolved
indirect expressions, 698 reach declaration-only endpoints, and 44 name
compiler intrinsics. A macro record is present at 694 expansion points.
The GCC machine and inline point sets cover 10,810 distinct syntactic sites
together. The Clang sets cover 11,932. These are coordinate candidates
conditional on the measured debug evidence.

| 3.54.1 inventory | Pinned GCC | Controlled Clang |
| --- | ---: | ---: |
| DWARF-attributed spans / function spans | 1,600 / 1,617 | 1,592 / 1,592 |
| Spans attributed by unique exact symbol name only | 17 / 1,617 | 0 / 1,592 |
| Label-dependent machine sites on source pairs / eligible sites | 1 / 8,285 | 0 / 8,359 |
| Same-concrete-subprogram partition JMPs | 40 | 0 |
| Graph nodes / open sites | 1,972 / 12,324 | 1,793 / 12,107 |
| Sites without target hints / graph sites | 781 / 12,324 | 2,168 / 12,107 |
| Indirect CALLs without hints / graph sites | 630 / 12,324 | 2,032 / 12,107 |
| Transfers to PLT / graph sites | 3,016 / 12,324 | 1,431 / 12,107 |
| Uncovered / file-backed executable bytes | 12,369 / 867,549 | 12,283 / 994,941 |

The GCC inventory has 163 spans with recognizable GCC clone or cold
suffixes. DWARF can link several executable ranges to one subprogram. At
`0x34f12`, the jump from `sqlite3VtabOverloadFunction` to its `.cold` span
shares a concrete DIE and counts as a partition transfer. Three same-span
ELF name groups occur in the GCC binary. A shared address establishes
co-location of ELF symbols. Attributing the transformation to identical
code folding, an explicit alias or another optimization would require
compiler or linker evidence. Separately emitted helpers without an
attributable DIE remain name candidates or unattributed. The counts capture
the available debug metadata and the decoder's symbol-based scope.

## Components

For SQLite 3.54.1, the source columns give distinct source pairs appearing
among DWARF-attributed machine pairs divided by all distinct source pairs
for that component. The machine columns give matching eligible sites
divided by eligible sites owned by the physical caller's component. The
JSON includes every leaf, each open/no-hint denominator and component
crossings for all measured profiles. [Ownership presets](https://github.com/hiloopai/silmaril-lean/pull/5498)

| Component | Source pairs, GCC | Source pairs, Clang | Machine sites, GCC | Machine sites, Clang |
| --- | ---: | ---: | ---: | ---: |
| B-tree | 174 / 491 | 146 / 491 | 397 / 415 | 380 / 380 |
| Builtins | 282 / 1,009 | 264 / 1,009 | 691 / 723 | 1,104 / 1,111 |
| Pager | 129 / 399 | 101 / 399 | 171 / 180 | 144 / 146 |
| Parser | 374 / 807 | 410 / 807 | 1,289 / 1,359 | 1,185 / 1,195 |
| Varint | 2 / 2 | 1 / 2 | 1 / 1 | 0 / 0 |
| VDBE | 263 / 721 | 247 / 721 | 774 / 798 | 788 / 789 |
| VFS | 27 / 154 | 20 / 154 | 50 / 50 | 54 / 54 |
| WAL | 47 / 210 | 36 / 210 | 61 / 62 | 50 / 50 |
| Unclassified | 1,873 / 5,096 | 1,568 / 5,096 | 4,475 / 4,660 | 4,586 / 4,602 |

The B-tree shows 47 of 665 GCC graph sites and 184 of 669 Clang graph sites
without target hints. The corresponding VFS counts are 65 of 286 and 182 of
342. The atlas records 67 unresolved indirect VFS calls among 302 syntactic
VFS sites. The ELF and C populations use separate denominators.

## Sampled checks

The replay checks ten hand-selected instruction sites across the four ELFs
with GNU objdump and LLVM objdump. It compares each instruction's bytes and
target operand with the inventory, and checks the source context with GNU
addr2line. These samples exercise specific evidence classes.

| Sample | Observation |
| --- | --- |
| GCC `0x117ba` | `e881f2ffff` calls `sqlite3GetVarint` at `0x10a40` from `btreeParseCellPtrNoPayload`, matching the atlas point at `74007:22`. The broad graph site stays open. |
| GCC `0x1128c` | A JMP to `pcacheManageDirtyList` matches the source call in `sqlite3PcacheMove` at line 56739. It remains a tail candidate. |
| GCC `0x144d1` | An actual call to `jsonbPayloadSizeWide` runs in the `jsonbArrayCount` span. DWARF attributes the call to inlined `jsonbPayloadSizeSemiInline` at line 216103. |
| GCC `0x15590` | `pthreadMutexEnter` jumps into a PLT thunk with a relocation hint for `pthread_mutex_lock@GLIBC_2.2.5`. |
| GCC `0x397cb` | The `sqlite3_result_text16le` ELF symbol gives a name-only attribution for its JMP to `setResultStrOrError`. The instruction's debug line points to the nearby BE wrapper's closing brace. |
| GCC `0xb46d2` and `0xb47bd` | The VDBE switch jump and progress callback CALL use register operands and retain empty hint lists. |
| Clang `0x18616` | A B-tree call to `btreeLockCarefully` at line 72511 resolves through the inline instance of `sqlite3BtreeEnter`. |
| GCC 3.50.4 `0x113da` and 3.46.1 `0x1145a` | Each ELF has the varint call and a unique atlas expansion point on `getVarint`. |

Additional spot checks found both ELF names `sqlite3SelectDelete` and
`sqlite3SelectDeleteGeneric` at GCC `0x23bc0` with a single DWARF source
body, GCC `sqlite3Get4byte` inlined at `0xb300a`, and Clang
`sqlite3GetVarint` inlined at `0x52628` inside `sqlite3GetVarint32`.
The latter two are inline frame evidence.

## Modular exporter run

The #5509 source capture for the controlled Clang build has SHA-256
`649823529bd992460135e64075d64c9f894186c561fd5964eb24c880797bfa7f`.
Its .i bytes equal the controlled Clang driver's preprocessing output. The
adapter preserves the capture receipt plus the DASL graph and keyed sidecar.
It reproduces 2,635 source definitions, 13,855 sites, 8,971 in-unit pairs and
2,813 DWARF-attributed pairs shared with the ELF. The exporter records
23 sites from excluded callers separately.

All 13,855 selected C sites have a logical line in the hashed amalgamation.
Physical call expansion and spelling positions are unavailable after
preprocessing. Of 8,359 eligible machine sites, 8,183 have a unique source
pair and logical line candidate and one has two candidates. At `0x5a536`,
line 162433 yields two source site keys for the same pair. Uniqueness by
logical line accounts for 3,952 of 12,844 in-unit source sites through
machine calls or tail candidates and 7,985 through DWARF inline instances.
The build preserves both the expanded offsets and these weaker line
associations for review. [Modular exporter #5509](https://github.com/hiloopai/silmaril-lean/pull/5509)

A direct probe of #5509's libclang parser rejected the pinned GCC
preprocessing with SHA-256
`247f2a2aa3558900618aac2602b078e82eab42a1bf8d357d9832a8f964739fe0`.
Its first reported errors concern GCC's argument-bearing glibc
`__malloc__` attributes. The exact GCC source graph therefore remains
outstanding. Releases 3.22.0 and 3.40.1 from #5509 stay outside this
measurement, which uses the paired corpus builds for 3.46.1 and 3.50.4.

## Verification

The replay checks all archive and ELF pins, the three paired debug builds,
the Clang source checksum, the modular capture and sidecar provenance, and
the ten instruction windows. The upstream modular exporter passed its five
tests in the pinned container. A smoke query through the controlled Clang
library reported SQLite 3.54.1, sum 6, `THREADSAFE=1`, and extension loading
enabled. The repository's `make check` ran its early layout and source gates
and stopped at the Lake build because `lake` was unavailable.

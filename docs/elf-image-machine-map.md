# ELF, image, and machine architecture map

## Decision record

**Decision.** Phase one is map-only. The tree contains several representations with
similar names but different propositions and callers. No behavior-preserving alias or
extraction is safe without first choosing a canonical boundary and proving its
representation, error, ownership, and import equivalences. The proposed cleanup is
therefore deferred. This keeps the change independent of the Linux/memory sibling's
`CellMap` alias work and the Linux adapter/example/usage documentation.

**Audited main.** The map is against commit
[`2c71a2291b8b52245f1cfe491a1d922361b273d1`](https://github.com/hiloopai/silmaril-lean/tree/2c71a2291b8b52245f1cfe491a1d922361b273d1),
which already includes the additive Machine.Memory reader seam from #7506.

**Naming convention for later cleanup.** Use `File` or `Ast.File` for a complete
on-disk ELF parse, `Layout` for metadata and byte spans without payloads, `Loader` for
the dynamic-loader view, `Image` for initialized process segments plus entry/stack
metadata, and `Memory` only with a namespace qualifier. `Silmaril.Machine.Memory`
means a deterministic partial `Nat → Option UInt8` reader. `Silmaril.Process.Memory`
means permissioned mapped process memory. `PossibleString.Point` and
`Machine.PossibleMemory` remain set-valued possible observations. These names describe
contracts, not interchangeable representations.

**Ownership.** ELF parsing, staged readers, links, regions, and tools are in the ELF
family. Machine.Memory and PossibleMemory belong to the machine/memory family. LPS
loading and process-memory adapters belong to the process/Linux family. A future
cross-family bridge should be a small relation or theorem module with one direction and
explicit assumptions. It should not move definitions between these owners.

## Consolidated map

### On-disk bytes, typed records, and parsing

* **Raw byte source and reader monad.** The reusable byte source is
  `Silmaril.Elf.Link.DynElf` (`Rd`, `blobRead`, `pageRead`, `sparseRead`, and
  `run_sparse`). The public ELF API summarizes this in
  [`Silmaril/Elf/Defs.lean`](../Silmaril/Elf/Defs.lean). `Rd` is a reader
  specification over offsets and widths. It is used by whole-file, page, and sparse
  tooling.

* **Typed ELF records.** `Silmaril.Formats.ELF` supplies `Header`, `ProgramHeader`,
  `SectionHeader`, `ObjectSymbol`, `Rela`, and related records. The typed parser is
  [`Silmaril/Elf/Parse/Defs.lean`](../Silmaril/Elf/Parse/Defs.lean). Its `header`,
  `phdrs`, `shdrs`, `symbol`, `rela`, dynamic-table readers, and `read` build a
  `Silmaril.Elf.File`. `parse` runs `read` on a `Blob`.

* **Parser invariants.** The parser checks ELF64 little-endian identity, table entry
  sizes, bounded NUL-terminated names, and that reads are from the source. It accepts
  any `e_machine` and does not establish alignment, overlap, section/loader agreement,
  dynamic relocation, or extended section numbering. The distinction is intentional.
  `Parses F A` is the semantic parse fact and `parse F` is a computable optional
  result. `parses_unique` and theorems under `Silmaril/Elf/Parse/Thms.lean` make the
  AST fact usable by proofs.

* **Layout and staged facts.** [`Silmaril/Elf/Staged/Defs.lean`](../Silmaril/Elf/Staged/Defs.lean)
  defines `Layout`, `Sec`, `readLayout`, `LayoutIs`, `BodyIs`, `Loader`, `readLoader`,
  and `LoaderIs`. `Layout` retains headers and names while section and segment payloads
  remain spans. `Layout.section?`, `segmentOf`, `vaddrOf`, `offsetOf`, and `boundsOk`
  are metadata/layout operations. `Loader` contains dynamic entries, interpreter,
  needed names, soname, and runpath. `Silmaril/Elf/Staged/Thms.lean` proves stage
  recombination with `parses_iff`, sub-reader transfer, and window append laws.

* **Implementation versus proof views.** `Defs.lean` files define readers and data.
  `Thms.lean` files expose reviewed theorems and import `Silmaril/Proofs/…` for longer
  proofs. `Check` modules contain executable Boolean validators and soundness bridges.
  `tools/elf-staged/ElfStaged.lean` generates pinned staged declarations and fixtures.
  The tool imports staged definitions/readers and emits proof-facing modules. It is a
  producer, not a semantic replacement for `Parses` or `LayoutIs`.

### Loader and linking stages

* **Static LPS loader.** [`Silmaril/Process/LPS/ELFImage.lean`](../Silmaril/Process/LPS/ELFImage.lean)
  is a separate, deliberately restricted loader. `Policy` fixes machine, flags, and
  task size. `ValidLoad` checks file and memory sizes, bounds, alignment, page
  congruence, and flags. `segment` creates exact file-backed bytes followed by BSS
  zeros. `Records.image` creates a process `Image`; `parse_sound`,
  `parsed_segment`, `parsed_segment_wellformed`, and `parsed_segments_disjoint`
  connect bytes and records. `load` additionally checks ISA entry fetchability.
  It rejects interpreters, ET_DYN, relocation, overlapping PT_LOADs, and alternate
  ABI profiles by construction.

* **Dynamic/linking models.** `Silmaril/Elf/Link/ElfBind`,
  `Silmaril/Elf/Link/Dyn/Loader`, and `Silmaril/Elf/Link/Dyn/Image` describe binding,
  loader effects, and loaded executable relations. They are not aliases for
  `Process.LPS.ELFImage`. `Dyn.ExeLoaded`, `ElfBind.Bound`, `CodeAt`, `Placement`,
  and `RoLoaded` carry linker/relocation assumptions. `Silmaril/Elf/Link/Dyn/Proc`
  supplies a process-level call contract. `BindEq` contains selected equivalence laws
  such as `codeAt_iff`, `placement_iff`, and `directCall_of_binds`.

* **Region and CFG work.** `Silmaril/Elf/Region` maps executable PT_LOAD file spans
  and section-relative object spans. The tagged branch
  [`origin/elf/region-partition-v0`](https://github.com/hiloopai/silmaril-lean/tree/elf/region-partition-v0)
  adds `Silmaril/Elf/RegionPartition` and a lossless region validator with a SQLite
  fixture. It is not on audited main and should be consulted before any region
  deduplication. Region partitioning does not establish machine decoding or execution
  targets.

### Image and process seams

* **Process image representation.** `Silmaril.Process.LPS.MemImage` defines LPS
  `Segment`, `Image`, `PhdrInfo`, and byte/permission views. Its image is initialized
  memory plus entry and stack metadata. `ELFImage.segment` is the bridge from on-disk
  file slices and BSS to that representation. The bridge is exact under
  `ValidLoad` and file-slice hypotheses. It is not a claim that this image equals a
  later live process state.

* **Permissioned process memory.** [`Silmaril/Process/Memory.lean`](../Silmaril/Process/Memory.lean)
  defines regions, permissions, finite byte backing, span checks, `readBytes`, and
  `writeBytes`. `WritesOnly` and `WritesWithin` are syscall frame relations. This
  type has mapping metadata and access permissions, unlike Machine.Memory's partial
  reader. `Silmaril/Process/LPS/Machines/ProcessMemory.lean` adapts LPS segments into
  this process memory and proves support facts for that adapter.

* **Runtime/process state.** `Silmaril/Process/LPS/State.lean` and `Run.lean`
  contain the process model, syscall input/effect state, memory effects, traces, and
  run relation. `Silmaril/Process/LPS/Isa.lean` defines `UserIsa`, the actual machine
  seam used by LPS. The interface includes state, one-step result/access reports,
  pending syscall and arguments, readable/writable byte views, effect application,
  trap advancement, initialization, entry fetchability, access-report coverage, and
  address-space profile. `Silmaril/Process/LPS/Machines/X86.lean` and
  `Machines/RiscVLPS.lean` are concrete ISA fillings.

* **Multithreaded callers.** [`Silmaril/Process/Mt/Defs.lean`](../Silmaril/Process/Mt/Defs.lean)
  defines `MemSys`, SC, TSO state, thread records, `UOut`, `MtStep`, and the scheduler.
  `Mt/X86/Defs.lean` plugs in x86 instruction, library, syscall, and primitive steps.
  `Mt/Drf/Defs.lean` and `Mt/Drf/Proc/Defs.lean` define labeled accesses,
  synchronizing steps, exact access-list obligations, and weak-memory buffers. These
  are event/operation-parametric interfaces, not byte-view-only aliases.

### Machine and ISA families

* **X86 instruction families.** `Silmaril/X86/Open`, `Open9`, `Ext`, `Ext8`, `Ext9`,
  `Atomic9`, `Sse9`, `Str9*`, and `Weak9` are a tower of decoders and state transitions.
  `MState` is the x86 core plus process memory in the relevant machine modules.
  `Atomic9` adds locked/RMW and fence forms with ordering tags. `MemEvent.Event`
  records memory accesses and is consumed by `Process.Mt` and DRF modules.
  `docs/x86.md` is the caller-facing inventory and identifies which tower each process
  filling uses.

* **RISC-V/LPS machine.** `Silmaril/RiscV/LPS/Machine.lean` defines segments, machine
  state, access-reporting steps, and the RISC-V process machine. The LPS `UserIsa`
  adapter keeps this implementation behind the same state/effect seam.

* **Memory naming sibling.** `Silmaril/Machine/Memory/Defs.lean` is the canonical
  deterministic partial byte reader `Nat → Option UInt8`. `Memory.point` embeds it in
  `PossibleString.Point UInt8`, and `Memory.footprint` is actual support. Its laws are
  in [`Silmaril/Machine/Memory/Thms.lean`](../Silmaril/Machine/Memory/Thms.lean).
  `Silmaril/Machine/Memory/Footprint/Defs.lean` provides executable scope operations
  and `Silmaril/Machine/PossibleMemory/Defs.lean` provides set-valued reads, slices,
  patches, copies, and erases. `PossibleString.Point`, `support`, and `Deterministic`
  are in [`Silmaril/Prelude/PossibleString/Defs.lean`](../Silmaril/Prelude/PossibleString/Defs.lean).
  Empty fibers mean absent coordinates. Multiple values mean ambiguity. They do not
  mean execution undefined behavior.

### Tooling versus semantic imports

Semantic library modules are under `Silmaril/Elf`, `Silmaril/Machine`, `Silmaril/Process`,
and `Silmaril/X86`. Tools under `tools/elf-*`, `tools/sqlite-*`, and
`tools/binaryen-lean` may import semantic definitions and fixtures, run compiled
readers, and emit declarations. They must not be treated as semantic proof roots.
`tools/elf-staged/ElfStaged.lean` and `tools/elf-pages/ElfPages.lean` are tooling
entry points. `tools/sqlite-initialized-image/Replay.lean` is an executable replay
that imports dynamic-image and staged-reader proofs. The tool contract and runtime
closure are separate from public process headers.

## Duplicate versus different semantics

| Similar-looking API | Difference in meaning | Safe deduplication condition | Current decision |
|---|---|---|---|
| `Silmaril.Machine.Memory` and `Silmaril.Process.Memory` | Partial byte lookup versus permissioned mapped regions with mutable backing and span checks | A bridge must preserve lookup, region membership, permission checks, and write/frame behavior for every caller | Keep distinct |
| `Machine.Memory.point` and `PossibleString.Point UInt8` | Deterministic singleton/empty fibers versus arbitrary set-valued observations | Prove determinism and pointwise singleton/empty correspondence. Preserve empty fibers and ambiguity explicitly | Keep point embedding |
| `Machine.Memory.footprint` and declared ELF/process extents | Actual support of a reader versus a claimed or validated interval | Equate only under a proved support-completeness theorem over the interval | Keep distinct |
| `Machine.PossibleMemory.patch` and `Machine.Memory.Footprint.patchDefined` | Offset copy into a set-valued point versus left-biased defined-byte overlay | Prove same address formula, hole policy, and source/destination ordering | Keep distinct |
| `Elf.Parse.read` and `Elf.Staged.readLayout`/`readLoader` | Whole AST parse versus sub-readers for layout and loader views | Use only `parses_iff` and stage theorem projections. Do not replace one reader with the other | Keep staged split |
| `Elf.File.layout`/`loader` and `Staged.Layout`/`Loader` | Projections from a complete parse versus independently certified staged values | Dedup requires structural equality plus proof that every construction preserves field order and zip/body behavior | Keep distinct |
| `Elf.Parse.parse` and `Process.LPS.ELFImage.parse` | General metadata parse versus restricted ET_EXEC, PT_LOAD, bounds, alignment, and no-interpreter image parse | A wrapper may reuse raw header readers, but only if failure conditions and `RecordsValid` are unchanged | Candidate for future extraction |
| `Elf.Staged.Span` and `Process.LPS.Segment` | File offset/length view versus virtual-address initialized bytes with permissions and BSS | Need a placement relation and exact file/BSS byte theorem. A type alias is invalid | Keep distinct |
| `Elf.Link.Dyn.Loader` and `Process.LPS.ELFImage.Records` | Dynamic dependency/relocation view versus static process image records | Dedup only through an explicit loader-stage relation with interpreter/relocation preconditions | Keep distinct |
| `Elf.Region` mappings and `LPS.MemImage` segments | File/object region partition versus initialized runtime segment | Require file-offset/virtual-address agreement, permission agreement, and BSS policy | Keep distinct until region work lands |
| `X86.MState` and `LPS.UserIsa.State` | Concrete x86 register/memory state versus an abstract machine interface with effects and observations | An instance is safe if all `UserIsa` fields and access-report obligations are supplied | Keep interface/instance split |
| `MemEvent.Event` and process syscall events | Instruction memory accesses versus externally observed I/O/syscall outcomes | Combine only under an explicit labeled event sum and observation projection | Keep distinct |

## Ranked future cleanup candidates

1. **Extract shared ELF header/program-header readers.**
   `Elf.Parse` and `Process.LPS.ELFImage` both consume `Formats.ELF.Reader` records.
   The exact equivalence condition is equality of every accepted byte sequence, offset,
   optional failure, and record field. Regression targets are the existing ELF parser
   theorems and the `ELFImage.parse_sound`/fixture checks. This is the safest candidate,
   but it still needs a small reviewed module because parser rejection policies differ.

2. **Name a common placement relation for staged spans and process segments.**
   The relation must state file offset, virtual base, file size, memory size, permissions,
   BSS zero policy, and disjointness. It must preserve `Layout.vaddrOf`/
   `offsetOf` and `ELFImage.segment_file_byte`/`segment_bss_byte`. Do not alias either
   structure.

3. **Expose a proof-facing `ImageBytes` view over `Process.LPS.MemImage`.**
   The view would be a theorem-backed projection to a deterministic partial reader, with
   exact support and permission hypotheses. It must not be named `Machine.Memory` or
   alter the sibling-owned memory aliases.

4. **Relate region partition output to loaded images.**
   Wait for review of `origin/elf/region-partition-v0`. The exact conditions include
   partition losslessness, PT_LOAD ownership, address/offset agreement, and a stated
   treatment of BSS, relocations, and non-load sections.

5. **Deduplicate tool fixture plumbing.**
   Only after semantic modules are stable. The tool-generated declarations must retain
   pinned bytes, manifest hashes, import boundaries, and the same checked theorem roots.

## Open work and phase gates

The following are explicit follow-ons, not phase-one claims.

* Memory-parametric ISA and syscall composition need a separately reviewed API after
  the current map's names and owners settle.
* Observation and simulation relations should be added around existing `MemEvent`,
  process events, LPS traces, and ELF loader effects. They must state hiding and partial
  coverage and should not claim inverses or equivalence by default.
* SC/DRF work should use the existing `Mt/Drf` labels, synchronization, and weak-model
  obligations. No cache or new DRF theorem is part of this phase.
* Partial ownership, CFG, jumps, summaries, relocation targets, and UB policy require
  a control/event relation and explicit open-domain behavior. Adding allowed targets can
  remove a previous UB case, so monotonicity is oriented.
* Dynamic ELF `.so` loading requires relocation/link preconditions, compatible
  footprints and frames, and concretizations. The current static `ELFImage` loader
  intentionally does not provide those.

## Nearby work consulted

* [`origin/elf/region-partition-v0`](https://github.com/hiloopai/silmaril-lean/tree/elf/region-partition-v0)
  adds a lossless ELF region partition and validator, with SQLite transport and a
  kernel-checked fixture. It is separate from main at the audited commit.
* [`origin/elf-api-v1`](https://github.com/hiloopai/silmaril-lean/tree/elf-api-v1)
  is a tagged ELF API line whose import/layout choices should be compared before any
  rename.
* The HDD lines `origin/codex/hdd-integration-base`, `origin/codex/hdd-pilot-core`,
  `origin/codex/hdd-generator`, and `origin/codex/hdd-sqlite-integration` were checked
  as tooling/integration work. They do not justify collapsing semantic ELF, machine,
  or process types.
* Main commit #7506 is the additive `Machine.Memory` reader seam. The sibling owns the
  `CellMap` alias work and should decide any compatibility alias.

## Phase-one outcome and verification plan

This artifact is the phase-one deliverable. It adds no semantic code and deliberately
chooses no cleanup because none of the candidates has its exact equivalence conditions
proved on main. The branch should be reviewed as documentation only. The original
memory-parametric pilot, syscall/event morphism, SC/DRF, ownership/CFG, and broad
replacement criteria remain gated roadmap items.

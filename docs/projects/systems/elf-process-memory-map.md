# ELF, loader, process image and machine memory: a source map

This guide maps what main already has, from ELF bytes on disk to the memory an ISA step reads.
It records which definitions are duplicates and which only look alike, and it sets the gates
that later memory, syscall and observation work must pass. It introduces no hierarchy and no
semantics. The audit is of main at
[`4167dde139`](https://github.com/hiloopai/silmaril-lean/tree/4167dde1391c58699e7b4078d08003b66d10a134).

**How to read the links.** Source links are checkout-relative: they resolve against whatever
revision you are viewing. Their line anchors were checked at the audit commit. For the audited
text, open the same path under the permalink, for example
[`Process/Memory.lean` L55-57 at `4167dde139`](https://github.com/hiloopai/silmaril-lean/blob/4167dde1391c58699e7b4078d08003b66d10a134/Silmaril/Process/Memory.lean#L55-L57).
On a later revision a line anchor may have moved even though the link still resolves.

Related guides cover single layers in more depth, so this one links to them rather than
repeating them: [ELF process support](elf.md#layers), [the staged ELF API](elf-staged-api.md),
[dynamic loading](dyn.md#layers), [region adapters](../compilers/region-adapters.md),
[instruction reads through process images](process-image-access.md),
[the typed user/kernel boundary](typed-syscall.md), [process memory and I/O contracts](../../LinuxProcess.md#memory)
and [LPS memory management](../../LPSProcess.md#memory-management-sysmmap-sysmmext).

## 1. Stages

### 1.1 ELF on disk: raw, typed, layout

| stage | source | what it is |
|---|---|---|
| raw records | [`Formats/ELF/Types.lean` L18-77](../../../Silmaril/Formats/ELF/Types.lean#L18-L77) | `Header`, `ProgramHeader`, `SectionHeader`, `Symbol`, `Rela`: the `e_*`, `p_*` and `sh_*` fields as `Nat`s |
| raw readers | [`Formats/ELF/Reader.lean` L26-115](../../../Silmaril/Formats/ELF/Reader.lean#L26-L115) | `readHeader`, `readProgramHeaders`, `readSectionHeaders`, `slice` |
| header profile | [`Formats/ELF/HeaderSlice/Defs.lean` L107-122](../../../Silmaril/Formats/ELF/HeaderSlice/Defs.lean#L107-L122) | `Valid`, `decode` |
| loader's raw view | [`Elf/Link/Dyn/Elf/Defs.lean` L156-183](../../../Silmaril/Elf/Link/Dyn/Elf/Defs.lean#L156-L183) | `Phdr` and `phdrs`, the six fields ld.so reads, guarded by magic, class, `EM_X86_64` and `e_phentsize = 56` |
| lossless trees | [`Formats/ELF/Cst/Types.lean` L80-123](../../../Silmaril/Formats/ELF/Cst/Types.lean#L80-L123), [`Formats/ELF/Ast/Types.lean` L122-154](../../../Silmaril/Formats/ELF/Ast/Types.lean#L122-L154) | `Cst.File` and the byte-layout `Ast.File`, each with `Lossless` |
| typed AST | [`Elf/Ast/Defs.lean` L188-247](../../../Silmaril/Elf/Ast/Defs.lean#L188-L247) | `Body`, `Section`, `File`, `Kind`; the `PT_*`, `SHT_*` and `DT_*` constants are plain `def`s (L49-92) |
| checked parse | [`Elf/Parse/Defs.lean` L339-365](../../../Silmaril/Elf/Parse/Defs.lean#L339-L365) | `read`, `parse` and `Parses F A`. The parse is the specification, and every fact in `Elf.Facts` is an existential over it |
| staged layout | [`Elf/Staged/Defs.lean` L72-181](../../../Silmaril/Elf/Staged/Defs.lean#L72-L181) | `Layout`, `readLayout`, `LayoutIs`, `segmentOf`, `vaddrOf`, `offsetOf`, `boundsOk` |
| placement rule | [`Elf/Facts/Defs.lean` L71-74](../../../Silmaril/Elf/Facts/Defs.lean#L71-L74) | `Placement F base`: base 0 for `ET_EXEC`, 4096-aligned for `ET_DYN`, `filesz ≤ memsz`, below `2^47` |
| LPS load validity | [`Process/LPS/ELFImage.lean` L52-96](../../../Silmaril/Process/LPS/ELFImage.lean#L52-L96) | `segment` (file slice, then zero-filled BSS), `Disjoint`, `ValidLoad`, `HoldsPhdrTable` |
| static link | [`Formats/ELF/Link/Defs.lean` L23-166](../../../Silmaril/Formats/ELF/Link/Defs.lean#L23-L166) | the `ET_REL` section linker; no process image |

### 1.2 Loader stages

Main has **two loader models, with no shared types**.

1. **The LPS image loader**, a function. ELF bytes go through `Formats.ELF` readers to
   `ELFImage.Records` and then to an `LPS.Image`, which becomes a `Process.Memory`.
   * [`ELFImage.parse` L128-133](../../../Silmaril/Process/LPS/ELFImage.lean#L128-L133): parses the
     records and checks `RecordsValid`. The parse lemmas at L140-203 cover the file and BSS
     bytes and disjointness.
   * The loader is deliberately restricted. `HeaderSupported` (L63-71) accepts only `ET_EXEC`
     (`fileType = 2`) with no `PT_INTERP`. `ValidLoad` (L79-86) checks sizes, bounds, alignment
     and page congruence, and `RecordsValid` (L113-119) requires the segments to be pairwise disjoint. Interpreters, `ET_DYN` and
     relocation are rejected by construction.
   * By contrast, `Elf.Parse.header`
     ([`Parse/Defs.lean` L58-82](../../../Silmaril/Elf/Parse/Defs.lean#L58-L82)) reads `e_machine`
     without a guard and establishes no alignment or overlap facts.
   * [`ELFImage.load` L256-259](../../../Silmaril/Process/LPS/ELFImage.lean#L256-L259): gated by
     `ImageWf`.
   * [`ELFImageX86.loadX86` L87-89](../../../Silmaril/Process/LPS/ELFImageX86.lean#L87-L89): the x86
     snapshot.
   * [`Run.entryStackImage`/`initConfig` L181-200](../../../Silmaril/Process/LPS/Run.lean#L181-L200):
     the boot stack with PHDRs, argv/envp, auxv and entropy.
   * [`ProcessMemory.initialMemory` L59-67](../../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L59-L67):
     segment regions plus an rw stack region. Segment bytes are installed in order, so a later
     segment wins on overlap.
   * [`X86Launch.init_native_memory` L171-174](../../../Silmaril/Process/LPS/Machines/X86Launch.lean#L171-L174):
     proves by `rfl` that this is the launched memory.
2. **The dynamic-loader relation**, a predicate over a memory.
   * [`Elf.Link.Dyn.ExeLoaded` L235-240](../../../Silmaril/Elf/Link/Dyn/Loader/Defs.lean#L235-L240)
     states `ImageOk` (L222-229) of a `Process.Memory` directly.
   * The page-aligned base is a **trusted** loader fact: `PageBase` and `ExeLoadedP`, at L249-254.
   * `ElfBind.Placement`/`RoLoaded`
     ([`ElfBind/Defs.lean` L186-200](../../../Silmaril/Elf/Link/ElfBind/Defs.lean#L186-L200)) are
     facts about such a memory.

The two meet only as agreement propositions in
[`Elf/Bridge/Defs.lean`](../../../Silmaril/Elf/Bridge/Defs.lean): `Task.elfImage_agrees` (L100-103)
and `Task.roLoaded_of_exeLoaded` (L168-173). The DynElf form of the latter is proved
outright (`Exe.roLoaded_of_exeLoaded`).

The loader proves that BSS bytes are zero (`segment_bss_byte`, L174). An arbitrary
`LPS.Segment` still has a byte list whose length can differ from `size`, so a region that is
mapped but has no backing bytes is representable downstream.

### 1.3 ELF → LPS / load / process seams

| seam | from → to | source |
|---|---|---|
| records → image | `Formats.ELF` headers → `LPS.Segment`, `LPS.Image` | [`ELFImage.lean` L102-119](../../../Silmaril/Process/LPS/ELFImage.lean#L102-L119), [`MemImage.lean` L23-52](../../../Silmaril/Process/LPS/MemImage.lean#L23-L52) |
| records → x86 snapshot | headers + image → `X86Launch.Snapshot` | [`X86Launch.lean` L101-143](../../../Silmaril/Process/LPS/Machines/X86Launch.lean#L101-L143), [`ELFImageX86.lean` L29-30](../../../Silmaril/Process/LPS/ELFImageX86.lean#L29-L30) |
| image → process memory | `LPS.Segment` → `Process.Region` + bytes | [`ProcessMemory.lean` L38, L59-67](../../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L38-L67) |
| image → ISA init | `UserIsa.init : List Segment → …` | [`Isa.lean` L68](../../../Silmaril/Process/LPS/Isa.lean#L68) |
| image → machine region | `LPS.Image` → `Machine.Region.LoadedImage` | [`Process/Region/Defs.lean` L13-35](../../../Silmaril/Process/Region/Defs.lean#L13-L35) (no importers on main) |
| ELF header → machine region | `ProgramHeader` → `Mapping` (file-backed part only) | [`Elf/Region/Defs.lean` L20-35](../../../Silmaril/Elf/Region/Defs.lean#L20-L35) |
| AST ↔ loader readers | `Elf.File` → `DynElf` | [`Elf/Bridge/Defs.lean` L63-68](../../../Silmaril/Elf/Bridge/Defs.lean#L63-L68) |
| project shapes | `ELFImage.parse` as a relation | [`Project/Formats/Elf/Defs.lean` L35-43](../../../Silmaril/Project/Formats/Elf/Defs.lean#L35-L43) |

`Elf/Bridge/Defs.lean` is the only `Elf.*` → `Process.LPS` import edge in this list. The
memory model of [`Process/ImageAccess`](../../../Silmaril/Process/ImageAccess/Defs.lean#L31-L33)
is not connected to ELF loading: it imports only its contract and `Process.Memory`.

### 1.4 Process image and machine / ISA memory

| representation | source | shape | failure |
|---|---|---|---|
| `Process.Memory` | [`Process/Memory.lean` L55-107](../../../Silmaril/Process/Memory.lean#L55-L107) | ordered `List Region` (overlap allowed) and a sparse `BitVec 8` byte map | `permits`: **any** region holding the byte allows the access. `checkSpan` checks the whole non-wrapping span byte by byte. `readBacking` reads without checks. `readWith`/`readBytes`/`fetchBytes`/`writeBytes` are checked, and `none` merges a permission fault with missing backing |
| frame and range laws | [L128-199](../../../Silmaril/Process/Memory.lean#L128-L199), [L240-267](../../../Silmaril/Process/Memory.lean#L240-L267), [L349-529](../../../Silmaril/Process/Memory.lean#L349-L529) | `WritesWithin`, `writeBytes_*`, `readWith_sub_range`, `*_append` | `WellFormed` (L206-213) is page-aligned, disjoint and fully backed |
| LPS segments | [`LPS/MemImage.lean` L23-75](../../../Silmaril/Process/LPS/MemImage.lean#L23-L75) | ordered `Segment` list, perms as an `"rwx"` string | `findSegment` takes the **first** segment holding the whole span, then checks permission. This is not equivalent to `Process.Memory` when segments are adjacent or overlap |
| LPS overlay | [`LPS/Isa.lean` L106-154](../../../Silmaril/Process/LPS/Isa.lean#L106-L154) | `Word → Option Byte` over the read-only image | `applyUnmaps` sets bytes to `none`. The effect order is unmaps, zeros, copies, writes |
| LPS on `Process.Memory` | [`Machines/ProcessMemory.lean` L38-99](../../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L38-L99) | `viewByte`, `unmapRange` (regions **and** bytes), `zeroRange`, `copyRange` | the overlay correspondence is stated in the header (L22-25), **not proved** |
| x86 kernel model | [`X86/Sys/Defs.lean` L107-236](../../../Silmaril/X86/Sys/Defs.lean#L107-L236) | `cut`, `mapZero`, `brk`, `mmap`, `munmap`, `mprotect`, `mremap` | `munmap` and the shrinking `brk`/`mremap` change **regions only**, so the old bytes stay as unreachable backing |
| loaded image (Machine) | [`Machine/Region/Defs.lean` L53-86](../../../Silmaril/Machine/Region/Defs.lean#L53-L86) | `ByteSource`, `Mapping`, `translate`, `LoadedImage`, `DataCompatible` | `translate` with overlapping owners → `none` |
| LPS → loaded image | [`Process/Region/Defs.lean` L13-35](../../../Silmaril/Process/Region/Defs.lean#L13-L35) | `executableSource` (execute-checked `fetchBytes`); `loadedMapping` (X segments only) | `imageByte` needs **exactly one** owner plus a stored byte. `ofLoaded` with omitted data supplies no assumptions and never fills holes |
| routed image | [`Process/ImageAccess/Defs.lean` L21-63](../../../Silmaril/Process/ImageAccess/Defs.lean#L21-L63) | `Memory` + `route : Read → Route` | the route is chosen first. `.mapped` reads with checks (`none` → `.fault`). `.hidden` → `.unavailable`/`.ub`. `.delegate` checks only range and length, with no local permissions or backing |
| page store | [`Semantics/Page/Defs.lean` L13-29](../../../Silmaril/Semantics/Page/Defs.lean#L13-L29), `Step` L129-144 | abstract pages `absent`/`undef`/`defined` | reading an absent or undef page is **UB** in that page language. This is not `Process` semantics |
| partial reader | [`Machine/Memory/Defs.lean` L11-25](../../../Silmaril/Machine/Memory/Defs.lean#L11-L25) | `Nat → Option UInt8`, `ofReader`, `readByte?`, `point`, `footprint` | `none` means no byte is available, never an unknown value. Inverse and graph laws are in [`Thms.lean` L64-79](../../../Silmaril/Machine/Memory/Thms.lean#L64-L79) |
| possible values | [`Prelude/Cellwise/Defs.lean` L24-33](../../../Silmaril/Prelude/Cellwise/Defs.lean#L24-L33) | `Point α := Nat → Set α` | an empty fiber is absence, and several values are ambiguity. Neither is execution UB |
| SC / TSO memory systems | [`Process/Mt/Defs.lean` L116-167](../../../Silmaril/Process/Mt/Defs.lean#L116-L167) | `MemSys` over `Process.Memory`: `sc` (one memory) and `tso` (store buffers, `overlay`) | per-thread `view`; `synced` threads see the shared memory |
| DRF thread systems | [`Process/Mt/Drf/Defs.lean` L84-211](../../../Silmaril/Process/Mt/Drf/Defs.lean#L84-L211) | `Mem := Nat → Nat` cells, labels `Lab` (plain reads/writes, `sfence`), `ScStep`, `BStep` per `Model` | a separate, total cell memory, not `Process.Memory` |
| instruction memory events | [`X86/MemEvent/Defs.lean` L57-110](../../../Silmaril/X86/MemEvent/Defs.lean#L57-L110) | `Event` (kind, address, size), `readSet`/`writeSet`, `Agree`, `Patched` | locality theorems (`ext_local`, `ext8_local`, …) in `Thms.lean` |
| executable ops | [`Machine/Memory/Footprint/Defs.lean` L36-49](../../../Silmaril/Machine/Memory/Footprint/Defs.lean#L36-L49), [`Machine/PossibleMemory/Defs.lean` L13-88](../../../Silmaril/Machine/PossibleMemory/Defs.lean#L13-L88) | `restrictScope`, `eraseScope`, `overwriteScope`, `patchDefined`; `read`, `readFill`, `overwrite`, `copy`, `erase` | `readFill` turns holes into zero, as an explicit choice |

Memory per ISA state:
* x86 [`MState` L64-66](../../../Silmaril/X86/Machine.lean#L64-L66) holds a `Process.Memory`.
  The LPS x86 state wraps it, and its `readByte`/`writableByte` are `viewByte`
  ([`Machines/X86.lean`](../../../Silmaril/Process/LPS/Machines/X86.lean)).
* RISC-V LPS [`MachineState` L159-175](../../../Silmaril/RiscV/LPS/Machine.lean#L159-L175) holds an
  overlay `mem` and a `rom`, both `Word → Option Byte`, not a `Process.Memory`. The header of
  `ProcessMemory.lean` (L9) says RV64 keeps a `Process.Memory`; that sentence is stale.
* [`Syscall.State` L150-153](../../../Silmaril/Process/Syscall.lean#L150-L153) holds a
  `Process.Memory`, and its `Request` covers only read, write and exit.
  [`TypedSyscall`](../../../Silmaril/Process/TypedSyscall/Defs.lean#L10-L93) is ISA- and
  memory-agnostic (`Signature`, `Signature.Hom`, `Kernel.pull`, `Cpu.push`).
* The LPS memory syscalls are `Sys SyscallEffect` specs: `brkSpec`, `mmapSpec` and
  `munmapSpec` in [`Sys/Mmap.lean`](../../../Silmaril/Process/LPS/Sys/Mmap.lean), and
  `mremapSpec` and `mprotectSpec` in [`Sys/MmExt.lean`](../../../Silmaril/Process/LPS/Sys/MmExt.lean).

### 1.5 Tooling and semantic imports

* `tools/elf-staged` imports `Elf.Staged.*` and `Elf.Link.Dyn.Pages.Defs`. `tools/elf-pages`
  imports `Elf.Staged.Reader`/`Pinned`. The SQLite replay tools import `Elf.Corpus.*`,
  `Elf.LeafBundle.*`, `ElfBind.Thms` and `Dyn.Image.Thms`.
* No file under `tools/` imports `Formats.ELF.*`. The `Process.*` imports in tools are only
  inside generated-module string templates.
* No `Silmaril/**` module imports a tool root.
  [`release-manifest.json`](../../../tools/binaryen-lean/release-manifest.json) lists only Wasm
  roots, so ELF and Process have no runtime manifest yet.

### 1.6 Callers and imports (exact `import` lines, Silmaril + tools + tests)

| module | importers |
|---|---|
| `Formats.ELF.Reader` | 7 |
| `Elf.Parse.Defs` | 304 (299 generated corpus/pinned modules) |
| `Process.LPS.ELFImage` | 6 (`Elf/Bridge`, `Elf/Region/X86`, `Machine/Link/Blob`, `ELFImageX86`, `Project/Formats/Elf`, `X86/Link/Blob`) |
| `Process.LPS.MemImage` | 5 |
| `Process.Memory` | 17 |
| `Process.Region.Defs` | 0 |
| `Process.ImageAccess.Defs` | 3 |
| `X86.Sys.Defs` | 2 (`Libc/SysWrap`, `X86/Str9K`) |
| `Process.LPS.Machines.ProcessMemory` | 2 (`Machines/X86`, `ProcessMemorySupport`) |

### 1.7 Invariants and the proof / implementation views

* **Implementation views** are the executable functions: `ELFImage.parse`/`load`,
  `initialMemory`, `Memory.readWith`/`writeBytes`, the `X86.Sys` step and `Image.reader`.
* **Proof views** are predicates: `Parses`, `Placement`, `ExeLoaded`/`ExeLoadedP`, `ImageOk`,
  `RoLoaded`, `Memory.WellFormed`, `WritesWithin` and `LoadedImage.DataCompatible`.
* The checked links between the two are `parse_sound`, the `parsed_*` lemmas,
  `init_native_memory`, `Process/ImageAccess` `full_refines_owned`, and the `Machine.Memory`
  inverse and graph laws.
* The links that are **only stated** are `Task.elfImage_agrees` and the overlay ↔
  `Process.Memory` correspondence in the `ProcessMemory.lean` header.
* The links that are **trusted** are `PageBase`.

## 2. Nearby open pull requests (not dependencies; not edited)

| PR | scope | relation |
|---|---|---|
| [#883](https://github.com/hiloopai/silmaril-lean/pull/883) | `Elf.Load`: `ReadOnlyAt`, `LoadRangesAre`, `ImageLoaded F A base mem`, a bridge to `Process.Memory` reads; stacked on #851 | a third ELF → `Process.Memory` route, again a predicate on memory ("does not claim a loader produced it"). Once merged, it belongs in §1.2 |
| [#7511](https://github.com/hiloopai/silmaril-lean/pull/7511) | `Process.Memory` canonical backing projection, `Machine/Memory`, `PossibleMemory`, `Cellwise.Union` | owns `Process/Memory/Canonical` and the planned `Machine`/`MemoryLike`. No edits here |
| [#7514](https://github.com/hiloopai/silmaril-lean/pull/7514) | `Prelude.CellMap`, `ByteCells`, singleton cell policy | memory naming. Compatibility preview `335359860879da0218223c90a54374ef6409784f` keeps old `Point` defeq, imports and notation |
| [#7492](https://github.com/hiloopai/silmaril-lean/pull/7492) | `Cellwise` D/Top/Total transforms | projection draft |
| [#7455](https://github.com/hiloopai/silmaril-lean/pull/7455) | lossless ELF region partition, validator, fixture | ELF layout tooling |
| [#7452](https://github.com/hiloopai/silmaril-lean/pull/7452) | tagged byte trees (`TBytes`) and the sparse HDD relation | not on main. Main has [`Machine/HDD/Defs.lean`](../../../Silmaril/Machine/HDD/Defs.lean) (zero-padded read-only trees) and [`Prelude/Bytes/Defs.lean`](../../../Silmaril/Prelude/Bytes/Defs.lean) `KBytes` |

[#7517](https://github.com/hiloopai/silmaril-lean/pull/7517) (draft, audited at `2c71a229`) is an
earlier map-only draft from the same work. This guide **supersedes** it. Its useful items are
folded in here and marked "from #7517": the stage naming, the extra rows in §3, the
header-reader candidate and the dynamic-loading gate.

[#7506](https://github.com/hiloopai/silmaril-lean/pull/7506), the additive `Machine.Memory`
reader seam, landed as `2c71a229`. No file in §1 changed between that commit and `4167dde1`.

## 3. Duplicates and different semantics

| pair | verdict | exact condition / difference |
|---|---|---|
| `X86.Sys.cut rs a n` ([L107-111](../../../Silmaril/X86/Sys/Defs.lean#L107-L111)) vs `LPS.Machines.regionsSubtract rs lo hi` ([L45-55](../../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L45-L55)) | **duplicate on region lists** | equal for every list when `hi = a + n`, hence for `lo ≤ hi` (proved, §4). They can differ when `hi < lo` (proved witness) |
| `X86.Sys.munmap` vs `LPS.Machines.unmapRange` | **different** | X86 leaves the bytes in place. LPS erases the range's bytes modulo `2^64`. They can differ under `readBacking`, and some later remappings may expose the difference (a remap that reinitializes backing need not). The checked reads after one unmap agree under the sufficient projection conditions below, and that is not a trace-wide refinement |
| Raw `cutR` ([`Raw/Elf/Link/Dyn/Streams/Total.lean` L729](../../../Silmaril/Raw/Elf/Link/Dyn/Streams/Total.lean#L729)) vs `cut` | **different list** | always emits two pieces, possibly empty. It agrees on `permits` only (`any_cut`). It is Raw, not an API, and is out of scope |
| `Process.Memory.permits` vs `MemImage.findSegment` + permission | **different** | any-region-per-byte against the first whole-span segment. They disagree on adjacent coverage and on overlap |
| `Process.Region.imageByte` vs `ProcessMemorySupport.segmentsView` vs `findSegment` | **different overlap policy** | exactly one owner, against last-installed wins, against first fitting segment |
| `Elf.Region.executableMapping` vs `Process.Region.loadedMapping` | **different extent** | file-backed `[vaddr, vaddr + filesz)` against `[base, base + size)`, which includes BSS |
| `Formats.ELF.Segment` ([Types L82-93](../../../Silmaril/Formats/ELF/Types.lean#L82-L93)) vs `LPS.Segment` vs `Machine.Region.Segment` | **different types** | decoding-independent segment, LPS `"rwx"` string with bytes, and a label range. They are related by functions, not equal |
| `Process.Memory` `none` vs `ImageAccess` `.fault`/`.unavailable`/`.ub` vs `Page` UB vs `Cellwise` ∅ | **different meanings** | fault (permission or backing merged), routing policy, page-language UB, and absence. Do not identify them |
| `Machine.Memory` vs `PossibleMemory` | **related by laws** | `point`/`determinize` with the inverse laws. Owned by #7511/#7514 |
| `Machine.Memory` vs `Process.Memory` | **different** | a partial byte lookup, against permissioned regions with backing and span checks. A bridge must preserve lookup, region membership, permission checks and write/frame behaviour |
| `Machine.Memory.footprint` vs declared ELF/process extents | **different** | the actual support of a reader, against a claimed or validated interval. Equal only under a proved support-completeness theorem over the interval |
| `PossibleMemory.patch` vs `Footprint.patchDefined` | **different** | an offset copy into a set-valued point, against a left-biased overlay of defined bytes. Equating them needs the same address formula, hole policy and source/destination order |
| `Elf.Parse.read` vs `Elf.Staged.readLayout`/`readLoader` | **staged split** | a whole-AST parse, against sub-readers. They are related by `parses_iff` ([`Staged/Thms.lean` L37](../../../Silmaril/Elf/Staged/Thms.lean#L37)), not by replacing one reader with the other |
| `Elf.Parse.parse` vs `ELFImage.parse` | **different acceptance** | a general metadata parse (any `e_machine`), against a restricted `ET_EXEC` image parse (§1.2). Both consume the `Formats.ELF` record shapes |
| `Elf.Staged` spans vs `LPS.Segment` | **different** | a file offset and length, against initialized virtual-address bytes with permissions and BSS. Relating them needs a placement relation and an exact file/BSS byte theorem, so a type alias is invalid |
| `X86.MState` vs `LPS.UserIsa` state | **interface / instance** | concrete registers and memory, against an abstract interface with effects and access reports. An instance supplies every `UserIsa` field and obligation |
| `X86.MemEvent.Event` vs syscall events | **different** | instruction memory accesses, against externally observed I/O and syscall outcomes. Combine them only under an explicit labelled event sum and an observation projection |

**Sufficient conditions for checked reads to agree after an unmap.** Let `X86.Sys.munmap` and
`LPS.Machines.unmapRange` act on the same pre-state and the same range `[a, a + n)`. A later
checked read `readWith acc addr len` gives the same answer on both sides if all of the
following hold. These conditions are sufficient for this scoped observation, not necessary:
for example, a read that fails the permission check on both sides agrees regardless of
backing.
* `a + n ≤ 2^64`, so the range does not wrap, and `addr + len ≤ addressLimit`. LPS erases
  modulo `2^64`, but `cut` does not wrap.
* The region lists are equal after the unmap. §4 proves this for the same `(a, n)` from equal
  pre-states, so both sides have the same effective permissions.
* No mapping, `mprotect` or `mremap` touches the removed range in between.
* The checked observable backing is identical outside the removed range.

Inside the range both sides fault, because no region permits it. This is a statement about one
checked observation from one state. It is not proved here, and it gives no refinement of
traces or of `readBacking`.

### Decision record (phase-one convention)

This records the conventions agreed for phase one. It is **a convention, not a landed API**:
main has no range-first memory `Agrees`, and this pull request defines none. The memory
sibling (#7511/#7514) owns the memory definitions and their implementation. This guide only
fixes how later work states its claims.

1. **Range-first semantic agreement, label `Agrees`.** Two memories are compared on ranges
   first. The chosen label is **`Agrees`**, with the intended reading `Agrees s m m'`: memories
   `m` and `m'` agree on span `s : Span`. This fixes the label and the reading only. No
   declaration with this name exists on main, and its signature and home are for the memory
   sibling to decide. The point view
   (`Machine.Memory.point`, `Cellwise.Point`) and the executable reader
   (`Machine.Memory.readByte?`, `Process.Memory.readWith`) are **derived** from that range
   statement, and coherence laws tie them to it.
   * The nearest thing on main is
     [`X86.MemEvent.Agree R m m'` L99-100](../../../Silmaril/X86/MemEvent/Defs.lean#L99-L100). It
     takes a predicate, not a span, and it is specific to `Process.Memory`: equal region lists,
     equal bytes on `R`. Its laws are `Agree.refl` and `Agree.mono`
     ([`Thms.lean` L62-67](../../../Silmaril/X86/MemEvent/Thms.lean#L62-L67)).
   * A future `Agrees` either specialises to `X86.MemEvent.Agree` (with `R` the membership
     predicate of a span) or is related to it by a theorem. It is not a second, unrelated
     notion under a near-identical name.
2. **No redundant public aliases.** No public alias is added for a name that is internal-only
   or legacy. `cut`, `regionsSubtract` and `Region.subtract` keep their names and meaning, and
   the bridge in §4 is a theorem, not an alias. Compatibility aliases for `Point`/`CellMap` are
   decided by #7514.
3. **Existing vocabulary to build on, not to re-define:**
   * **Spans.** [`Span` L13-39](../../../Silmaril/Prelude/Span/Defs.lean#L13-L39) is a
     `(start, length)` pair. `stop` is `start + length`. `ofBounds start stop` rejects reversed
     bounds. `Fits` and `Within` give containment. The laws are `ofBounds_eq_none_iff`,
     `ofBounds_eq_some_iff` and `reconstruct_erase`/`erase_reconstruct`
     ([`Thms.lean` L12-48](../../../Silmaril/Prelude/Span/Thms.lean#L12-L48)).
     * `X86.Sys.cut` already takes `(start, length)`, while `regionsSubtract` takes
       `(start, stop)`.
     * The bridge in §4 states the stop as `a + n`, exactly the case where `ofBounds` succeeds.
       The reversed-bounds witness is the case `ofBounds` rejects.
   * **Windows.** `observe`/`marginal`/`saturate`
     ([`Cellwise/Window/Defs.lean` L84-91](../../../Silmaril/Prelude/Cellwise/Window/Defs.lean#L84-L91))
     relate a point to the windows it explains. The laws are `marginal_observe`,
     `marginal_le_iff`, `saturate_idem` and `consistent_iff_fixed`
     ([`Thms.lean` L68-120](../../../Silmaril/Prelude/Cellwise/Window/Thms.lean#L68-L120)).
     A window has an explicit start and length, so a range-first statement can be read as a
     window observation.
   * **Packing.** [`PackedNat bits` L100-106](../../../Silmaril/Prelude/PackedNat/Defs.lean#L100-L106)
     is little-endian: byte `j` is `val / 256 ^ j % 256`. The laws are `slice_eq`, `slice_byte`,
     `slice_setSlice_self` and `slice_setSlice_of_disjoint`
     ([`Thms.lean` L34-84](../../../Silmaril/Prelude/PackedNat/Thms.lean#L34-L84)). Multi-byte
     values in memory follow this layout rather than a new one.
4. **The ELF segment payload stage stops at bytes.** ELF and loader modules decide which bytes
   exist at which address: file bytes, BSS zeros, the boot stack (§1.2). Permissions and routing
   are separate stages: who may read, write or fetch is `Process.Memory.permits`/`checkSpan`, and
   whether a read is served locally, hidden or delegated is `ImageAccess.Route`.
   * A payload theorem does not mention permissions.
   * A permission or routing theorem takes the payload as given.
   * `Process.Region.loadedMapping`, which filters on `X`, and `ImageAccess` are on the
     permission/routing side.
5. **Established versus needed laws.** A law counts as established only when a theorem on main
   proves it (table below). `Task.*` propositions, header comments and roadmap items are needs.
6. **Names for stages.** `File`/`Ast.File` is a complete on-disk parse. `Layout` is metadata and
   byte spans without payloads. `Loader` is the dynamic-loader view. `Image` is initialized
   segments plus entry and stack metadata. `Memory` is always namespace-qualified:
   `Machine.Memory` is the deterministic partial reader, `Process.Memory` is permissioned
   mapped memory, and `Cellwise.Point`/`PossibleMemory` are set-valued. This naming is
   from #7517.
7. **Ownership.** `Process/Memory/Canonical`, `Machine`/`MemoryLike` (#7511), `CellMap`/`ByteCells`
   (#7514) and the projection transforms (#7492) are not duplicated here. The UB census is not
   repeated.

### Laws: established versus needed

| law | status | source |
|---|---|---|
| `Machine.Memory` reader ↔ point: `readByte?_ofReader`, `ofReader_readByte?`, `mem_point_iff_readByte?`, `ofPoint_point`/`point_ofPoint` | established | [`Machine/Memory/Thms.lean` L54-79](../../../Silmaril/Machine/Memory/Thms.lean#L54-L79) |
| window closure: `marginal_observe`, `saturate_idem` | established | [`Window/Thms.lean` L68-120](../../../Silmaril/Prelude/Cellwise/Window/Thms.lean#L68-L120) |
| span bounds: `ofBounds_eq_some_iff` | established | [`Span/Thms.lean` L16](../../../Silmaril/Prelude/Span/Thms.lean#L16) |
| packing: `slice_setSlice_self`, `slice_setSlice_of_disjoint` | established | [`PackedNat/Thms.lean` L81-84](../../../Silmaril/Prelude/PackedNat/Thms.lean#L81-L84) |
| `Process.Memory` frame and range: `WritesWithin.*`, `writeBytes_*`, `readWith_sub_range`, `*_append` | established | [`Process/Memory.lean` L128-529](../../../Silmaril/Process/Memory.lean#L128-L529) |
| predicate agreement on `Process.Memory`: `X86.MemEvent.Agree.refl`/`mono` | established | [`MemEvent/Thms.lean` L62-67](../../../Silmaril/X86/MemEvent/Thms.lean#L62-L67) |
| ELF parse → LPS bytes: `parse_sound`, `segment_file_byte`, `segment_bss_byte`, `parsed_segments_disjoint` | established | [`ELFImage.lean` L140-203](../../../Silmaril/Process/LPS/ELFImage.lean#L140-L203) |
| launched memory is `initialMemory`: `init_native_memory` | established (`rfl`) | [`X86Launch.lean` L171-174](../../../Silmaril/Process/LPS/Machines/X86Launch.lean#L171-L174) |
| `cut = regionsSubtract` on ordered bounds | established by this PR | §4 |
| DRF ⇒ SC for the `Mt/Drf` thread systems: `drf_sc`, `drf_sc_safety` | established (for that model) | [`Mt/Drf/Thms.lean` L39-56](../../../Silmaril/Process/Mt/Drf/Thms.lean#L39-L56) |
| range `Agrees` ⇒ point and reader coherence | **needed** | owned by the memory sibling |
| range `Agrees` ↔ `X86.MemEvent.Agree` on `Process.Memory` | **needed** | — |
| LPS overlay ↔ `Process.Memory` effect correspondence | **needed** (stated in the header only) | [`ProcessMemory.lean` L22-25](../../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L22-L25) |
| `Task.elfImage_agrees` (AST parse = LPS records) | **needed** | [`Elf/Bridge/Defs.lean` L100-103](../../../Silmaril/Elf/Bridge/Defs.lean#L100-L103) |
| `initialMemory` satisfies `Dyn.ExeLoaded`/#883 `ImageLoaded` | **needed** | — |
| `findSegment`/`imageByte`/`segmentsView` agree on a stated fragment: disjoint segments, each read inside one segment, backing complete up to `size`, permission filter matched, no wrap | **needed**; disjointness alone is not enough | §3, §5 overlap |
| page base alignment `PageBase` | **trusted**, not provable from the file | [`Loader/Defs.lean` L249](../../../Silmaril/Elf/Link/Dyn/Loader/Defs.lean#L249) |

### Ranked safe dedup candidates

1. **`cut` ↔ `regionsSubtract`, as an additive bridge.** Done in this change (§4). The
   condition is `hi = a + n`, or `lo ≤ hi`.
2. **A wrapper or extraction (`cut := regionsSubtract …` or the reverse), not yet.** Defining `cut`
   through `regionsSubtract` would make `X86.Sys.Defs` import `Process.LPS.Isa`, and it would
   change the term that `Libc.SysWrap`, `X86.Str9K` and the allocator corpus proofs reduce
   through. Defining `regionsSubtract` through `cut` changes its value for `hi < lo`. Both
   would need the importers rebuilt and a decision on which region owns region-list
   subtraction, likely `Process.Memory`.
3. **The `munmap`/`unmapRange` dedup, not safe.** The byte semantics differ (above).
4. **The overlap policies (`imageByte`/`segmentsView`/`findSegment`), not dedup.** They are
   different semantics, and disjointness alone does not make them agree:
   * `findSegment` needs the whole span inside one segment, while `Process.Memory.permits`
     covers a span byte by byte across adjacent regions;
   * the permission filters differ (`loadedMapping` keeps only `X`);
   * backing can fall short of `size`, and BSS is part of the bytes;
   * `findSegment` uses `Int` bounds, and `installWrapping` wraps modulo `2^64`.

   Any relation states all four conditions.
5. **Extracting the shared ELF header readers, later.** `Elf.Parse` and `ELFImage.parse` read
   the same record shapes. Extraction needs equality of the accepted byte sequences, offsets,
   failures and record fields. The regression targets would be the `Elf.Parse` theorems,
   `parse_sound` and the `parsed_*` lemmas. Their rejection policies differ, so this needs its
   own reviewed module (from #7517).

## 4. The change in this pull request

[`Silmaril/Process/LPS/Machines/RegionsSubtract.lean`](../../../Silmaril/Process/LPS/Machines/RegionsSubtract.lean)
is a new leaf module that imports `ProcessMemory` and `X86.Sys.Defs`. Nothing imports it.
It changes no definition.

* `cut_eq_regionsSubtract : X86.Sys.cut rs a n = regionsSubtract rs a (a + n)`
* `regionsSubtract_eq_cut (h : lo ≤ hi) : regionsSubtract rs lo hi = X86.Sys.cut rs lo (hi - lo)`
* `regionsSubtract_reversed_ne_cut`: one concrete witness that the order hypothesis is needed,
  `regionsSubtract [⟨0,10,rw⟩] 6 4 ≠ cut [⟨0,10,rw⟩] 6 (4 - 6)`
* `decide` fixtures for a split, both boundaries, a covering range, an empty range (which
  splits, so it is not the identity), an empty region, and reversed bounds.

The module is matched by the `Silmaril.Process.+` glob of the `Silmaril` library, so
`make check` builds it. No production module gains an `X86.Sys` import.

```sh
lake build --wfail Silmaril.Process.LPS.Machines.RegionsSubtract
```

## 5. Roadmap gates

Each later step must cite this map. It must also state which row of §3 it changes and pass
its gate before any broad implementation.

| later work | gate |
|---|---|
| memory signature (`MemoryLike`, #7511) | Laws are range-first: `Agrees s m m'` on `s : Span` (label only, §3), with the point and reader views derived. Each instance says which `none` it means (§3 last rows). `Process.Memory` instances keep the any-region `permits` and do not adopt `findSegment` |
| typed syscall composition and refinement | It builds on `TypedSyscall.Signature.Hom` and `step_push_iff`. The memory calls (`mmap`, `munmap`, `brk`, `mremap`, `mprotect`) share one response ABI: the result or `-errno` the caller sees. Hidden storage effects, such as stale backing in X86 against erased bytes in LPS, stay in the hidden state and are **not** part of the response type. A refinement between the two relates hidden states through an observation projection. For one unmap step that projection needs at least the conditions listed in §3, and it does not claim trace-wide equality |
| observation projections | `/proc` (absent on main), descriptors and network (`LPS/State.lean` `FsState`/`fds`, `Sys/FdEvents`, `Sys/Socket`), `MemEvent` events, LPS traces and loader effects are **projections**, not inverses. A projection lemma names its source, states what it hides and how much it covers, and claims no inverse and no equivalence by default. No theorem recovers process state from a projection |
| overlap | The three overlap policies stay distinct: `findSegment` takes the first segment holding the whole span, `segmentsView` lets the last write win, and `imageByte` needs exactly one owner. Disjointness (`Memory.WellFormed`, `parsed_segments_disjoint`) is a condition of the proposed simple fragment, not a logical necessity for agreement on a given query. A relation also states single-segment containment against bytewise adjacent coverage, the permission filter, backing and BSS up to `size`, and the range and wrapping bounds. Any later unification picks exactly one owner, never a first-owner guess |
| SC / DRF | Builds on the existing `Process/Mt` `MemSys` (`sc`, `tso`) and `Mt/Drf`. It starts no new memory-model hierarchy. Before any implementation, a proposal states four things. (1) **Initialized shared state**: the initial shared memory is the loaded image (`initialMemory`) with an owner for each cell. The DRF cells (`Nat → Nat`) are tied to `Process.Memory` bytes by an explicit encoding (`PackedNat` little-endian) and a stated refinement, and so is the shared-store note ([process-shared-store-sc.md](process-shared-store-sc.md)). (2) **Event atomicity and schedule**: which `MemEvent` events are single-copy atomic (`Event.singleCopy`), which steps are atomic `sync` steps, and that the `Mt` scheduler is nondeterministic over steppable threads, with syscalls requiring `synced` threads ([`Mt/Defs.lean` L66-70](../../../Silmaril/Process/Mt/Defs.lean#L66-L70)). (3) **Happens-before and races**: main has no explicit happens-before relation. Race freedom is the ownership certificate `Cert` ([`Mt/Drf/Defs.lean` L239-251](../../../Silmaril/Process/Mt/Drf/Defs.lean#L239-L251)), so a proposal either uses `Cert` or proves its happens-before notion implies it. (4) **The model theorem**: a `drf_sc`-style statement for the chosen `Model`, saying which outcomes are preserved. Phase one adds no DRF theorem |
| partial-image ownership | `ImageAccess` `.hidden`/`.delegate` and `Process.Region.ofLoaded` with omitted data are the existing shapes. Ownership is exactly one owner (`imageByte`), never a first-owner guess, and omitted data is never filled with zeros |
| label and control modeling | `Machine.Region` `Label`/`Segment`/`translate` is the place for it. Before any implementation, a proposal states four things. (1) **Decode**: which decoder tower is used, over which bytes. (2) **Relocation**: file bytes or relocated bytes, using the untouched-range facts (#883 `Unrelocated`). (3) **Successors**: the next-PC set of each instruction, including indirect edges. (4) **Outcomes**: kept distinct, with fault (`ImageAccess.Stop.fault`), unavailable and UB on one side and normal return and divergence on the other, and no one of them read as another. It also states whether the domain is **open** (unknown targets and external calls are delegated or unknown, not UB) or **closed** (every target enumerated). No behavior-set order is claimed. Adding allowed targets may remove UB while adding successful behaviors, so any monotonicity theorem must choose or refine the order explicitly. ELF `executableMapping` (file-backed) and LPS `loadedMapping` (with BSS) stay distinct until an extent hypothesis relates them |
| dynamic `.so` loading | Needs relocation and link preconditions, compatible footprints and frames, and concretizations. The static `ELFImage` loader deliberately provides none of these (from #7517) |
| ELF → memory routes | LPS `initialMemory`, `Dyn.ExeLoaded` and #883 `ImageLoaded` are three routes. Unify them only through a proved instance of `Task.elfImage_agrees` and a theorem that `initialMemory` satisfies the relevant predicate, not by renaming |

Smaller follow-ups found by this audit:
* the RV64 sentence in the `ProcessMemory.lean` header is stale;
* [`LPSX86Parity.md` "ELF convention"](../../LPSX86Parity.md) cites modules that do not exist
  on main (`ELFImage.fromCst`, `ELFImageCst`, …).

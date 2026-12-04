# ELF, loader, process image and machine memory: a source map

This guide maps what main already has, from ELF bytes on disk to the memory an ISA step reads.
It records which definitions are duplicates and which only look alike, and it sets the gates
that later memory, syscall and observation work must pass. It introduces no hierarchy and no
semantics. Every claim links to source at main
[`4167dde139`](https://github.com/hiloopai/silmaril-lean/tree/4167dde1391c58699e7b4078d08003b66d10a134).
Line anchors are relative to that commit.

Related guides cover single layers in more depth, so this one links to them rather than
repeating them: [ELF process support](elf.md#layers), [the staged ELF API](elf-staged-api.md),
[dynamic loading](dyn.md#layers), [region adapters](region-adapters.md),
[instruction reads through process images](process-image-access.md),
[the typed user/kernel boundary](typed-syscall.md), [process memory and I/O contracts](../LinuxProcess.md#memory)
and [LPS memory management](../LPSProcess.md#memory-management-sysmmap-sysmmext).

## 1. Stages

### 1.1 ELF on disk: raw, typed, layout

| stage | source | what it is |
|---|---|---|
| raw records | [`Formats/ELF/Types.lean` L18-77](../../Silmaril/Formats/ELF/Types.lean#L18-L77) | `Header`, `ProgramHeader`, `SectionHeader`, `Symbol`, `Rela`: the `e_*`, `p_*` and `sh_*` fields as `Nat`s |
| raw readers | [`Formats/ELF/Reader.lean` L26-115](../../Silmaril/Formats/ELF/Reader.lean#L26-L115) | `readHeader`, `readProgramHeaders`, `readSectionHeaders`, `slice` |
| header profile | [`Formats/ELF/HeaderSlice/Defs.lean` L107-122](../../Silmaril/Formats/ELF/HeaderSlice/Defs.lean#L107-L122) | `Valid`, `decode` |
| loader's raw view | [`Elf/Link/Dyn/Elf/Defs.lean` L156-183](../../Silmaril/Elf/Link/Dyn/Elf/Defs.lean#L156-L183) | `Phdr` and `phdrs`, the six fields ld.so reads, guarded by magic, class, `EM_X86_64` and `e_phentsize = 56` |
| lossless trees | [`Formats/ELF/Cst/Types.lean` L80-123](../../Silmaril/Formats/ELF/Cst/Types.lean#L80-L123), [`Formats/ELF/Ast/Types.lean` L122-154](../../Silmaril/Formats/ELF/Ast/Types.lean#L122-L154) | `Cst.File` and the byte-layout `Ast.File`, each with `Lossless` |
| typed AST | [`Elf/Ast/Defs.lean` L188-247](../../Silmaril/Elf/Ast/Defs.lean#L188-L247) | `Body`, `Section`, `File`, `Kind`; the `PT_*`, `SHT_*` and `DT_*` constants are plain `def`s (L49-92) |
| checked parse | [`Elf/Parse/Defs.lean` L339-365](../../Silmaril/Elf/Parse/Defs.lean#L339-L365) | `read`, `parse` and `Parses F A`. The parse is the specification, and every fact in `Elf.Facts` is an existential over it |
| staged layout | [`Elf/Staged/Defs.lean` L72-181](../../Silmaril/Elf/Staged/Defs.lean#L72-L181) | `Layout`, `readLayout`, `LayoutIs`, `segmentOf`, `vaddrOf`, `offsetOf`, `boundsOk` |
| placement rule | [`Elf/Facts/Defs.lean` L71-74](../../Silmaril/Elf/Facts/Defs.lean#L71-L74) | `Placement F base`: base 0 for `ET_EXEC`, 4096-aligned for `ET_DYN`, `filesz ≤ memsz`, below `2^47` |
| LPS load validity | [`Process/LPS/ELFImage.lean` L52-96](../../Silmaril/Process/LPS/ELFImage.lean#L52-L96) | `segment` (file slice, then zero-filled BSS), `Disjoint`, `ValidLoad`, `HoldsPhdrTable` |
| static link | [`Formats/ELF/Link/Defs.lean` L23-166](../../Silmaril/Formats/ELF/Link/Defs.lean#L23-L166) | the `ET_REL` section linker; no process image |

### 1.2 Loader stages

Main has **two loader models, with no shared types**.

1. **The LPS image loader**, a function. ELF bytes go through `Formats.ELF` readers to
   `ELFImage.Records` and then to an `LPS.Image`, which becomes a `Process.Memory`.
   * [`ELFImage.parse` L128-133](../../Silmaril/Process/LPS/ELFImage.lean#L128-L133): parses the
     records and checks `RecordsValid`. The parse lemmas at L140-203 cover the file and BSS
     bytes and disjointness.
   * [`ELFImage.load` L256-259](../../Silmaril/Process/LPS/ELFImage.lean#L256-L259): gated by
     `ImageWf`.
   * [`ELFImageX86.loadX86` L87-89](../../Silmaril/Process/LPS/ELFImageX86.lean#L87-L89): the x86
     snapshot.
   * [`Run.entryStackImage`/`initConfig` L181-200](../../Silmaril/Process/LPS/Run.lean#L181-L200):
     the boot stack with PHDRs, argv/envp, auxv and entropy.
   * [`ProcessMemory.initialMemory` L59-67](../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L59-L67):
     segment regions plus an rw stack region. Segment bytes are installed in order, so a later
     segment wins on overlap.
   * [`X86Launch.init_native_memory` L171-174](../../Silmaril/Process/LPS/Machines/X86Launch.lean#L171-L174):
     proves by `rfl` that this is the launched memory.
2. **The dynamic-loader relation**, a predicate over a memory.
   * [`Elf.Link.Dyn.ExeLoaded` L235-240](../../Silmaril/Elf/Link/Dyn/Loader/Defs.lean#L235-L240)
     states `ImageOk` (L222-229) of a `Process.Memory` directly.
   * The page-aligned base is a **trusted** loader fact: `PageBase` and `ExeLoadedP`, at L249-254.
   * `ElfBind.Placement`/`RoLoaded`
     ([`ElfBind/Defs.lean` L186-200](../../Silmaril/Elf/Link/ElfBind/Defs.lean#L186-L200)) are
     facts about such a memory.

The two meet only as agreement propositions in
[`Elf/Bridge/Defs.lean`](../../Silmaril/Elf/Bridge/Defs.lean): `Task.elfImage_agrees` (L100-103)
and `Task.roLoaded_of_exeLoaded` (L168-173). The DynElf form of the latter is proved
outright (`Exe.roLoaded_of_exeLoaded`).

The loader proves that BSS bytes are zero (`segment_bss_byte`, L174). An arbitrary
`LPS.Segment` still has a byte list whose length can differ from `size`, so a region that is
mapped but has no backing bytes is representable downstream.

### 1.3 ELF → LPS / load / process seams

| seam | from → to | source |
|---|---|---|
| records → image | `Formats.ELF` headers → `LPS.Segment`, `LPS.Image` | [`ELFImage.lean` L102-119](../../Silmaril/Process/LPS/ELFImage.lean#L102-L119), [`MemImage.lean` L23-52](../../Silmaril/Process/LPS/MemImage.lean#L23-L52) |
| records → x86 snapshot | headers + image → `X86Launch.Snapshot` | [`X86Launch.lean` L101-143](../../Silmaril/Process/LPS/Machines/X86Launch.lean#L101-L143), [`ELFImageX86.lean` L29-30](../../Silmaril/Process/LPS/ELFImageX86.lean#L29-L30) |
| image → process memory | `LPS.Segment` → `Process.Region` + bytes | [`ProcessMemory.lean` L38, L59-67](../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L38-L67) |
| image → ISA init | `UserIsa.init : List Segment → …` | [`Isa.lean` L68](../../Silmaril/Process/LPS/Isa.lean#L68) |
| image → machine region | `LPS.Image` → `Machine.Region.LoadedImage` | [`Process/Region/Defs.lean` L13-35](../../Silmaril/Process/Region/Defs.lean#L13-L35) (no importers on main) |
| ELF header → machine region | `ProgramHeader` → `Mapping` (file-backed part only) | [`Elf/Region/Defs.lean` L20-35](../../Silmaril/Elf/Region/Defs.lean#L20-L35) |
| AST ↔ loader readers | `Elf.File` → `DynElf` | [`Elf/Bridge/Defs.lean` L63-68](../../Silmaril/Elf/Bridge/Defs.lean#L63-L68) |
| project shapes | `ELFImage.parse` as a relation | [`Project/Formats/Elf/Defs.lean` L35-43](../../Silmaril/Project/Formats/Elf/Defs.lean#L35-L43) |

`Elf/Bridge/Defs.lean` is the only `Elf.*` → `Process.LPS` import edge in this list. The
memory model of [`Process/ImageAccess`](../../Silmaril/Process/ImageAccess/Defs.lean#L31-L33)
is not connected to ELF loading: it imports only its contract and `Process.Memory`.

### 1.4 Process image and machine / ISA memory

| representation | source | shape | failure |
|---|---|---|---|
| `Process.Memory` | [`Process/Memory.lean` L55-107](../../Silmaril/Process/Memory.lean#L55-L107) | ordered `List Region` (overlap allowed) and a sparse `BitVec 8` byte map | `permits`: **any** region holding the byte allows the access. `checkSpan` checks the whole non-wrapping span byte by byte. `readBacking` reads without checks. `readWith`/`readBytes`/`fetchBytes`/`writeBytes` are checked, and `none` merges a permission fault with missing backing |
| frame and range laws | [L128-199](../../Silmaril/Process/Memory.lean#L128-L199), [L240-267](../../Silmaril/Process/Memory.lean#L240-L267), [L349-529](../../Silmaril/Process/Memory.lean#L349-L529) | `WritesWithin`, `writeBytes_*`, `readWith_sub_range`, `*_append` | `WellFormed` (L206-213) is page-aligned, disjoint and fully backed |
| LPS segments | [`LPS/MemImage.lean` L23-75](../../Silmaril/Process/LPS/MemImage.lean#L23-L75) | ordered `Segment` list, perms as an `"rwx"` string | `findSegment` takes the **first** segment holding the whole span, then checks permission. This is not equivalent to `Process.Memory` when segments are adjacent or overlap |
| LPS overlay | [`LPS/Isa.lean` L106-154](../../Silmaril/Process/LPS/Isa.lean#L106-L154) | `Word → Option Byte` over the read-only image | `applyUnmaps` sets bytes to `none`. The effect order is unmaps, zeros, copies, writes |
| LPS on `Process.Memory` | [`Machines/ProcessMemory.lean` L38-99](../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L38-L99) | `viewByte`, `unmapRange` (regions **and** bytes), `zeroRange`, `copyRange` | the overlay correspondence is stated in the header (L22-25), **not proved** |
| x86 kernel model | [`X86/Sys/Defs.lean` L107-236](../../Silmaril/X86/Sys/Defs.lean#L107-L236) | `cut`, `mapZero`, `brk`, `mmap`, `munmap`, `mprotect`, `mremap` | `munmap` and the shrinking `brk`/`mremap` change **regions only**, so the old bytes stay as unreachable backing |
| loaded image (Machine) | [`Machine/Region/Defs.lean` L53-86](../../Silmaril/Machine/Region/Defs.lean#L53-L86) | `ByteSource`, `Mapping`, `translate`, `LoadedImage`, `DataCompatible` | `translate` with overlapping owners → `none` |
| LPS → loaded image | [`Process/Region/Defs.lean` L13-35](../../Silmaril/Process/Region/Defs.lean#L13-L35) | `executableSource` (execute-checked `fetchBytes`); `loadedMapping` (X segments only) | `imageByte` needs **exactly one** owner plus a stored byte. `ofLoaded` with omitted data supplies no assumptions and never fills holes |
| routed image | [`Process/ImageAccess/Defs.lean` L21-63](../../Silmaril/Process/ImageAccess/Defs.lean#L21-L63) | `Memory` + `route : Read → Route` | the route is chosen first. `.mapped` reads with checks (`none` → `.fault`). `.hidden` → `.unavailable`/`.ub`. `.delegate` checks only range and length, with no local permissions or backing |
| page store | [`Semantics/Page/Defs.lean` L13-29](../../Silmaril/Semantics/Page/Defs.lean#L13-L29), `Step` L129-144 | abstract pages `absent`/`undef`/`defined` | reading an absent or undef page is **UB** in that page language. This is not `Process` semantics |
| partial reader | [`Machine/Memory/Defs.lean` L11-25](../../Silmaril/Machine/Memory/Defs.lean#L11-L25) | `Nat → Option UInt8`, `ofReader`, `readByte?`, `point`, `footprint` | `none` means no byte is available, never an unknown value. Inverse and graph laws are in [`Thms.lean` L64-79](../../Silmaril/Machine/Memory/Thms.lean#L64-L79) |
| possible values | [`Prelude/PossibleString/Defs.lean` L24-33](../../Silmaril/Prelude/PossibleString/Defs.lean#L24-L33) | `Point α := Nat → Set α` | an empty fiber is absence, and several values are ambiguity. Neither is execution UB |
| executable ops | [`Machine/Memory/Footprint/Defs.lean` L36-49](../../Silmaril/Machine/Memory/Footprint/Defs.lean#L36-L49), [`Machine/PossibleMemory/Defs.lean` L13-88](../../Silmaril/Machine/PossibleMemory/Defs.lean#L13-L88) | `restrictScope`, `eraseScope`, `overwriteScope`, `patchDefined`; `read`, `readFill`, `overwrite`, `copy`, `erase` | `readFill` turns holes into zero, as an explicit choice |

Memory per ISA state:
* x86 [`MState` L64-66](../../Silmaril/X86/Machine.lean#L64-L66) holds a `Process.Memory`.
  The LPS x86 state wraps it, and its `readByte`/`writableByte` are `viewByte`
  ([`Machines/X86.lean`](../../Silmaril/Process/LPS/Machines/X86.lean)).
* RISC-V LPS [`MachineState` L159-175](../../Silmaril/RiscV/LPS/Machine.lean#L159-L175) holds an
  overlay `mem` and a `rom`, both `Word → Option Byte`, not a `Process.Memory`. The header of
  `ProcessMemory.lean` (L9) says RV64 keeps a `Process.Memory`; that sentence is stale.
* [`Syscall.State` L150-153](../../Silmaril/Process/Syscall.lean#L150-L153) holds a
  `Process.Memory`, and its `Request` covers only read, write and exit.
  [`TypedSyscall`](../../Silmaril/Process/TypedSyscall/Defs.lean#L10-L93) is ISA- and
  memory-agnostic (`Signature`, `Signature.Hom`, `Kernel.pull`, `Cpu.push`).
* The LPS memory syscalls are `Sys SyscallEffect` specs: `brkSpec`, `mmapSpec` and
  `munmapSpec` in [`Sys/Mmap.lean`](../../Silmaril/Process/LPS/Sys/Mmap.lean), and
  `mremapSpec` and `mprotectSpec` in [`Sys/MmExt.lean`](../../Silmaril/Process/LPS/Sys/MmExt.lean).

### 1.5 Tooling and semantic imports

* `tools/elf-staged` imports `Elf.Staged.*` and `Elf.Link.Dyn.Pages.Defs`. `tools/elf-pages`
  imports `Elf.Staged.Reader`/`Pinned`. The SQLite replay tools import `Elf.Corpus.*`,
  `Elf.LeafBundle.*`, `ElfBind.Thms` and `Dyn.Image.Thms`.
* No file under `tools/` imports `Formats.ELF.*`. The `Process.*` imports in tools are only
  inside generated-module string templates.
* No `Silmaril/**` module imports a tool root.
  [`release-manifest.json`](../../tools/binaryen-lean/release-manifest.json) lists only Wasm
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
| [#7511](https://github.com/hiloopai/silmaril-lean/pull/7511) | `Process.Memory` canonical backing projection, `Machine/Memory`, `PossibleMemory`, `PossibleString.Union` | owns `Process/Memory/Canonical` and the planned `Machine`/`MemoryLike`. No edits here |
| [#7514](https://github.com/hiloopai/silmaril-lean/pull/7514) | `Prelude.CellMap`, `ByteCells`, singleton cell policy | memory naming. Compatibility preview `335359860879da0218223c90a54374ef6409784f` keeps old `Point` defeq, imports and notation |
| [#7492](https://github.com/hiloopai/silmaril-lean/pull/7492) | `PossibleString` D/Top/Total transforms | projection draft |
| [#7455](https://github.com/hiloopai/silmaril-lean/pull/7455) | lossless ELF region partition, validator, fixture | ELF layout tooling |
| [#7452](https://github.com/hiloopai/silmaril-lean/pull/7452) | tagged byte trees (`TBytes`) and the sparse HDD relation | not on main. Main has [`Machine/HDD/Defs.lean`](../../Silmaril/Machine/HDD/Defs.lean) (zero-padded read-only trees) and [`Prelude/Bytes/Defs.lean`](../../Silmaril/Prelude/Bytes/Defs.lean) `KBytes` |

[#7506](https://github.com/hiloopai/silmaril-lean/pull/7506), the additive `Machine.Memory`
reader seam, landed as `2c71a229`. No file in §1 changed between that commit and `4167dde1`.

## 3. Duplicates and different semantics

| pair | verdict | exact condition / difference |
|---|---|---|
| `X86.Sys.cut rs a n` ([L107-111](../../Silmaril/X86/Sys/Defs.lean#L107-L111)) vs `LPS.Machines.regionsSubtract rs lo hi` ([L45-55](../../Silmaril/Process/LPS/Machines/ProcessMemory.lean#L45-L55)) | **duplicate on region lists** | equal for every list when `hi = a + n`, hence for `lo ≤ hi` (proved, §4). They can differ when `hi < lo` (proved witness) |
| `X86.Sys.munmap` vs `LPS.Machines.unmapRange` | **different** | X86 leaves the bytes in place. LPS erases the range's bytes modulo `2^64`. They read the same through permission-checked access but differ under `readBacking` and later remapping |
| Raw `cutR` ([`Raw/Elf/Link/Dyn/Streams/Total.lean` L729](../../Silmaril/Raw/Elf/Link/Dyn/Streams/Total.lean#L729)) vs `cut` | **different list** | always emits two pieces, possibly empty. It agrees on `permits` only (`any_cut`). It is Raw, not an API, and is out of scope |
| `Process.Memory.permits` vs `MemImage.findSegment` + permission | **different** | any-region-per-byte against the first whole-span segment. They disagree on adjacent coverage and on overlap |
| `Process.Region.imageByte` vs `ProcessMemorySupport.segmentsView` vs `findSegment` | **different overlap policy** | exactly one owner, against last-installed wins, against first fitting segment |
| `Elf.Region.executableMapping` vs `Process.Region.loadedMapping` | **different extent** | file-backed `[vaddr, vaddr + filesz)` against `[base, base + size)`, which includes BSS |
| `Formats.ELF.Segment` ([Types L82-93](../../Silmaril/Formats/ELF/Types.lean#L82-L93)) vs `LPS.Segment` vs `Machine.Region.Segment` | **different types** | decoding-independent segment, LPS `"rwx"` string with bytes, and a label range. They are related by functions, not equal |
| `Process.Memory` `none` vs `ImageAccess` `.fault`/`.unavailable`/`.ub` vs `Page` UB vs `PossibleString` ∅ | **different meanings** | fault (permission or backing merged), routing policy, page-language UB, and absence. Do not identify them |
| `Machine.Memory` vs `PossibleMemory` | **related by laws** | `point`/`determinize` with the inverse laws. Owned by #7511/#7514 |

### Decision record

* **Names.** No new public aliases. The legacy names (`cut`, `regionsSubtract`, `Region.subtract`)
  keep their meaning. An alias that only renames an internal legacy name is not added.
* **Type and operation boundaries.** Semantic memory agreement is stated on ranges first. A
  span is `Span.Absolute (start, length)`
  ([`Prelude/Span/Defs.lean` L13-29](../../Silmaril/Prelude/Span/Defs.lean#L13-L29)), with
  `ofBounds` rejecting reversed bounds. `cut` takes a start and a length, and `regionsSubtract`
  takes a start and an end, so the bridge states the end as `a + n`, exactly where
  `ofBounds` would succeed. The point view and the executable reader are derived and must stay
  coherent with the range view. Window observation follows `observe`/`marginal`/`saturate`
  ([`PossibleString/Window/Defs.lean` L84-91](../../Silmaril/Prelude/PossibleString/Window/Defs.lean#L84-L91)).
  Packed widths follow `PackedNat`
  ([`Prelude/PackedNat/Defs.lean` L100-106](../../Silmaril/Prelude/PackedNat/Defs.lean#L100-L106)).
* **ELF stage boundary.** The payload stage, meaning the bytes and BSS of a segment, is separate
  from permission and routing. ELF modules decide which bytes exist where.
  `Process.Memory` permissions and `ImageAccess` routes decide who may read them.
* **Checked versus needed laws.** A law is listed as checked only when a theorem on main proves
  it. Stated `Task.*` propositions and header claims are needs, not results.
* **Compatibility and ownership.** `Process/Memory/Canonical`, `Machine`/`MemoryLike`, `CellMap`
  and `ByteCells` belong to #7511/#7514. The UB census is not repeated here.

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
   different semantics. Unify them only behind an explicit overlap hypothesis such as
   `Memory.WellFormed` disjointness, which would make all three agree.

## 4. The change in this pull request

[`Silmaril/Process/LPS/Machines/RegionsSubtract.lean`](../../Silmaril/Process/LPS/Machines/RegionsSubtract.lean)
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
| memory signature (`MemoryLike`, #7511) | Laws are range-first: agreement on `Span.Absolute`, with the point and reader views derived. Each instance says which `none` it means (§3 last rows). `Process.Memory` instances keep the any-region `permits` and do not adopt `findSegment` |
| typed syscall composition and refinement | It builds on `TypedSyscall.Signature.Hom` and `step_push_iff`. The memory calls (`mmap`, `munmap`, `brk`, `mremap`, `mprotect`) first get a signature whose response type names the `X86.Sys`/LPS difference (stale backing against erased). Refinement between the two must state the observation under which they agree, namely permission-checked reads |
| observation projections | `/proc` (absent on main), descriptors and network (`LPS/State.lean` `FsState`/`fds`, `Sys/FdEvents`, `Sys/Socket`) are projections of process state, not inverses. No theorem may recover state from them. A projection lemma states its source and what it forgets |
| SC / DRF | Only after a single-threaded memory signature exists. The shared-store SC note ([process-shared-store-sc.md](process-shared-store-sc.md)) stays a separate model until its store is related to `Process.Memory` by a stated refinement |
| partial-image ownership | `ImageAccess` `.hidden`/`.delegate` and `Process.Region.ofLoaded` with omitted data are the existing shapes. Ownership is exactly one owner (`imageByte`), never a first-owner guess, and omitted data is never filled with zeros |
| label and control modeling | `Machine.Region` `Label`/`Segment`/`translate` is the place for it. ELF `executableMapping` (file-backed) and LPS `loadedMapping` (with BSS) stay distinct until an extent hypothesis relates them |
| ELF → memory routes | LPS `initialMemory`, `Dyn.ExeLoaded` and #883 `ImageLoaded` are three routes. Unify them only through a proved instance of `Task.elfImage_agrees` and a theorem that `initialMemory` satisfies the relevant predicate, not by renaming |

Smaller follow-ups found by this audit:
* the RV64 sentence in the `ProcessMemory.lean` header is stale;
* [`LPSX86Parity.md` "ELF convention"](../LPSX86Parity.md) cites modules that do not exist
  on main (`ELFImage.fromCst`, `ELFImageCst`, …).

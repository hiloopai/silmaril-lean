# ELF Symbol Exact-Byte Extraction (`Silmaril.Elf.SymbolCode`)

Caller workflow guide for the v1 `Silmaril.Elf.SymbolCode` leaf (PR [#6909](https://github.com/hiloopai/silmaril-lean/pull/6909),
pinned head `a10d706f586484140da64ea7eb0722425b1a9e15`) and independent caller checks under
`Silmaril/Elf/SymbolCodeCaller/`.

For general `KBytes` invariants (`wf`, `≈` vs. `=`, half-open `Span` conventions, and `BytesLike`),
see [`docs/conventions/bytes.md`](../conventions/bytes.md). This guide documents only the
ELF-specific v1 caller interface, naming/identity rules, failure contract, and verified checks.

## 1. Scope and honesty contract

- **Exact declared bytes only — not instruction or function semantics:**
  `SymCode F p t i name off code` certifies only that, under profile `p`, entry `i` of the symbol
  table in section `t` of `F` has raw name bytes `name`, passes `codeOffset`, starts at file offset
  `off`, and that `F` holds the exact bytes `code` at `[off, off + code.length)`. It claims nothing
  about x86-64 disassembly, control-flow reachability, calling-convention/ABI properties, or
  whether the extent is a whole or unique function.
- **Never execute input binaries:** all ELF inspection and checks are strictly static over pinned
  bytes.
- **Explicit equation imports, one 4 KiB leaf, and no registry in v1:**
  - Callers import the root producer (`Edges`) and compose two **explicitly imported** adjacent
    window edges (`Win`) through `symCode_of_adjacent`. There is **no certificate registry** and
    **no locator** in v1.
  - Both exercised `main` extents — `hello-gcc` `[0x1060, 0x107b)` (27 B, split at `0x1068`) and
    `hello-clang` `[0x1140, 0x1151)` (17 B, split at `0x1148`) — lie entirely inside **one physical
    4 KiB `KBytes` leaf (`0x1000`–`0x1fff`)**. The split is a certificate-edge boundary, **not** a
    physical 4 KiB leaf crossing.

## 2. Public v1 module surface

| Module | Role | Key public symbols |
| --- | --- | --- |
| `Silmaril.Elf.SymbolCode.Window.{Defs,Thms}` | Semantic half-open `KBytes` window layer (Init + `Silmaril.Prelude.Bytes` only) | `Win`, `win_adjacent`, `win_length`, `readLE_of_win` |
| `Silmaril.Elf.SymbolCode.{Defs,Thms}` | ELF64 symbol-code specification and abstract-root bridge | `Profile`, `Profile.Matches`, `x86_64Pie`, `Reject`, `entryAt`, `namedIn`, `codeOffset`, `SymCode`, `blobRead_of_win`, `symCode_of_adjacent`, `mem_namedIn` |
| `Silmaril.Elf.SymbolCode.Examples.HelloGcc.{Edges,Checks}` | Pinned `hello-gcc` opaque-root edge producer and consumer checks | `myElfRaw`, `myElfFile`, `myElfRaw_eq`, `myElfFile_eq`, `myElfFile_toByteArray`, `myElfFile_len`, `main_0`, `main_1`, `F`, `A`, `parses`, `profile`, `mainCode`, `symtab_28_31_s_main_f_code` |
| `Silmaril.Elf.SymbolCodeCaller.{HelloClangEdges,Checks}` | Independent caller checks and second pinned opaque root (`hello-clang`) | `HelloClang.{myElfRaw,myElfFile,main_0,main_1}`, `gcc_main_from_imported_edges`, `clang_symtab_28_31_s_main_f_code`, isolation, `Reject`, `simp`, and axiom checks |

## 3. Caller workflow (explicitly imported adjacent edges)

1. **Import only the needed fixture root/edges and `Silmaril.Elf.SymbolCode.Thms`** (no umbrella
   module aggregating unrelated binaries):
   ```lean
   import Silmaril.Elf.SymbolCode.Thms
   import Silmaril.Elf.SymbolCode.Examples.HelloGcc.Edges
   import Silmaril.Elf.SymbolCode.Examples.HelloGcc.Checks
   ```
2. **Compose imported adjacent edges through `symCode_of_adjacent`** (or join raw windows with
   `win_adjacent` / `win_length` / `readLE_of_win`):
   ```lean
   theorem gcc_main_from_imported_edges :
       SymCode Examples.HelloGcc.F x86_64Pie 28 31 (nameOf "main") 0x1060
         Examples.HelloGcc.mainCode :=
     symCode_of_adjacent Examples.HelloGcc.myElfFile_toByteArray Examples.HelloGcc.parses
       Examples.HelloGcc.profile (s := Silmaril.Elf.Staged.Pinned.HelloGcc.s28_31) rfl (by decide)
       rfl (by decide) Examples.HelloGcc.main_0 Examples.HelloGcc.main_1
   ```
3. **Why the consumer cannot unfold the imported root:**
   - Edge producers (`HelloGcc.Edges`, `HelloClangEdges`) define `myElfRaw` and `myElfFile` as
     `public noncomputable def` **without `@[expose]`** inside a `module`.
   - Importers see both constants as `axiom`s (`env.find?` reports `axiom`), so `rfl` on
     `myElfFile.len` fails (`fail_if_success rfl`) and consumer proofs cannot unfold the root tree
     unless they explicitly rewrite through `myElfRaw_eq` / `myElfFile_eq`.
   - Note: because `Edges` exports `myElfRaw_eq` and `myElfFile_eq` against the landed `Bytes`
     module, `HelloGcc.Bytes` remains in the transitive public import graph of `Edges`; the opacity
     guarantee applies to `myElfRaw` and `myElfFile` themselves.
4. **No global `@[simp]` rules:** `Silmaril.Elf.SymbolCode` registers no global `@[simp]` lemmas
   for roots or window edges (verified by `#guard_msgs` in `SymbolCodeCaller.Checks`). Callers use
   explicit `rw` / `exact` / `symCode_of_adjacent` application.

## 4. Authoritative identity, duplicates, and versions

- **Authoritative key:** **`(qualifiedRoot : Lean.Name, tableSectionIndex : Nat, entryIndex : Nat)`**
  — for example, section `28` (`.symtab`), entry `31` for `main` in both `hello-gcc` and
  `hello-clang`, and section `6` (`.dynsym`) for dynamic symbol entries.
- **Module provenance is not identical to qualified Lean `Name`:**
  - Importing a module alone does **not** qualify its Lean `Name`s: two modules declaring the same
    Lean `Name` in the same namespace still collide on import.
  - To isolate two binaries that both use the short local names `myElfRaw`, `myElfFile`, `main_0`,
    and `main_1`, place each root in a distinct Lean namespace
    (`Silmaril.Elf.SymbolCode.Examples.HelloGcc` vs. `Silmaril.Elf.SymbolCodeCaller.HelloClang`).
    `SymbolCodeCaller.Checks` imports both `.olean`s simultaneously and verifies both distinct
    qualified `Name`s and type-level rejection of cross-root `win_adjacent` joins.
- **Exact raw names + `.gnu.version` index (no blanket normalization):**
  - Symbol names are raw `NameBytes` data, never keys (`mem_namedIn` proves `i ∈ namedIn A t n ↔ ∃ s, entryAt A t i = .ok s ∧ s.name = n`).
  - Duplicates in the same section return multiple indices (e.g. `crtstuff.c` → `[4, 12]` in
    `hello-gcc`, `[3, 12]` in `hello-clang`).
  - Raw `st_name` strings are preserved verbatim without stripping `@`/`@@` suffixes: in
    `hello-clang`, `.symtab` section `28` has `"puts"` → `[]` and `"puts@GLIBC_2.2.5"` → `[21]`,
    while `.dynsym` section `6` has `"puts"` → `[3]` with `.gnu.version[3] = 3` (`A.versyms.bind (·[3]?)`).
  - In v1, only the `.gnu.version` index is read from `A.versyms`; resolving `.gnu.version_d` /
    `.gnu.version_r` version names is not part of v1.

## 5. Pinned checks (`entryAt`, `codeOffset`, `Profile.Matches`) and contract boundaries

`entryAt` and `codeOffset` return `Except Reject …` with 11 distinct rejection constructors:

| Constructor | Condition | Checked in |
| --- | --- | --- |
| `.notSymbolTable` | `A.sections[t]?` is absent or not `.symbols` | `HelloGcc.Checks` (sec 16) |
| `.noEntry` | `i ≥ es.length` in section `t` | `HelloGcc.Checks` (sec 28, entry 36) |
| `.relocatable` | `A.header.fileType = ET_REL` | `SymbolCodeCaller.Checks` (synthetic `ET_REL`) |
| `.notFunction` | `s.raw.kind ≠ 2` (`STT_FUNC` only; rejects `STT_GNU_IFUNC`, `OBJECT`, `FILE`, `NOTYPE`) | `HelloGcc.Checks` (entries 4, 27) |
| `.undefined` | `s.raw.sectionIndex = 0` (`SHN_UNDEF`) | `HelloGcc.Checks` (entry 18) |
| `.special idx` | `0xff00 ≤ s.raw.sectionIndex` (`SHN_ABS`, `SHN_COMMON`, `SHN_XINDEX`, …) | `SymbolCodeCaller.Checks` (synthetic `0xfff1`) |
| `.noSection` | `A.sections[s.raw.sectionIndex]? = none` | `SymbolCodeCaller.Checks` (synthetic `99`) |
| `.notProgbits` | target section `kind ≠ SHT_PROGBITS` (e.g. `.bss` `SHT_NOBITS`) | `SymbolCodeCaller.Checks` (sec 26 `.bss`) |
| `.notAllocExec` | target section lacks `SHF_ALLOC` or `SHF_EXECINSTR` | `SymbolCodeCaller.Checks` (sec 18 `.rodata`) |
| `.zeroSize` | `s.raw.size = 0` | `HelloGcc.Checks` (entries 5, 35) |
| `.outOfSection` | `¬ (sh_addr ≤ st_value ∧ st_value + st_size ≤ sh_addr + sh_size)` | `SymbolCodeCaller.Checks` (synthetic oversize) |

**Subtle v1 boundaries callers should keep in mind:**
- **`Profile.Matches` vs. `codeOffset`:** `codeOffset` alone checks `fileType ≠ ET_REL`;
  restricting `e_machine`, `e_type`, and `File.kind` (e.g. rejecting synthetic `ET_CORE = 4`) is
  enforced by `p.Matches A` inside `SymCode` (`x86_64Pie = ⟨62, ET_DYN, .pie⟩`).
- **Section-header translation vs. `Silmaril.Elf.CodeAt`:** `codeOffset` computes
  `sh_offset + (st_value - sh_addr)` from `A.sections[st_shndx]` and accepts `STB_LOCAL`,
  `STB_GLOBAL`, and `STB_WEAK` `STT_FUNC` entries without checking `¬ SHF_WRITE` or `PT_LOAD`
  agreement. By contrast, `Silmaril.Elf.CodeAt` (`Silmaril/Elf/Facts/Defs.lean`) reads via a
  read-only executable `PT_LOAD` segment.
- **File-length containment:** `codeOffset` checks section-extent containment; containment inside
  the actual backing file (`off + code.length ≤ F.len`) is enforced inside `SymCode` via
  `blobRead F off code.length = some …` (and `Win.hi ≤ t.len`).

## 6. Verification commands

```sh
lake build --wfail \
  +Silmaril.Elf.SymbolCode.Window.Thms \
  +Silmaril.Elf.SymbolCode.Examples.HelloGcc.Checks \
  +Silmaril.Elf.SymbolCodeCaller.HelloClangEdges \
  +Silmaril.Elf.SymbolCodeCaller.Checks
bash scripts/check-layout.sh
```

`Silmaril.Elf.SymbolCodeCaller.*` is discovered automatically by the existing `"Silmaril.Elf.+"`
glob in `lakefile.toml` with no build or region configuration changes.

## 7. Future work (not in v1)

- **Definition / interpretation registry (`Silmaril.SliceCert`, PR [#6887](https://github.com/hiloopai/silmaril-lean/pull/6887), merged at `49b4c5effc`):**
  PR #6887 has now landed on `main`, but v1 `Silmaril.Elf.SymbolCode` remains main-only with
  explicit imported edge theorems and does **not** integrate `Silmaril.SliceCert`. A registry
  consumer (including how typed address spaces and interpretation/version tags are encoded) is
  deferred to a separate follow-up once #6909 lands and the registry-adapter API is confirmed.
- **Version-name resolution:** resolving `.gnu.version_d` / `.gnu.version_r` names beyond the raw
  `.gnu.version` index.
- **Physical cross-4096 leaf-crossing fixtures:** exercising a real ELF symbol whose backing file
  extent straddles a 4 KiB `KBytes` leaf boundary (for example, `crc32_z` crossing `0x4000` in
  `examples/libs/zlib/pinned/libz.so.1.3.1-gcc-13`).

### 7.1 Cross-format future design: canonical ELF byte root and derived views

*(Future design only — no code or core changes in v1.)*

The prototype in PR [#6909](https://github.com/hiloopai/silmaril-lean/pull/6909)
([`Defs.lean`](../../Silmaril/Elf/SymbolCode/Defs.lean),
[`Thms.lean`](../../Silmaril/Elf/SymbolCode/Thms.lean),
[`Window/Defs.lean`](../../Silmaril/Elf/SymbolCode/Window/Defs.lean),
[`Examples/HelloGcc/Edges.lean`](../../Silmaril/Elf/SymbolCode/Examples/HelloGcc/Edges.lean),
[`Examples/HelloGcc/Checks.lean`](../../Silmaril/Elf/SymbolCode/Examples/HelloGcc/Checks.lean))
establishes the **v1 byte-root layer**: an opaque pinned ELF root (`KBytes`/`Blob`) paired with
explicitly imported adjacent window equations (`Win`) and checked exact-byte symbol claims
(`SymCode`) keyed by `(qualifiedRoot, tableSectionIndex, entryIndex)`.

In the broader cross-format design, **one pinned ELF binary remains the sole canonical byte root**,
while external indices — such as SQLite tables, C-AST slices, or hash-indexed assembly rows — act
as **derived views** over that root:

- **Composite key and pinned build provenance:** derived rows key on
  `(artifact / profile, tableSectionIndex, entryIndex)` (qualified root `Name` + `Profile` +
  actual ELF table section index + entry index) and pin **source revision, toolchain, and
  compiler/linker flags** together with **typed offsets** (keeping file offsets, virtual addresses,
  and section-relative offsets distinct rather than raw `Nat`s).
- **Hashes for candidate retrieval only:** byte or snippet hashes may index rows and propose
  candidates, never prove equality — a hash collision can yield a candidate, whereas **exact
  checked relations** (such as `Win` / `SymCode` byte equality) establish byte linkage
  independently of the hash.
- **Semantics remain unproved:** exact byte linkage ties a derived row to the pinned ELF bytes at
  its declared extent, and does **not** prove C semantics, assembly decoding, or C-to-assembly
  semantic equivalence.
- **One-file-per-ELF vs. per-function rows:**
  - *One-file-per-ELF* keeps the canonical root, ELF parse metadata, and shared headers together
    with minimal file fanout, but couples unrelated symbols unless checked equations are split out.
  - *Per-function rows* (or narrow per-symbol edge/equation units referencing the shared canonical
    root) give fine-grained selective imports and incremental re-checking without umbrella modules,
    at the cost of extra row-index and join bookkeeping.
- **What remains future (not in #6909):** derived SQLite / C-AST / hash-indexed assembly views,
  pinned source/toolchain/flag schemas, typed multi-space offset locators, and `SliceCert` (#6887)
  registry integration.

# ELF architecture and verification guide

This guide maps the current ELF64 little-endian stack on `main`: raw byte sources, bounded
header/part readers, lossless CST/physical-AST trees, the typed `Silmaril.Elf` metadata AST,
loader models, verified examples, and known boundaries.

Two ELF module families coexist on `main` and share the base record types in
[`Silmaril/Formats/ELF/Types.lean`](../../../Silmaril/Formats/ELF/Types.lean) (`Header`,
`ProgramHeader`, `SectionHeader`, `Symbol`, `Rela`):

* **`Silmaril.Formats.ELF`** — total byte-array readers, a fixed-header slice profile, an
  `ET_REL` object reader and static section linker, and lossless physical/concrete syntax trees
  (`Ast.File`, `Cst.File`) used by the LPS `ET_EXEC` loader and static-linking proofs.
* **`Silmaril.Elf`** — a reading-program (`Rd`) specification of all ELF64 metadata
  (`Silmaril.Elf.File`, `Parses`), staged and per-part kernel checkers, ld.so symbol lookup and
  indices, problem shapes, and dynamic-loading models (`ElfBind`, `Dyn.ExeLoaded`).

## Architecture map

### 1. Raw bytes and byte sources

| representation | module | role |
|---|---|---|
| `Formats.ELF.Bytes` (`Array (BitVec 8)`) | [`Formats/ELF/Types.lean`](../../../Silmaril/Formats/ELF/Types.lean) | byte-array input to `Formats.ELF` readers and `LPS.ELFImage` |
| `X86.Link.Blob` (`Nat` + length) | [`Elf/Link/Dyn/Elf/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Elf/Defs.lean) | whole-file value (`blobRead`, `blobOf`) for `Silmaril.Elf` |
| `DynElf.Chunk`, `sparseRead`, `pageRead` | [`Elf/Link/Dyn/Elf/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Elf/Defs.lean), [`Elf/Link/Dyn/Pages/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Pages/Defs.lean) | sparse byte ranges and 4 KiB page chunks (`chunks_of%`) so the kernel never forces a multi-MB literal |
| `BinaryImage` (4 KiB chunk literals) | [`Formats/ELF/Cst/IsCst.lean`](../../../Silmaril/Formats/ELF/Cst/IsCst.lean) | GMP-friendly ranged comparisons (`IsCST`) for `Formats.ELF.Cst.File` |
| `KBytes`, `kread`, `window` | [`Elf/Staged/Reader/Defs.lean`](../../../Silmaril/Elf/Staged/Reader/Defs.lean) | kernel-checked `include_bytes` chunks with explicit read windows (`PartIs`) |
| `fastRead` (`ByteArray`) | [`Elf/Staged/Defs.lean`](../../../Silmaril/Elf/Staged/Defs.lean) | native byte oracle for staged leaves (`Staged.Leaf`) |

### 2. Header, part, and bounded parses vs CST and ASTs

Three different tree types carry "AST" or "CST" in their names. They serve distinct purposes:

| representation | module | what it holds | what it checks |
|---|---|---|---|
| **Raw readers** (`readHeader`, `readProgramHeaders`, `readSectionHeaders`, `slice`) | [`Formats/ELF/Reader.lean`](../../../Silmaril/Formats/ELF/Reader.lean) | `Header`, `List ProgramHeader`, `List SectionHeader`, raw slices | ELF64/LE/v1 ident, `e_phentsize = 56`, `e_shentsize = 64`, `e_phnum < 0xffff`, `e_shnum < 0xff00`, table bounds in `bytes.size` |
| **Fixed-header slice profile** (`HeaderSlice.decode`, `Valid`, `HeaderIs`) | [`Formats/ELF/HeaderSlice/Defs.lean`](../../../Silmaril/Formats/ELF/HeaderSlice/Defs.lean), [`Thms.lean`](../../../Silmaril/Formats/ELF/HeaderSlice/Thms.lean) | `Header` from fixed-position `SliceReader` observations (`EI_PAD` omitted) | ELF64/LE/v1 ident, `e_ehsize = 64`, `e_version = 1`, ordinary counts, `TableFits` for present tables, zero offsets for absent tables |
| **Relocatable object** (`readObject`, `ObjectFile`) + **static linker** (`ELF.Link`) | [`Formats/ELF/Object.lean`](../../../Silmaril/Formats/ELF/Object.lean), [`Formats/ELF/Link/Defs.lean`](../../../Silmaril/Formats/ELF/Link/Defs.lean) | `ET_REL` header, named sections + bytes, one `SHT_SYMTAB`, `SHT_RELA` relocations | `e_type = 1`, `e_version = 1`, `e_entry = 0`, `e_phnum = 0`, `e_ehsize = 64`, null section 0, power-of-2 alignments, NUL-terminated names, single symtab, RELA-only (rejects `SHT_REL` and `SHT_RELR`) |
| **Lossless physical AST** (`Formats.ELF.Ast.File`) | [`Formats/ELF/Ast/Types.lean`](../../../Silmaril/Formats/ELF/Ast/Types.lean), [`Ast.lean`](../../../Silmaril/Formats/ELF/Ast.lean) | contiguous list of physical `Block`s (header with `EI_PAD`, phdrs, shdrs, symbols, relas, raw payloads) | `WellFormed` checks contiguous offsets and scalar bit-widths; `Lossless` checks exact byte serialization. **Does not validate ELF semantics** (`Interprets` requires a separate `readObject` certificate) |
| **Lossless shared CST** (`Formats.ELF.Cst.File`) | [`Formats/ELF/Cst/Types.lean`](../../../Silmaril/Formats/ELF/Cst/Types.lean), [`Cst.lean`](../../../Silmaril/Formats/ELF/Cst.lean), [`IsCst.lean`](../../../Silmaril/Formats/ELF/Cst/IsCst.lean) | `header`, `sections`, `programHeaders`, and physical `blocks` referencing them; `erase` projects to `ObjectFile` | `IsCST` checks exact byte identity against a `BinaryImage`, contiguous offsets, and scalar widths. **Does not validate ELF semantics, string-table annotations, or loading rules** |
| **LPS `ET_EXEC` loader** (`ELFImage.parse`, `Records`, `load`) | [`Process/LPS/ELFImage.lean`](../../../Silmaril/Process/LPS/ELFImage.lean) | `Header`, `List ProgramHeader`, PHDR-owning `PT_LOAD`, and `LPS.Image` | strict fixed-address `ET_EXEC` policy (`x86Policy` / `riscvPolicy`): exact `e_machine`/flags, `e_type = 2`, `osABI ∈ {0, 3}`, no `PT_INTERP`, nonempty `PT_LOAD`s, `p_filesz ≤ p_memsz`, bounds, alignment and 4096-byte page congruence, pairwise-disjoint segments, readable `PT_LOAD` owning the PHDR table |
| **Typed metadata AST** (`Silmaril.Elf.File`, `read`, `parse`, `Parses`) | [`Elf/Ast/Defs.lean`](../../../Silmaril/Elf/Ast/Defs.lean), [`Elf/Parse/Defs.lean`](../../../Silmaril/Elf/Parse/Defs.lean) | header, phdrs, typed section `Body`s (symbols, RELA/REL/RELR, dynamic, GNU/SysV hash, versions, notes, payload `Span`s) + loader view (`PT_DYNAMIC`, `PT_INTERP`, `DT_NEEDED`/`SONAME`/`RUNPATH`) | ELF64/LE/v1 ident, table entry sizes (`56`/`64`/`24`/`16`), NUL-terminated names in string tables, and all table reads in bounds. Any `e_machine` and object kind (`ET_REL`, `ET_EXEC`, `ET_DYN`); payloads stay as `Span`s |
| **Staged & per-part parses** (`LayoutIs`, `BodyIs`, `LoaderIs`, `PartIs`) | [`Elf/Staged/Defs.lean`](../../../Silmaril/Elf/Staged/Defs.lean), [`Elf/Staged/Reader/Defs.lean`](../../../Silmaril/Elf/Staged/Reader/Defs.lean) | exact sub-readers of `Silmaril.Elf.read` over bounded windows or stages | same specification as `Parses` (`Staged.parses_iff`, `parses_assemble`); `PartIs` binds each read to explicit byte windows |
| **Dynamic-loader readers** (`DynElf.Elf.dynInfo`, `lookupIn`, `relas`) | [`Elf/Link/Dyn/Elf/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Elf/Defs.lean) | loader-only `Phdr`, `DT_*` entries, GNU-hash symbol lookup, `DT_RELA`/`DT_JMPREL` | ELF64/LE, **`e_machine = EM_X86_64` (62) only**, `e_phentsize = 56`, `DT_GNU_HASH`-only lookup (fails on SysV-only hash or unversioned ref matching non-default version) |

### 3. Where the models differ

* **Object-kind and architecture acceptance.** `Formats.ELF.readObject` accepts only `ET_REL`
  (any `e_machine`). `Process.LPS.ELFImage.parse` accepts only fixed-address `ET_EXEC` matching
  its `Policy` (`x86Policy` or `riscvPolicy`) with no `PT_INTERP`. `DynElf` accepts only
  x86-64 (`e_machine = 62`) with `e_phentsize = 56`. `Silmaril.Elf.read` accepts any `e_machine`
  and any of `ET_REL`, `ET_EXEC`, `ET_DYN` (classified by `File.kind` into relocatable,
  executable, shared object, PIE, or static PIE).
* **Layout and consistency checks.** `LPS.ELFImage.parse` enforces alignment, 4096-byte page
  congruence, `p_filesz ≤ p_memsz`, task-size bounds, and pairwise-disjoint `PT_LOAD` segments.
  `Silmaril.Elf.read` does **not** check alignment, segment overlap, `e_ehsize`, or agreement
  between the section view and the `PT_DYNAMIC` loader view — that agreement is a separate
  predicate, `Silmaril.Elf.Lookup.DynConsistent`, and placement bounds are a separate fact,
  `Silmaril.Elf.Facts.Placement`.
* **Lossless byte identity vs semantic parsing.** `Formats.ELF.Cst.File.IsCST` and
  `Formats.ELF.Ast.File.Lossless` certify that a structured tree serializes back to the exact
  file bytes. They do not validate ELF tags, resolved symbol/section names, or loading rules;
  those come from `readObject` (for `ET_REL`) or `LPS.ELFImage.parse` (for `ET_EXEC`).
* **String-table bounds.** `Formats.ELF.readName` and `Elf.Parse.strAt` bound NUL-terminated
  reads by the remaining string-table section size. `Elf.Parse.dynStr` (loader `DT_STRTAB`
  strings such as `DT_NEEDED`) uses a fixed 4,096-byte fuel.
* **Project format adapters.** Three registered formats expose these parsers:
  `elf.elf64le` (`Formats.ELF.readObject`, `ET_REL` only; default `elf` format) and
  `elf.exec-x86` (`LPS.ELFImage.parse x86Policy`, `ET_EXEC` only) in
  [`Project/Formats/Elf/Defs.lean`](../../../Silmaril/Project/Formats/Elf/Defs.lean), plus
  `elf.ast` (`Silmaril.Elf.parse`, all object kinds) in
  [`Elf/Parse/Defs.lean`](../../../Silmaril/Elf/Parse/Defs.lean).

For the full cross-layer audit from ELF bytes through both loader models (`LPS.ELFImage` and
`Dyn.ExeLoaded`) to `Process.Memory` and ISA memory, see
[elf-process-memory-map.md](elf-process-memory-map.md).

## The ELF verification API (`Silmaril.Elf`)

`import Silmaril.Elf.Defs` ([`Silmaril/Elf/Defs.lean`](../../../Silmaril/Elf/Defs.lean)) gives one
namespace for what a proof needs to know about an ELF64 file, with no per-file indices: a
statement names a function by lookup ("the definition `adler32_z` of this `libz.so.1`"), not by
section, symbol, and program-header numbers.

### Layers

| layer | module(s) | main names |
|---|---|---|
| bytes | [`Elf/Link/Dyn/Elf/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Elf/Defs.lean), [`Elf/Link/Dyn/Pages/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Pages/Defs.lean) | `Rd`, `blobRead`, `Chunk`, `sparseRead`, `run_sparse`, `pageRead`, `chunks_of%` |
| AST | [`Elf/Ast/Defs.lean`](../../../Silmaril/Elf/Ast/Defs.lean) | `File`, `Section`, `Body`, `Span`, `Kind`, `File.kind` |
| parse | [`Elf/Parse/Defs.lean`](../../../Silmaril/Elf/Parse/Defs.lean) | `read`, `parse`, `Parses`, `format` |
| semantics | [`Elf/Lookup/Defs.lean`](../../../Silmaril/Elf/Lookup/Defs.lean) | `Ref`, `Ver`, `Def`, `Sel`, `File.lookupDef`, `File.select`, `File.relocs`, `DynConsistent` |
| index | [`Elf/Index/Defs.lean`](../../../Silmaril/Elf/Index/Defs.lean) | `Index`, `Index.build`, `Index.lookup` |
| facts | [`Elf/Facts/Defs.lean`](../../../Silmaril/Elf/Facts/Defs.lean) | `KindIs`, `SymbolAt`, `Lookup`, `Needed`, `Relocs`, `Placement`, `CodeAt`, `Binds` |
| checker | [`Elf/Check/Defs.lean`](../../../Silmaril/Elf/Check/Defs.lean) | `Check.file`, `Check.file_sound`, `Check.parses_of_pages` |
| shapes | [`Elf/Shapes/Defs.lean`](../../../Silmaril/Elf/Shapes/Defs.lean) | the `silmaril.shapes.elf.*` problems below |
| loading models | [`Elf/Link/ElfBind/Defs.lean`](../../../Silmaril/Elf/Link/ElfBind/Defs.lean), [`Elf/Link/Dyn/Loader/Defs.lean`](../../../Silmaril/Elf/Link/Dyn/Loader/Defs.lean), [`Elf/Link/Dyn/Image/Thms.lean`](../../../Silmaril/Elf/Link/Dyn/Image/Thms.lean) | `ElfBind.{Bound,CodeAt,Placement,RoLoaded}`, `Dyn.ExeLoaded` |
| bridges | [`Elf/Bridge/Defs.lean`](../../../Silmaril/Elf/Bridge/Defs.lean), [`Elf/BindEq/Thms.lean`](../../../Silmaril/Elf/BindEq/Thms.lean) | API against loader readers, `ElfBind`, and `Formats.ELF` / `LPS.ELFImage` |
| executables | [`Elf/Exe/Defs.lean`](../../../Silmaril/Elf/Exe/Defs.lean) | `NoTextRelD`, `InterpIs`, `ExeFacts`, `roLoaded_of_exeLoaded` |
| CLI executables | [`Elf/CliExe/Defs.lean`](../../../Silmaril/Elf/CliExe/Defs.lean) | `silmaril.shapes.elf.cli_exe` over the CLI institution |

The parse is the specification: `Parses F A` says that the reader `read`, run on the bytes `F`,
returns the AST `A`. Every fact is an existential over the parse (`KindIs F k := ∃ A, Parses F A
∧ A.kind = k`), so two facts about one file agree on the parse they use. The symbol semantics
(`File.lookupDef`) is ld.so's `do_lookup_x` over the AST: SysV and GNU hash tables, symbol
versions, weak and hidden definitions.

### Problem shapes

| name | statement | module |
|---|---|---|
| `silmaril.shapes.elf.parses` | `Parses X A`: the metadata of `X` is the AST `A` | [`Elf/Shapes/Defs.lean`](../../../Silmaril/Elf/Shapes/Defs.lean) |
| `silmaril.shapes.elf.index` | `IndexIs X ix`: the lookup index of `X` is `ix` | `Shapes` |
| `silmaril.shapes.elf.kind` | `KindIs X k`: `X` is an object of kind `k` | `Shapes` |
| `silmaril.shapes.elf.symbol_at` | `SymbolAt X t i s`: entry `i` of table `t` is `s` | `Shapes` |
| `silmaril.shapes.elf.lookup` | `Lookup X sel d`: the selector `sel` denotes `d` | `Shapes` |
| `silmaril.shapes.elf.needed` | `Needed X ns`: the `DT_NEEDED` names are `ns` | `Shapes` |
| `silmaril.shapes.elf.relocs` | `Relocs X sel rs`: the relocations `sel` names are `rs` | `Shapes` |
| `silmaril.shapes.elf.placement` | `Placement X base`: `X` may be loaded at `base` | `Shapes` |
| `silmaril.shapes.elf.code_at` | `CodeAt X v code`: `code` is mapped read-only executable at `v` | `Shapes` |
| `silmaril.shapes.elf.binds` | `Binds X sel v code`: `sel` denotes the plain function at `v`, with code `code` | `Shapes` |
| `silmaril.shapes.elf.entry_point` | `EntryIs X v`: the entry point of `X` is `v` | `Shapes` |
| `silmaril.shapes.elf.cli_exe` | `CliExe exe k ld L M φ`: an executable of kind `k` with the API facts its loading model `ld` needs satisfies the CLI sentence `φ` under the model `M` | [`Elf/CliExe/Defs.lean`](../../../Silmaril/Elf/CliExe/Defs.lean) |

They sit beside the loader shapes `silmaril.shapes.elf.loads` and `silmaril.shapes.elf.entry`
([`Silmaril/Project/Shapes/Elf/Defs.lean`](../../../Silmaril/Project/Shapes/Elf/Defs.lean), the
LPS `ET_EXEC` loader), which they do not replace. A row over a registered file:

```lean
silmaril instance zlib.libz132.adler32_z := silmaril.shapes.elf.binds
  (X := zlib.libz132) (sel := .dyn { name := nameOf "adler32_z" })
  (v := 0x3350) (code := Zlib.adler32zCode)
```

### Staged and per-part parsing (`Silmaril.Elf.Staged`)

`Parses F A` covers the whole file. For a multi-megabyte executable, `Silmaril.Elf.Staged`
([`Defs.lean`](../../../Silmaril/Elf/Staged/Defs.lean)) splits the **same specification** into
facts that can be checked separately and recombined (`Staged.parses_iff`, `parses_assemble`):

| stage | fact | reads |
|---|---|---|
| 1 | `LayoutIs F L` | ELF header, program and section headers, section names |
| 2 | `BodyIs F L sh b` | one section's body (`Parse.body`) |
| 2' | `LoaderIs F L ld` | `PT_DYNAMIC`, `PT_INTERP`, the `DT_STRTAB` names |
| 3 | `EntriesAt F p o w i es`, `TilesAt F ok o lens` | a window of a table; byte tiles of a span |
| per-part | `PartIs F ws p v`, `ZerosAt F o n` | any single sub-reader restricted to explicit windows `ws`, or checked zero padding ([`Staged/Reader/Defs.lean`](../../../Silmaril/Elf/Staged/Reader/Defs.lean)) |

Each staged check is a named **leaf** ([`Silmaril/Elf/Staged/Leaf/Defs.lean`](../../../Silmaril/Elf/Staged/Leaf/Defs.lean))
with one Boolean checker over a byte source, a kernel run (`pageRead` on 4 KiB pages,
`decide +kernel`), and a native run (`fastRead` on a `ByteArray`) concluding the same
proposition. Instruction tile lists (`TilesAt F x86Ok o lens`) act as untrusted disassembly
certificates: a wrong boundary fails the check and cannot prove a false theorem. See
[elf-staged-api.md](elf-staged-api.md) for the staged design and [elf-reader.md](elf-reader.md)
for the per-part pinned corpus and explorer tabs.

## Worked examples and golden pointers

All examples below are checked on `main`:

* **Tiny kernel parses (`Silmaril.Elf.Example`)** —
  [`Silmaril/Elf/Example/Thms.lean`](../../../Silmaril/Elf/Example/Thms.lean) runs `parse` directly
  via `decide +kernel` on a 64-byte `ET_REL` (`relObj_kind`) and a 210-byte PIE
  (`tinyPie_kind`, `tinyPie_interp`, `tinyPie_kindIs`).
* **Staged parse + grounded `main` (`Silmaril.Elf.Staged.Example`)** —
  [`Silmaril/Elf/Staged/Example/Thms.lean`](../../../Silmaril/Elf/Staged/Example/Thms.lean)
  (generated by `benchmarks/elf-staged/gen-example.sh` from `examples/dyn/pinned/hello-gcc`)
  checks `layout`, `loader`, all 31 `body_i` leaves, assembles `Parses` with `parses_assemble`,
  and grounds `main` from symbol name (`main_entry`) and extent (`main_extent`) to x86
  instruction tiles (`main_code`).
* **Per-part reader and refusal tests (`Silmaril.Elf.Staged.Reader.Examples`)** —
  [`Silmaril/Elf/Staged/Reader/Examples.lean`](../../../Silmaril/Elf/Staged/Reader/Examples.lean)
  proves by `decide +kernel` on `KBytes` that narrower windows, wrong part windows, altered
  header fields, truncated files, bad magic, `e_phentsize = 32`, `ELFCLASS32`, and
  `ELFDATA2MSB` are refused, while arbitrary `e_machine` values are accepted and recorded.
* **Pinned ELF corpus** — [`examples/elf/README.md`](../../../examples/elf/README.md) pins 10
  binaries/libraries by SHA-256 (`examples/elf/pin.sh --check`), backed by generated modules
  under `Silmaril.Elf.Staged.Pinned.*`.
* **Lossless CST check (`Formats.ELF.Cst.IsCst`)** —
  [`Silmaril/Process/LPS/Examples/MuslChecksum/IsCst.lean`](../../../Silmaril/Process/LPS/Examples/MuslChecksum/IsCst.lean)
  checks a 16,256-byte static-musl executable in 4 kernel segments (`segment0`..`segment3`,
  `isCST`).
* **Relocatable object & header-slice checks** —
  [`Silmaril/Formats/ELF/Object.lean`](../../../Silmaril/Formats/ELF/Object.lean) includes inline
  `readName` termination checks and `readObject_invalidVersion`;
  [`Silmaril/Formats/ELF/HeaderSlice/Thms.lean`](../../../Silmaril/Formats/ELF/HeaderSlice/Thms.lean)
  proves `decode_congr`, `check_eq_true_iff`, and `headerIs_unique`.
* **Process release checks** — the freestanding `sha256-cli` image, the static-musl checksum
  image, and 49 small x86-64 probe images (rebuilt from assembly and checked against
  `SHA256SUMS`).

## Supported scope, trust, and known caveats

* **Not supported (refused or treated as empty sections, never misread):** `ELFCLASS32`,
  big-endian (`ELFDATA2MSB`), extended section numbering (`SHN_XINDEX` / `e_shnum = 0` with
  large section-0 `sh_size` — `Formats.ELF.readSectionHeaders` rejects `≥ 0xff00` and
  `Silmaril.Elf.read` reads `e_shnum = 0` as zero sections), and compressed sections
  (`SHF_COMPRESSED`).
* **Axioms:** standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) on the kernel
  paths; no `sorry`. Compiled evaluation (`fastRead` / native leaves) is separate and governed
  by policy.
* **Loader trust boundary:** `Dyn.ExeLoaded` (`Silmaril.Elf.Link.Dyn.Loader`) is a specified
  relation transcribed from glibc 2.39 `ld.so`, not a verified loader. Its module doc lists
  unmodeled features (`DT_RELR`, TLS, `dlopen`, unversioned-ref fallback, SysV-only hash).
  Similarly, `LPS.ELFImage.parse` encodes explicit fixed-address `ET_EXEC` loading rules, not a
  proof about Linux's kernel loader.
* **Bridge status (`Silmaril.Elf.Bridge.Defs`):** bridges to older readers are named `Prop`
  goals (`Task.*`), never axioms.
  - **Proved outright:** `Task.check_sound`, `Task.header_silmaril`, `Task.tables_silmaril`,
    `Task.codeAt_iff` (`BindEq.codeAt_iff`), `Task.placement_iff` (`BindEq.placement_iff`),
    `Task.parse_frame` (`Facts`), and the index goals (`Task.index_lookup_sound`,
    `Task.index_symtab_sound`, `Task.gnu_eq_scan`).
  - **Proved conditionally:** `Task.roLoaded_of_exeLoaded` (from `Task.dynInfo_rd` and
    `Task.relas_rd`; the DynElf-level `Exe.roLoaded_of_exeLoaded` needs neither).
  - **Open:** `Task.dynInfo_rd`, `Task.lookup_rd`, `Task.needed_rd`, `Task.relas_rd`,
    `Task.bound_iff`, `Task.readObject_agrees`, `Task.cst_agrees`, and `Task.elfImage_agrees`.

## Build and verification commands

```sh
# Core Formats.ELF and LPS loader modules
lake build --wfail Silmaril.Formats.ELF.HeaderSlice.Thms Silmaril.Formats.ELF.Object \
  Silmaril.Formats.ELF.Cst.IsCst Silmaril.Formats.ELF.Link.Thms Silmaril.Process.LPS.ELFImage

# Core Silmaril.Elf API, staged parser, and worked examples
lake build --wfail Silmaril.Elf.Defs Silmaril.Elf.Shapes.Thms Silmaril.Elf.Check.Thms \
  Silmaril.Elf.Bridge.Thms Silmaril.Elf.BindEq.Thms Silmaril.Elf.Exe.Thms Silmaril.Elf.CliExe.Thms \
  Silmaril.Elf.Example.Thms Silmaril.Elf.Staged.Thms Silmaril.Elf.Staged.Leaf.Thms \
  Silmaril.Elf.Staged.Example.Thms Silmaril.Elf.Staged.Reader.Examples

# Native staged tool and pinned-file / explorer checks
lake build elf-staged
examples/elf/pin.sh --check
```

## Related ELF guides

| guide | scope |
|---|---|
| [elf-staged-api.md](elf-staged-api.md) | Staged `Silmaril.Elf.Staged` leaves, acceleration interface, ripgrep benchmark, roadmap |
| [elf-reader.md](elf-reader.md) | Per-part `PartIs` reader, pinned corpus coverage, function tables, decompositions, explorer ELF tab |
| [elf-region-cfg.md](elf-region-cfg.md) | Byte-grounded direct CFG certificates, execution/interference contract, explorer region/graph tabs |
| [elf-process-memory-map.md](elf-process-memory-map.md) | Cross-layer audit from ELF bytes through `LPS.ELFImage` and `Dyn.ExeLoaded` to `Process.Memory` and ISA memory |
| [dyn.md](dyn.md) | Dynamically linked x86-64 Linux process model (`Silmaril.Elf.Link.Dyn`), glibc contracts, GNU `sha256sum` |
| [elf-c-bridge.md](elf-c-bridge.md) | C ABI program and section tables (`Silmaril.Elf.CAbi`) against the certified readers and the parse: agreement, preconditions, disagreements |
| [sqlelf.md](../sqlelf.md) | Parser-independent SQLELF row-shape schema (`Silmaril.Elf.Sqlelf.Defs`) |

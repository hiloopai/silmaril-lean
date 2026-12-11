# End-to-End Linux SQLite Formalization: Audit, Seam Fixes, and Staged Roadmap

This engineering audit inspects the checked Lean code, replay harnesses, and
hosted CI roots for the Linux x86-64 SQLite 3.54.1 formalization as of `main`
(`07c3db4da3`, after #6756 multiline assembly notation; avoiding overlap with
open PRs #6753 `AssemblyBlock`/SysV and #6729 `Body` equivalence).

It documents:
1. One concrete, code-anchored proof/replay chain with exact Lean identifiers,
   pinned SHA-256 artifacts, reproducible commands, and explicit missing bridges.
2. Concrete low-risk seam fixes landed alongside this audit
   (`Silmaril.Elf.Corpus.SqliteLeafSeam`, `Region.loadedIn_of_fetchBytes`,
   `PureLeaf.FirstReturn.returns`, `Elf.BufferLeaf.Verified.execute_of_exeLoaded`).
3. A prioritized, staged roadmap (Milestones M0–M6) pairing compositionality,
   incrementality, consilience, modularity, and understandability.

---

## 1. Representative Proof & Replay Chain

We trace the **SQLite 3.54.1 GCC `-Og` `libsqlite3.so` leaf + translation-record
chain** (`sqlite3_threadsafe` and `sqlite3Get4byte`) from top-level SQLite
query/behavior targets down to ELF bytes and Linux process semantics, noting
explicitly where edges are **proved**, **checked**, **tested/oracle-only**, or
**missing**.

### Pinned artifacts and small import roots

| Artifact / Root | Exact identity / Lean module | Role |
| --- | --- | --- |
| SQLite 3.54.1 amalgamation | `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`, SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` (`SQLITE_SOURCE_ID` `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`) | Upstream C source |
| GCC `-Og` `libsqlite3.so` | `corpus/variants/sqlite/3.54.1/default/x86_64/Og/unstripped/libsqlite3.so`, SHA-256 `2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6` (`SqliteBufferLeaves.Og.file`) | Linked ELF shared object carrying both `sqlite3_threadsafe` (`sym 2854`, VA `0x1cb2e`, 6 B) and `sqlite3Get4byte` (`sym 1294`, VA `0x29c41`, 5 B) |
| GCC `-O2` `libsqlite3.so` | `corpus/elf/sqlite/x86_64/libsqlite3.so`, SHA-256 `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` | Production corpus ELF (`sqlite3_threadsafe` at `0x13830`, `readDbPage` `xRead` cut at `0x4b10d`) |
| DASL v1 mixed fixture | `Silmaril.Elf.Corpus.SqliteTranslationRecord.WireFixture`, 561 bytes, SHA-256 `18d8b9d725062d1eb15a4bae3313a3accc373d895cd1df30d0dfba64cc41f7f8` | Canonical wire certificate for `-Og` `sqlite3_threadsafe` + `sqlite3Get4byte` |
| Small syntactic leaf root | `Silmaril.Elf.Corpus.SqliteAssembly.Checks` (`returnOne`, `returnOne_checked`) | Syntactic `x86body%` certificate (no ELF, `Open9`, or Linux process imports) |
| Seam proof & check root | `Silmaril.Elf.Corpus.SqliteLeafSeam.Thms` / `.Checks` | Bridges `Dyn.ExeLoaded` → `RoLoaded` → `EntryMapped`/`BoundAt` → `FirstReturn` → `Open9`/`CLI.X86Linux` |
| C source spec root | `Silmaril.Compiler.C.PureSpec.Sqlite.Thms` (`sqlite3_threadsafe`, `validJulianDay`, `sqlite3AbsInt32`) | Typed scalar C AST → Compact C flow interpreter |
| SQL/VDBE point-select root | `Silmaril.Machine.SQLite.CommandProcessor.Execute.Thms` | Restricted `SELECT col FROM tbl WHERE rowid = ?1` → D3 catalog → VDBE `pointProgram` |

### Chain diagram (actual edges vs missing bridges)

```mermaid
flowchart TD
  SQL["SQL query & relational spec\nCommandProcessor.execute_iff\nSemantics.SQLite.Relational (D1-D3)"]
  VDBE["Abstract VDBE & File/VFS\nFormats.Sqlite.{Vdbe,File,TableLeaf,Integrity}\nMachine.SqliteVfs / TrackA / TrackB"]
  C["Scalar C AST -> Compact C flow\nCompiler.C.PureSpec.Sqlite.Thms\n(sqlite3_threadsafe, validJulianDay, timeout)"]
  SYN["Syntactic x86 Body / IR / DASL\nX86.Assembly.Body.Literal (returnOne)\nPureLeaf.check / BufferLeaf.checkObject\nDasl.TranslationRecord.checkWire"]
  EXT["Sequential x86 ISA\nX86.Ext.step (PureLeaf.FirstReturn, BufferLeaf.Effect)\nX86.Ext.Wire.step (SqliteRead, SqliteMutex)"]
  ISA["Default open ISA & CLI Linux process\nX86.Open9.Reaches\nProcess.CLI.X86Linux.Proc.Runs"]
  LPS["LPS Linux syscall/ELF process\nProcess.LPS.ELFImage (ET_EXEC only)\nProcess.LPS.Machines.x86Ext"]
  DYN["Dynamic ELF loader & ELF bytes\nDyn.ExeLoaded + Exe.NoTextRelD\n-> ElfBind.RoLoaded -> ElfBind.CodeAt\nOg.file (kernel-checked bytes)"]

  SQL -->|"PROVED (restricted point-select)\nCommandProcessor.execute_iff"| VDBE
  VDBE -.->|"MISSING BRIDGE\nno C-to-VDBE or binary-to-VDBE proof"| C
  C -.->|"PARTIAL / LEAF-ONLY\nTimeout & JulianDay agree on value;\nno general C-to-x86 compiler proof"| SYN
  SYN -->|"PROVED (checker soundness)\nPureLeaf.check_sound / check_registers_sound\nBufferLeaf.checkObject_sound"| EXT
  EXT -->|"PROVED (this PR: SqliteLeafSeam)\nFirstReturn.returns -> Ext9 -> Open9\nFirstReturn.returns -> CLI.X86Linux.runs_of_ext_returns"| ISA
  DYN -->|"PROVED (this PR: SqliteLeafSeam + BufferLeaf)\nExe.roLoaded_of_exeLoaded -> code_loaded\n-> loadedIn_of_fetchBytes -> EntryMapped / BoundAt"| EXT
  DYN -.->|"MISSING BRIDGE\nDyn.ExeLoaded is ET_DYN ld.so snapshot;\nLPS.ELFImage is static ET_EXEC only;\nElf.Bridge.Defs: 5 discharged, 1 conditional, 8 open"| LPS
  ISA -.->|"MISSING BRIDGE\nCLI.X86Linux (4 syscalls) != LPS\n(syscall table, mmap/signal/fd model)"| LPS
```

### Edge-by-edge audit table

| Edge | Status | Direction & Observation | Key Lean Identifiers | Assumptions / Side Conditions | Kind | What breaks on model revision |
| --- | --- | --- | --- | --- | --- | --- |
| SQL text → D3 catalog → VDBE `pointProgram` | **Exists (restricted)** | `execute = .ok out ↔ CatalogExecutor.denote`; ordered label + single cell (`SqlValue`), no storage side effects | `Machine.SQLite.CommandProcessor.execute_iff`, `CodeGenerator.run_compile`, `VirtualMachine.Thms` | `Parser.Represents` (unquoted ASCII `SELECT col FROM tbl WHERE rowid = ?1`), `CodeGenerator.Compatible` (caller supplies VM table representing D3 snapshot; no NaN, no short rows, no views/generated cols) | **Proof** (`P/c`) | Adding SQL forms/affinities/collations extends `Tokenizer`/`Parser`/`CatalogExecutor`; changes to `SqlValue` or NaN rules require re-proving `Bridge.transferCell` |
| VDBE / B-Tree / Pager / VFS ↔ SQLite C source or native ELF | **Missing** (except 1-cut ABI pilots) | Only isolated ABI cuts exist: `readDbPage` 3-insn `xRead` dispatch (`SqliteRead.sound`), `sqlite3_mutex_leave` 3-insn cut (`SqliteMutex.sound`), `xRead` page-fill boundary (`ReadBoundary.returning_handler_agrees_with_fill`) | `Elf.Corpus.SqliteRead.sound`, `Elf.Corpus.SqliteMutex.sound`, `Machine.SqliteVfs.PageRead.ReadBoundary.returning_handler_agrees_with_fill` | Cut-local `Entry`, `Safe` no-UB premise, unproved handler return contract, unproved pointer-to-handle binding | **Proof** (cut-local) + **Missing** (end-to-end) | Any compiler codegen change invalidates exact 3-insn cut offsets; handler return needs separate SysV callee contract |
| SQLite C source (`sqlite3.c`) → Typed scalar C AST → Compact C flow | **Exists (3+1 leaves)** | Mathematical integer return value + unchanged caller frame on declared C type range | `Compiler.C.PureSpec.Sqlite.Thms`, `Timeout.Thms`, `examples/sqlite-source-spec/SqliteSourceSpec/{Checks,Timeout}.lean` | **Trusted extraction**: Clang 19.1.7 AST dump, preprocessor profile (`source.json`), host SHA-256 & byte-span checks; GNU C17 LP64 two's-complement casts; partial signed neg/shift | **Oracle/Extractor** + **Proof** (from typed AST) | Macro/profile changes stop replay; widening C subset (pointers, structs, loops) requires extending `PureSpec` or switching to `Cerberus` |
| C source spec ↔ Binary leaf (`sqlite3_setlk_timeout`, `validJulianDay`, `sqlite3_threadsafe`) | **Exists (leaf value agreement)** | Value equality on projected `BitVec 32` / `Int` return + memory unchanged; NOT a compiler correctness proof | `SqliteSourceSpec.Timeout.returns_with_source`, `SqliteJulianDay.first_return`, `SqliteLeafSeam.og_threadsafe_of_exeLoaded` | Separate host provenance for C source vs ELF build; register/ABI entry mapping (`EntryMapped`, `CallReady`) | **Proof** (per-leaf) + **Oracle** (build provenance) | Recompiling SQLite with different flags/compiler requires re-running proposer + `decide +kernel` replay (and new IR ops if new instructions appear) |
| Syntactic `x86body%` / `PureLeaf` / `BufferLeaf` / DASL wire → `X86.Ext.step` | **Exists** | `PureLeaf.FirstReturn` (exact step count, empty pre-RET data accesses, 8-byte RET read, full register/flag frame); `BufferLeaf.Effect` (4-byte read/write + 8-byte RET read) | `X86.Assembly.Body.Literal`, `X86.PureLeaf.check_sound`, `check_registers_sound`, `X86.BufferLeaf.checkObject_sound`, `Formats.Dasl.TranslationRecord.wire_sound` | `EntryMapped` (fits `< 2^47`, `rip`, `Region.LoadedIn`), `CallReady` (`rsp % 16 = 8`, backed readable 8-byte return slot), disjoint writable 4-byte buffer for `put4` | **Kernel checker** (`decide +kernel`) + **Proof** | Extending decoder/IR preserves existing proofs if old decode is unchanged; changing `Ext.step` semantics requires re-proving per-op simulation lemmas |
| `X86.Ext.step` (`FirstReturn`) → `X86.Open9` & `Process.CLI.X86Linux` | **Exists (closed in this PR)** | `Open9.Reaches` ending at `exit`; `CLI.X86Linux.Proc.Runs` with empty syscall trace `[]`, preserved descriptors & exit state | `PureLeaf.FirstReturn.returns`, `SqliteLeafSeam.{firstReturn_to_open9, firstReturn_to_cli, returnOne_open9, returnOne_cli_linux}` | Lawful `Env.MemoryLens` (`Env.linux_memoryLens`), running process (`exited = none`), `s.memory = m.memory`; sequential, no syscalls/signals inside leaf | **Proof** | Adding new `Ext` instructions outside `Ext8`/`Ext9` would break `Ext9.returns_of_ext`; changing `CLI.X86Linux.step` requires re-checking `step_of_ext_retired`/`returned` |
| ELF bytes (`Og.file`) → `Dyn.ExeLoaded` → `ElfBind.RoLoaded` → `EntryMapped` / `BoundAt` | **Exists (closed in this PR)** | Read-only `PT_LOAD` bytes fetchable at `base + v`, nonwrapping, full `Region.LoadedIn` & `Object.BoundAt` | `Elf.Exe.roLoaded_of_exeLoaded`, `ElfBind.code_loaded`, `Region.loadedIn_of_fetchBytes`, `Elf.BufferLeaf.Verified.execute_of_exeLoaded`, `SqliteLeafSeam.{entryMapped_of_exeLoaded, og_threadsafe_of_exeLoaded, og_get4_of_exeLoaded, og_put4_of_exeLoaded}` | `ElfBind.Placement` (load bias 0 for `Og.file`), `Exe.NoTextRelD` (checked via `og_eager_relocs` for eager relocs `lazy = false`), strict `< 2^47` bound, trusted `Dyn.ExeLoaded` transcription of `ld.so`, host SHA-256 digest | **Kernel checker** + **Proof** | Changing ELF file requires re-running `kbytes_def` checks (`decide +kernel`); lazy binding (`lazy = true`) additionally requires `GOT[1..2]` disjoint from RO segments; dynamic remapping is outside `ExeLoaded` |
| `Dyn.ExeLoaded` / `CLI.X86Linux` ↔ `Process.LPS` (Linux kernel syscalls + ELF launch) | **Missing** | `LPS.ELFImage.loadX86` supports static `ET_EXEC` (no `PT_INTERP`, no relocations); `LPS.Machines.x86Ext` has `reportsAccesses = false` (fails closed under lazy `MAP_NORESERVE`); in `Elf.Bridge.Defs` (14 `Task.*` total), 5 are discharged outright on `main`, 1 is proved conditionally, and 8 remain open | `Process.LPS.ELFImage.loadX86`, `Process.LPS.Machines.x86Ext`, `Elf.Bridge.Defs` (open: `Task.elfImage_agrees`, `Task.dynInfo_rd`, `Task.relas_rd`, `Task.lookup_rd`, `Task.needed_rd`, `Task.bound_iff`, `Task.readObject_agrees`, `Task.cst_agrees`; conditional: `Task.roLoaded_of_exeLoaded`) | Static `ET_EXEC` only in LPS; no dynamic linker in LPS; no async signal delivery; `TASK_SIZE` off by one page vs Sv48 in legacy adapter | **Not implemented** (bridge) | Any `LPS.State` or `UserIsa` change affects LPS probes/launches independently until an explicit `CLI ↔ LPS` and `Dyn.ExeLoaded ↔ LPS.State` adapter is proved |

### Key boundary walks

1. **ELF bytes vs mapped/relocated image (`Formats.ELF` / `Elf.Parse` / `DynElf` / `ElfBind` / `Dyn.ExeLoaded` / `LPS.ELFImage` / `CLI.Image.Loaded`)**:
   - Four distinct ELF views coexist: (i) `Formats.ELF` (`readHeader`, `readObject`, used by `LPS.ELFImage` and ET_REL `SqliteJulianDay.Bound`), (ii) `Elf.Link.DynElf` + `ElfBind` (`CodeAt`, `Placement`, `RoLoaded`, `Dyn.ExeLoaded`, used by `Elf.Exe`, `Elf.BufferLeaf`, `SqliteBufferLeaves`, `SqliteTranslationRecord`, and `SqliteLeafSeam`), (iii) `Elf.Parse` (`Silmaril.Elf.Bridge.Defs` defines 14 `Task.*` bridge goals; see exact reconciliation below), and (iv) `CLI.Image.Loaded` (for static CLI segments).
   - **Reconciled `Silmaril.Elf.Bridge.Defs` `Task.*` inventory on `main` (`5 + 1 + 8 = 14`)**:
     - **5 discharged outright** (standard axioms, no open `Task.*` hypotheses): `Task.check_sound` (`Elf.Bridge.check_sound`), `Task.header_silmaril` and `Task.tables_silmaril` (`Proofs.Elf.Bridge.Silmaril`, re-exported via `Elf.Bridge.Thms`), and **`Task.codeAt_iff` and `Task.placement_iff`** (already proved on `main` in `Silmaril/Proofs/Elf/BindEq/Code.lean` and re-exported via `Silmaril/Elf/BindEq/Thms.lean`, together with the unconditional `directCall_of_roLoaded'` and `directCall_of_binds`; separate PR #6902 is ergonomic public-namespace API + `Elf.Bridge` cross-references only, and this PR does not depend on it).
     - **1 proved conditionally**: `Task.roLoaded_of_exeLoaded` (proved in `Silmaril/Proofs/Elf/Exe/Task.lean` as `Exe.roLoaded_task`, conditional on open `Task.dynInfo_rd` and `Task.relas_rd`).
     - **8 open** (no proof in the repository): `Task.readObject_agrees`, `Task.cst_agrees`, `Task.elfImage_agrees`, `Task.dynInfo_rd`, `Task.lookup_rd`, `Task.needed_rd`, `Task.relas_rd`, and `Task.bound_iff`.
     - *(Separately outside `Elf.Bridge.Defs`, `Silmaril/Elf/Facts/Defs.lean` defines `Task.parse_frame` and `Silmaril/Elf/Index/Defs.lean` defines `Task.index_lookup_sound`, `Task.index_symtab_sound`, `Task.gnu_eq_scan`; all 4 are also discharged on `main`, matching `docs/projects/systems/elf.md`.)*
   - `Elf.Exe.roLoaded_of_exeLoaded` is proved **unconditionally** (no `Task`) on the `DynElf`/`ElfBind` view: given `Placement` + `NoTextRelD` + `Dyn.ExeLoaded`, every read-only `PT_LOAD` byte is fetchable/readable in `Process.Memory`. This PR bridges that directly to `BufferLeaf.Object.BoundAt` and `PureLeaf.EntryMapped` via `Region.loadedIn_of_fetchBytes`.
   - `Dyn.ExeLoaded` itself is a **trusted transcription** of glibc `ld.so` relocation placement at load time; it does not prove Linux kernel `load_elf_binary` or dynamic `ld.so` execution, nor does it constrain memory after later `mmap`/`munmap`/`mprotect` syscalls.

2. **Linux process vs ISA state (`Process.CLI.X86Linux`, `Process.LPS.Machines.X86`, `X86.Sys` vs `X86.Ext`, `Ext.Wire`, `Open9`, `Str9*`)**:
   - `X86.Ext.step` uses a sentinel return address (`Returns exit m final`) and has no `syscall` instruction. `X86.Open9.step` treats `ret` as an ordinary pop-and-jump (`Open9.returns_open9` lifts `Ext → Ext8 → Ext9 → Open9`).
   - `Process.CLI.X86Linux` wraps `X86.Ext` with a 4-syscall ABI (`read`, `write`, `exit`, `exit_group`) and a lawful `Env.MemoryLens`. `runs_of_ext_returns` lifts any `Ext.Returns` (and now any `PureLeaf.FirstReturn` via `SqliteLeafSeam.firstReturn_to_cli`) into a silent process segment `[]` preserving descriptors and exit state.
   - `Process.LPS.Machines.x86Ext` wraps `X86.Ext` into LPS's Linux syscall table (`x86SyscallMap` / native x86 arms), treating `syscall` (`0f 05`) with undefined flags as `unmodeled`, setting `reportsAccesses := false` (so `MAP_NORESERVE` fails closed), and omitting async signal delivery (`LPS.Sys.Signal`: no async `SStep`).
   - `X86.Sys` / `Str9K` is a separate lightweight answer-stream syscall wrapper over `Str9G`, distinct from both CLI and LPS.

3. **Syntactic `Body`/fragment and IR boundaries**:
   - **Assembly literals**: `X86.Assembly.Body.Literal` (`x86body%` / `x86asm%`) parses a tiny register-only Intel subset, emits canonical `Ext.encode` bytes, and proves `Region.decode?` round-tripping with zero ELF/Open9/Process imports.
   - **Body comparison**: `X86.Body` (`Decompile.Region`, `relativeListing`, `canonicalView`, `Contract.refinement`) compares bodies at fixed carriers (`Setoid A`) and outcome contracts (`Input → Set Obs`).
   - **Leaf IRs**: `PureLeaf.Program` (EAX accumulator), `PureLeaf.RegisterOp` (straight-line register ops), `PureLeaf.CFG` (acyclic Open9 CFGs), `PureLeaf.Canonical.Expr` (canonical 32-bit expressions across GCC/Clang), `BufferLeaf.IR` (4-byte endian recipes).
   - **General lifted/structured IRs**: `X86.Bir9` (symbolic block IR over `Ext`+`Ext9`, checked by `BlockCert9`), `X86.TVIR` (structured WP/simulation IR used for `Sha256Cli`), `Machine.X86.Lir` (compiler backend IR, not a byte decoder).

### Inventory of existing LLVM, VEX, and C paths (checked code vs absent/proposed)

| Path | What actually exists in the repository | What is NOT implemented / trusted / distinct |
| --- | --- | --- |
| **LLVM / MLIR** | `Silmaril/SSA/MLIR/LLVM/{Defs,Thms}.lean`: concrete scalar LLVM dialect blocks (`add`, `sub`, `mul`, `udiv`) with explicit `AdmissionError` (rejecting `nsw`/`nuw`/`exact`, `poison`, `undef`, unsupported widths/ops) and `ImmediateUB.divisionByZero`. Plus `Silmaril/SSA/{Isotope,LambdaRTL,RVSDG,SeaOfNodes,PEG,Peggy}` for general SSA compiler passes. | **No** LLVM IR ingestion from `clang -emit-llvm` for SQLite `sqlite3.c`, **no** LLVM-to-x86 backend proof for SQLite, **no** memory/GEP/aggregate LLVM dialect proof for SQLite structs. |
| **VEX** | **Intel x86-64 VEX prefix encoding/execution only**: `Silmaril/X86/Features/Vex.lean`, `Silmaril/X86/Features/Ext/Avx/*`, `Silmaril/X86/Str9V/*` (YMM upper halves, selected AVX/AVX2/BMI forms). | **No Valgrind VEX IR** lifter or semantics exists anywhere in the repository. (Binary lifting uses `X86.Decompile`, `X86.Bir9`, `X86.TVIR`, `PureLeaf`, `BufferLeaf`.) |
| **C paths** | Four distinct C tracks: (1) `Compiler.C.PureSpec` (scalar C AST extracted via trusted Clang 19 JSON dump, proved equivalent to Compact C flow; covers 4 SQLite leaves: `sqlite3_threadsafe`, `validJulianDay`, `sqlite3AbsInt32`, `sqlite3_setlk_timeout`), (2) `Compiler.C.Compact` / `Compiler.Clang` / `Compiler.Mir` (Clang JSON → Ail/Mir/Compact C), (3) `Cerberus` (`Silmaril/Cerberus/*`, `CerberusTests`, `tests/cerberus/Sqlite*.lean` — Cerberus Ail/Core elaboration and evaluation on pinned SQLite context slices like `SqliteBuildQueries`, `SqliteGlobalVersion`), (4) `tools/ccomp*` / `tools/c-tv` (CompCert-style compiler/TV tooling). | **No** whole-file C semantics or compilation proof for `sqlite3.c` (260k+ LOC); Clang preprocessing, macro expansion, and AST JSON extraction are **trusted host tooling** pinned by SHA-256 receipts (`examples/sqlite-source-spec/source.json`, `timeout-source.json`). |

### Trusted tooling and unmodeled cases

- **Trusted host tooling**: Python ELF/symbol/digest scripts (`tools/sqlite-leaf-bundle/elf.py`, `tools/sqlite-pure-leaf/check.py`, `scripts/check-sqlite-translation-record.py`), Clang 19.1.7 preprocessor + AST dump (`examples/sqlite-source-spec/generate.py`), `objdump` normalization in `tools/sqlite-replay-ledger/replay.py`, host `sqlite3` binary differential oracle, and Lean's `include_bytes` / `kbytes_def` file-content binding.
- **Unmodeled in the SQLite binary proofs**: hardware microarchitecture/alignment traps (`#AC`), dynamic `ld.so` execution and lazy PLT resolver code, `mprotect`/`munmap` remapping and shared-file aliasing after load, asynchronous Linux signals, multi-threaded memory ordering for SQLite locks (sequential `Atomic9` is not a concurrency proof; `X86.Concurrency.Sqlite` defines finite proposal relations over `Tso`/`Xl` separately), WAL/hot-journal recovery in file/VFS readers (`Formats.Sqlite.Wal` is standalone), and `sqlite3.c` floating-point/UTF-16/overflow/page-split paths.

### Independently runnable test & replay roots and hosted CI coverage

| Root / Command | Exercises | Hosted CI status |
| --- | --- | --- |
| `lake build --wfail +Silmaril.Elf.Corpus.SqliteLeafSeam.Checks` + `SILMARIL_REPLAY_MODULE=Silmaril.Elf.Corpus.SqliteLeafSeam.Checks lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean` | New ELF `ExeLoaded` → `RoLoaded` → `EntryMapped`/`BoundAt` → `Open9`/`CLI.X86Linux` seam + 5 negative/W^X checks + axiom audit | Automatically discovered by `cov-lake-cache scope` (`make scope`) via `Silmaril`'s `Silmaril.Elf.+` glob in `lakefile.toml` (runs on **non-draft** PRs in `ci-lean.yml` `prove` job without modifying `Makefile`) |
| `make check CHECK_TARGETS='+Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks'` | Mixed `-Og` DASL v1 wire replay + `scripts/check-sqlite-translation-record.py` | In `CHECK_TARGETS` + `check-integrations-tools` (non-draft PRs) |
| `make check CHECK_TARGETS='+Silmaril.Elf.Corpus.SqliteAssembly.Checks +Silmaril.Elf.Corpus.SqliteAssembly.MultiLineChecks'` | `x86body%` / `x86asm%` syntactic literals & negative syntax checks | In `CHECK_TARGETS` (non-draft PRs) |
| `make check CHECK_TARGETS='+Silmaril.X86.PureLeaf.Thms +Silmaril.X86.PureLeaf.CFG.Thms sqlite-pure-propose'` | `tools/sqlite-pure-leaf/check.py` (4 pinned GCC `-O2` SQLite leaves + kernel replay) | In `CHECK_TARGETS` + `check-integrations-tools` (non-draft PRs) |
| `make check CHECK_TARGETS='+Silmaril.Elf.LeafBundle.Thms +Silmaril.Elf.LeafBundle.Dasl.Thms +Silmaril.Elf.LeafBundle.Canonical.Checks'` | `tools/sqlite-leaf-bundle/check.py`, `dasl.py`, `tools/sqlite-canonical-pure/replay.py` | In `CHECK_TARGETS` + `check-integrations-tools` (non-draft PRs) |
| `make check CHECK_TARGETS='sqlite_lean sqlite_image_lean'` | Lean SQLite shell + checked 2-page writer differential vs pinned SQLite 3.54.1 | In `CHECK_TARGETS` (non-draft PRs) |
| `lake build --wfail +Silmaril.Machine.SQLite.CommandProcessor.Checks +Silmaril.Machine.SQLite.CommandProcessor.Execute.Checks` | Track D/E point-select compiler + VM execution fixtures | **Already individually discoverable on `main`** by `cov-lake-cache scope` via `Silmaril`'s `Silmaril.Machine.+` glob (editing either file selects its exact `+Module` root); separate PR #6901 adds an explicit `SQLITE_SEAM_CHECK_TARGETS` / `make check-sqlite-seams` convenience entry point (not required by this PR) |
| `lake build --wfail +Silmaril.Elf.Corpus.SqliteRead.Checks +Silmaril.Elf.Corpus.SqliteMutex.Checks +Silmaril.X86.Concurrency.Sqlite.Checks` | Isolated `xRead`/`mutex_leave`/concurrency footprint checks | **Already individually discoverable on `main`** by `cov-lake-cache scope` via `Silmaril`'s `Silmaril.Elf.+` / `Silmaril.X86.+` globs (editing `SqliteRead/Checks.lean` or `SqliteMutex/Checks.lean` selects its exact `+Module` root); separate PR #6901 adds an explicit `make check-sqlite-seams` convenience entry point |
| `.github/workflows/sqlite-replay-ledger.yml` (`tools/sqlite-replay-ledger/replay.py` in Docker) | Full multi-compiler SQLite rebuild & strict replay ledger (`test_diagnostic_history.py` + Docker rebuild) | `strict` (cold Docker rebuild) runs **nightly on `main`** and by hand (`gh workflow run sqlite-replay-ledger.yml --ref <branch>`), **never on PRs**; on PRs touching the ledger, diagnostic receipts or frozen baseline inputs, `checks` runs only `test_diagnostic_history.py` + `test_baseline.py` (Python/Git, no Docker or Lean) |

> **Important CI pitfalls**:
> 1. `.github/workflows/ci.yml` (`lean` job) gates on `!github.event.pull_request.draft`, and the `strict` job of `.github/workflows/sqlite-replay-ledger.yml` never runs on PRs (its PR `checks` job is Python/Git only). A green check badge on a **draft** PR only reflects `changes`/`helpers`—never treat a draft run as Lean coverage, and never treat any PR's checks as strict replay coverage: dispatch the replay on the branch or read the nightly `main` run.
> 2. Because `Makefile` is not in `SCOPE_EXCLUDE`, editing `Makefile` triggers `cov-lake-cache scope` full-suite fallback (`FULL_SUITE: true`), which exercises the entire repository's runtime/integration tests and is checked against the 600 s non-compile `CI time budget` (`scripts/check-ci-time.py`), whereas pure Lean changes under `Silmaril/` globs stay narrowly scoped.

---

## 2. Pilot Seam Analysis & Incremental Change Rules

### Pilot seam: Register leaf → ISA/Process and Immutable Code / W^X

The pilot landed in `Silmaril.Elf.Corpus.SqliteLeafSeam` isolates two distinct
concerns:
1. **Syntactic certificate independence**: `SqliteAssembly.returnOne` (`x86body%`)
   and `PureLeaf.check` / `checkRegisters` depend only on `X86.Ext` syntax/decode
   and `PureLeaf` IR—never on `Dyn.ExeLoaded`, `Open9`, or `CLI.X86Linux`.
   Semantic meaning is attached *externally* via `FirstReturn.returns`,
   `firstReturn_to_open9`, and `firstReturn_to_cli`.
2. **Code immutability vs W^X**: `SqliteLeafSeam.Checks.wx_does_not_prevent_remapping`
   gives a kernel-checked witness that `MemoryWX` (`∀ r ∈ mem.regions, !(write && execute)`)
   on both `memBefore` and `memRemapped` does **not** preserve `Region.LoadedIn`.
   W^X is a *per-state permission predicate*, whereas code immutability across a
   run requires a *transition invariant*:
   - **No writable alias** to the same physical/file backing pages (shared `mmap`
     with a separate `PROT_READ|PROT_WRITE` mapping or `/proc/self/mem` write
     bypasses a read-only VMA's `PF_W = 0` bit).
   - **No remapping / permission escalation** of the code VA range (`munmap` +
     `mmap`, `mremap`, `mprotect(..., PROT_WRITE)`). Note that LPS's
     `mprotectSpec` (`Silmaril/Process/LPS/Sys/MmExt.lean`) only models
     `PROT_READ|PROT_WRITE` on anonymous maps and fails closed (`unmodeled`) on
     `PROT_EXEC` transitions, which is conservative—not a proof that arbitrary
     Linux programs cannot remap code.
   - **Read-only code observations**: for a leaf with no syscalls (`[]`) and no
     writes to the code span (`WritesWithin` disjoint from code), `LoadedIn`
     persists across every step of the leaf automatically. Across interprocedural
     or syscall boundaries, callers must thread an explicit **code-region
     preservation invariant** (`∀ a ∈ codeSpan, mem'.fetchBytes ... = mem.fetchBytes ...`).

### Model-revision impact: Replay vs Transfer vs Repair vs Rewrite

| Model change | Effect on existing proofs | Preferred engineering strategy |
| --- | --- | --- |
| New SQLite build / compiler version producing different bytes within existing IR (`PureLeaf`/`BufferLeaf`) | **Replay only** (re-run proposer + `decide +kernel` + `Replay.lean`) | Zero proof edits; reuse `check_sound` / `validateReceipt_sound` / `entryMapped_of_exeLoaded` |
| Additive ISA extension (e.g. `Ext` → `Ext8` → `Ext9` → `Open9` → `Str9*` → `Str9L` with DF clear) | **Old → new transfer** (zero leaf re-proofs) | Prove one `Isa.Extends` / `Hom` / guarded step-preservation theorem (`returns_of_ext`, `Str9L.run_of_str9v`) and lift all existing leaves uniformly |
| Tightening / refining an operator on edge cases (e.g. C signed overflow UB, IEEE-754 NaN payload/signaling, or DF=1 string ops) | **Guarded agreement on old clients** | Keep old clients green by stating an explicit domain guard (`fitsInt32`, `!isNaN`, `df = false`) on which the new model agrees with the old (`AgreesOn`), rather than rewriting old proofs globally |
| Tightening a memory/loader premise (e.g. `lazy = true` GOT slots, or `CodeAt` alignment) | **Minimal proof repair** at the seam | Repair only the seam lemma (`Exe.roLoaded_of_exeLoaded` / `entryMapped_of_exeLoaded`), keeping syntactic certificates and per-op simulations untouched |
| Fundamental state/observation change (e.g. sequential `Ext` → weak-memory `Tso`/`Xl` or async signals) | **New semantic layer (not a rewrite of the sequential leaf)** | Keep sequential leaf theorems as reusable single-thread charts; prove a separate soundness/interleaving theorem (e.g. DRF-SC or fenced-region lifting) over explicit `MemEvent` footprints |

### Failure & outcome taxonomy (no universal lattice)

Do **not** collapse distinct failure modes into a single `none` or assume both
refinement directions (`⊆` and `⊇`) hold:
- **No-UB obligation (`Safe`)**: caller-side proof obligation that an abstract
  specification's behavior set is not `⊤` (top / arbitrary behavior), e.g.
  `SqliteRead.sound` and `SqliteMutex.sound`. Excluding UB is *not* progress.
- **Poison / `undef` / `undefinedCondition`**: value- or flag-level
  indeterminacy (`MLIR.LLVM.AdmissionError.{poison,undef}`,
  `Ext.Outcome.undefinedCondition`). Reading an undefined flag in a branch or
  `syscall` transitions to `unmodeled` (`LPS.Machines.x86Step`), not a known value.
- **Architectural faults (`dataFault`, `fetchFault`, `divideFault`, `trapped`)**:
  concrete synchronous trap outcomes (`Ext.Outcome`), mapped to `fault` (death)
  in LPS—distinct from UB and distinct from silent stuckness.
- **Stuck / `unmodeled` / `unsupported`**: model incompleteness (fail-closed
  refusal to claim a transition, e.g. `Ext.Outcome.undecodable`, LPS `unmodeled`,
  Integrity `unsupported`). Never interpret `unmodeled` or `none` as a proof of
  hardware `#UD` or `SQLITE_CORRUPT`.
- **Unspecified behavior**: bounded nondeterminism within a declared set (e.g.
  buffer contents inside destination span on non-short `xRead` errors in
  `ReadBoundary`, or `ENOMEM` spurious failure in `LPS.Sys.Mmap`).
- **Refinement direction**: implementation-to-spec is `Obs(impl) ⊆ Obs(spec)`
  (safety/soundness); progress (`Obs(impl).Nonempty` or termination) must be
  proved separately (`X86.Body.Entry.observations_nonempty`, `FirstReturn`).

### No-signals / isolated-filesystem happy paths and departure behavior

- **Sufficient assumptions for a happy-path SQLite slice**:
  1. Single-threaded process (or DRF under explicit mutex ownership);
  2. No asynchronous signal delivery (in LPS, `SStep` has no async signal edge;
     `rt_sigaction`/`rt_sigprocmask` only track `sigmask` and terminal `SIGABRT`);
  3. Isolated filesystem snapshot: no concurrent external writers to the DB file,
     no pending `-wal` frames or hot rollback journal (header read version 1 or
     coherent main-file hypothesis), `SQLITE_OMIT_LOAD_EXTENSION=1`, fixed
     connection encoding (UTF-8) and pragma profile;
  4. No code-region remapping/aliasing (`NoTextRelD` + code-span preservation).
- **What can be said on departure** (rather than silently assuming it away):
  - Async signal / unmodeled syscall / `MAP_NORESERVE` fault / unsupported SQL
    or header feature → **fail-closed `unmodeled` / `unsupported`** (soundness
    claim stops at the departure boundary; no false invalid/corrupt verdict).
  - Synchronous `EFAULT` / `EINTR` / short `read` / `ENOMEM` → **explicitly
    represented error branch** (`CLI.Env.linux` vs `eintrClean` vs `reliable`,
    `ReadBoundary` short-read zero-fill, `LPS.Sys.Mmap` `ENOMEM`), where the
    theorem preserves caller-visible memory frames outside the faulted buffer.
  - Fatal `SIGABRT` via `tkill`/`tgkill` → explicit `killEv`, never `exitEv`.

---

## 3. Consilience, Evidence Taxonomy, and Staged Roadmap

### Evidence hierarchy (keep these four levels strictly distinct)

1. **Observed traces**: concrete executions on real hardware/OS (`strace`,
   `gcov`, native `sqlite3` 3.54.1 runs, `tools/litmus-hw`). They sample allowed
   behaviors and rank proof effort; they **never** establish exhaustiveness,
   determinism, or unreachability.
2. **Finite executable / model checks**: bounded differential harnesses
   (`tools/x86-difftest`, `tests/formats/sqlite-shell/check.py`, `tools/litmus-x86`
   against `herdtools7` corpus) and kernel `decide +kernel` checks on finite
   concrete fixtures.
3. **Validated correspondences**: per-artifact certified translations
   (`PureLeaf`, `BufferLeaf`, `LeafBundle`, `Dasl.TranslationRecord`,
   `SqliteSourceSpec`) proved by a sound Lean checker on exact pinned inputs
   plus audited host provenance.
4. **Quantified theorems**: universally quantified semantic/refinement/framing
   theorems over arbitrary admitted inputs, memory states, and placements
   (`CommandProcessor.execute_iff`, `Exe.roLoaded_of_exeLoaded`,
   `SqliteLeafSeam.og_threadsafe_of_exeLoaded`).

### Positive and negative litmus evidence plan

- **x86 ISA & weak memory**: pair `tools/x86-difftest` (positive/negative opcode
  and flag-undefinedness checks against native x86-64 hardware) with
  `tools/litmus-x86` (`herdtools7` corpus: SB/MP/LB/IRIW positive TSO-allowed
  and negative TSO-forbidden outcomes against `X86.MemoryModel.{Tso,Xl}`).
- **Linux syscall & loader boundary**: positive and negative `Process.LPS.Probes`
  (49 pinned probes: `Exit42`, `WriteEfault`, `ReadBadfd`, `OpenMissing`,
  `UnknownSyscall`, `ArchPrctl`) plus negative loader/permission checks
  (`SqliteLeafSeam.Checks`: non-exec fetch, misaligned RSP, textrel, W^X remap).
- **SQLite query & file-format differential**: positive and negative fixtures
  against pinned SQLite 3.54.1 (`tests/formats/sqlite-shell/check.py`,
  `Formats/Sqlite/Integrity` trichotomy fixtures: valid vs unsupported vs
  SQLite-invalid), explicitly recording query text, DB bytes/SHA-256, compile
  profile (`-DSQLITE_THREADSAFE=1`, `-DSQLITE_OMIT_LOAD_EXTENSION=1`,
  `SQLITE_MAX_MMAP_SIZE=0`), and connection/pragma settings.

### SQL slice progression (with explicit build/connection settings)

| Slice | Query & DB profile | Purpose & ranking |
| --- | --- | --- |
| **S0: Table-free arithmetic** | `SELECT 1+1;` (in-memory `:memory:`, default UTF-8, no extensions, no journal/VFS file I/O) | Exercises tokenizer → Lemon parser → trivial VDBE `OP_Integer`/`OP_Add`/`OP_ResultRow`/`OP_Halt` + `sqlite3_step`/`column_int64` without B-tree/Pager/OS I/O |
| **S1: In-memory single table** | `CREATE TABLE t(id INTEGER PRIMARY KEY, v INTEGER NOT NULL) STRICT; INSERT ...; SELECT v FROM t WHERE id = ?1;` (`:memory:`) | Exercises schema catalog, rowid table insertion/lookup, affinity/STRICT checks, and allocator/handle lifecycle (`Machine.SQLite.{Allocator,Handle,GlobalState}`) |
| **S2a: File-backed single table (no indexes)** | `SELECT v FROM sample WHERE id = ?1` on immutable 2-page → multi-page file-backed DB (rollback journal absent, read version 1, UTF-8, `reserved = 0`). Use **gcov traces** of pinned SQLite 3.54.1 to *rank* hot functions/edges for proof priority (never as proof of reachability). | Connects `Formats.Sqlite.{File,TableLeaf,Integrity}` + `Machine.SqliteVfs` + `SqliteRead` (`xRead`) + `CommandProcessor.execute_iff` |
| **S2b: File-backed single table (with indexes)** | Add `CREATE INDEX` + `WHERE col = ?1` (integer/NULL keys, BINARY collation, then interior pages) | Extends `Formats.Sqlite.Integrity` index-leaf checks and `MultiDivider` interior traversal to multi-level B-trees |
| **S3: Concurrent connections / effects** | Multi-connection read/write traces with explicit mutex (`SqliteMutex`), VFS lock states, and rollback-journal/WAL commit boundaries | Connects `Machine.SQLite.VirtualMachine.{Concurrent,Isolation}`, `X86.Concurrency.Sqlite`, `Process.Mt`, and `Servers` linearizability/SC institutions |

### Prioritized Milestones (M0–M6)

| Milestone | Depends on | Concrete module anchors | Smallest proof / test deliverable | Acceptance criteria |
| --- | --- | --- | --- | --- |
| **M0 (Landed in this PR): Loader → Leaf → ISA/Process seam** | `main` | `X86.Decompile.Region`, `X86.PureLeaf.Thms`, `Elf.BufferLeaf.Thms`, `Elf.Corpus.SqliteTranslationRecord.Thms`, `Elf.Corpus.SqliteLeafSeam.{Thms,Checks}` | `entryMapped_of_exeLoaded`, `Verified.execute_of_exeLoaded`, `og_threadsafe_of_exeLoaded`, `returnOne_cli_linux`, + 5 negative/W^X regressions | `--wfail` build, `Replay.lean` kernel replay on all 6 modules, standard axioms only, discovered by `cov-lake-cache scope` via `Silmaril.Elf.+`, non-draft CI green |
| **M1: Hosted convenience roots & open `Elf.Bridge` reader/loader goals** | M0 | `Makefile`, `Silmaril/Elf/BindEq/Thms.lean`, `Silmaril/Elf/Bridge/{Defs,Thms}.lean`, `Silmaril/Proofs/Elf/Exe/Task.lean` | (a) Ergonomics (tracked independently in #6901 and #6902): explicit `make check-sqlite-seams` convenience entry point over the four already-discoverable SQLite seam check roots + `Elf.BindEq.Thms`, and public `Silmaril.Elf.BindEq.*` re-exports + `Elf.Bridge` cross-references for `Task.codeAt_iff` / `Task.placement_iff` (already proved on `main`); (b) discharge genuinely open `Elf.Bridge` goals `Task.dynInfo_rd` + `Task.relas_rd` (making `Task.roLoaded_of_exeLoaded` unconditional) and `Task.elfImage_agrees` | `make check-sqlite-seams` runs the named SQLite roots; `Exe.roLoaded_task` drops `Task.dynInfo_rd`/`relas_rd` premises; `Task.elfImage_agrees` discharged with standard axioms only |
| **M2: Code-preservation invariant & call-chain composition** | M0, M1 | `Process.CLI.X86Linux.Call`, `Elf.Corpus.SqliteJulianDay.Bag.Call`, `Machine.Link.SysVBag`, `X86.Sep.SysV` | Prove a reusable **code-span preservation** + **may-effect footprint** (`WritesWithin`) composition rule for direct `CALL` chains (`computeYMD → validJulianDay` and `caller → sqlite3_threadsafe`) and a negative aliasing/remapping test | Two-function call chain composed under `Dyn.ExeLoaded` without re-assuming `EntryMapped` at callee return; explicit may-effect bound on stack + data |
| **M3: Slice S0 (`SELECT 1+1`) VDBE + C-leaf bridge** | M2 | `Formats.Sqlite.Vdbe`, `Formats.Sqlite.Grammar.Lemon`, `Machine.SQLite.{Tokenizer,Parser,CodeGenerator,VirtualMachine}`, `Compiler.C.PureSpec.Sqlite` | Extend `CommandProcessor` + `VirtualMachine` with table-free constant arithmetic (`SELECT 1+1`), prove agreement with a differential test against pinned SQLite 3.54.1, and verify gcov-ranked pure C helpers (`sqlite3GetVarint` 1-byte/multi-byte, `daysOfMonth`) | End-to-end Lean proof for `SELECT 1+1` in the VDBE model + differential check against native 3.54.1 + 1 new gcov-ranked binary leaf proved via `LeafBundle` |
| **M4: Slice S1/S2a storage + ABI `xRead` handler closure & reusable resource specs** | M2, M3 | `Machine.SqliteVfs.PageRead.ReadBoundary`, `Elf.Corpus.SqliteRead`, `Machine.SQLite.{Allocator,Handle,Storage,BTree,Pager,VFS}`, `X86.Sep.Alloc` | (a) Close one concrete `xRead` returning-handler proof (or an explicitly isolated mock-VFS ELF function) meeting `ReadBoundary.returning_handler_agrees_with_fill`; (b) factor reusable **mutex / allocator / refcount / channel** specs with explicit memory/file/socket may-effect bounds and code/data separation; (c) add conditional IEEE-754 FP/real-arithmetic guard specs (`Numeric`, `X86.Float`) for `REAL` values / `datetime` | Composed `readDbPage` dispatch → handler → `PageRead.Acquire` theorem on a 2-page fixture; negative short-read/out-of-bounds checks; reusable resource specs instantiated in at least 2 clients |
| **M5: `CLI.X86Linux` / `Dyn.ExeLoaded` ↔ `Process.LPS` bridge** | M1, M2 | `Process.LPS.ELFImageX86`, `Process.LPS.Machines.X86*`, `Process.CLI.X86Linux`, `Process.TypedSyscall` | Prove a restricted static `ET_EXEC` adapter showing `Process.LPS.ELFImage.loadX86` implies `CLI.Image.Loaded` + `Region.LoadedIn` for executable `PT_LOAD`s, and relate `LPS.Machines.x86Ext` non-syscall steps to `X86.Ext.step` | Concrete static x86 ELF binary (e.g. minimal SQLite leaf harness or `Exit42`) executes a certified `PureLeaf` body inside `Process.LPS` with no duplicated loader invariant |
| **M6: Staged concurrency, weak memory, and external-framework pilots** | M3, M4, M5 | `Logic.Temporal.TLA`, `Wasm.Logic.Iris`, `X86.Sep`, `X86.MemoryModel.{Tso,Xl}`, `Process.Mt`, `Sim.X86Real`, `X86.Concurrency.Sqlite` | Staged pilots (each gated on an explicit boundary doc + small checked fixture before any broad port): see triggers below | Each pilot delivers one small checked theorem + positive/negative litmus test with audited license/provenance |

### When to bring in external / higher-level frameworks (staged triggers)

- **TLA+ / Quint institutions (`Silmaril/Logic/Temporal/TLA/*`, `docs/projects/logic/tla-quint-import.md`)**:
  Bring in at **M4/M6** for protocol-level state machines—specifically SQLite
  pager locking states (`UNLOCKED`/`SHARED`/`RESERVED`/`PENDING`/`EXCLUSIVE`),
  rollback-journal/WAL commit-and-crash protocols, and multi-connection
  isolation—*after* single-connection S2a storage invariants are stable. Keep
  TLA+/Quint strictly above the VFS/Pager boundary via an institution morphism,
  not coupled to x86 decoding.
- **Iris / separation logic (`iris` dep in `lakefile.toml`, `Silmaril/Wasm/Logic/Iris`, `Silmaril/X86/Sep`)**:
  Bring in at **M4/M6** when proving heap-manipulating SQLite C/x86 components
  with aliasing, dynamic allocation, and shared-memory concurrency (e.g.
  `sqlite3_mutex` + pager cache slots + refcounted `DbPage`/`Mem` ownership).
  Start with a single pilot module (e.g. framing `X86.Sep.SysV` over a 2-slot
  cache or mutex acquire/release) rather than rewriting leaf proofs that already
  finish cleanly with `WritesWithin`.
- **Veil porting**:
  No Veil code exists in the repo today. Only consider porting Veil components
  at **M6** *after* (1) verifying exact upstream license and provenance
  compatibility for `NOTICES/`, and (2) defining a concrete pilot boundary (e.g.
  an automated transition-system invariant for pager/WAL locking) that clearly
  improves on existing `TLA` / `MulticoreVM` tooling.
- **Emulator subsets (including Wasm, `Silmaril/Sim/X86Real`, `tools/sqlite-wasm`)**:
  Useful at **M3/M4** as an independent differential execution oracle and
  sandboxed test target (comparing lean-sqlite, native x86-64 3.54.1, and
  `sqlite-wasm` traces on S0–S2b queries), while keeping Wasm-simulation
  consumers (`Sim.X86Real`) strictly separate from Linux x86 process claims.
- **Weak-memory comparison & high-level concurrency (`X86.MemoryModel.{Tso,Xl}`, `Process.Mt`, `X86.Concurrency.Sqlite`, `tools/litmus-x86`)**:
  Bring in at **M6 (Slice S3)** via a DRF-SC / fenced-region bridge connecting
  sequential `Open9`/`Str9Fs` leaf proofs to `Tso.XWeakStep` / `Litmus.AxReach`
  using explicit `X86.MemEvent` footprints, backed by positive and negative
  `herdtools7` litmus regressions.

---

## Verification commands for this PR

```sh
scripts/check-layout.sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteLeafSeam.Checks \
  +Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks \
  +Silmaril.Elf.Corpus.SqliteAssembly.Checks \
  +Silmaril.Elf.Corpus.SqliteAssembly.MultiLineChecks
for mod in \
  Silmaril.X86.Decompile.Region \
  Silmaril.X86.PureLeaf.Thms \
  Silmaril.Elf.BufferLeaf.Thms \
  Silmaril.Elf.Corpus.SqliteTranslationRecord.Thms \
  Silmaril.Elf.Corpus.SqliteLeafSeam.Thms \
  Silmaril.Elf.Corpus.SqliteLeafSeam.Checks; do
  SILMARIL_REPLAY_MODULE="$mod" lake env lean -DwarningAsError=true \
    tools/compiler-explorer/Replay.lean
done
make check CHECK_TARGETS="+Silmaril.Elf.Corpus.SqliteLeafSeam.Checks +Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks"
python3 -B tools/sqlite-replay-ledger/test_diagnostic_history.py
```

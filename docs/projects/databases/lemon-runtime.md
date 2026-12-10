# Lemon parser objects and linked ELF

This companion guide to [Lemon and the SQLite parser](sqlite-lemon.md) documents
the fixed-depth parser-object memory contract (applicable both to normalized
Lemon tables and to caller-supplied `Machine` instances), the native C layout
and ABI evidence, SQLite's growable-stack boundary, and the path for lifting an
`ET_REL` parser contract to a linked ELF executable. For build commands,
pinned upstream revisions, and table/push differential checks, see
[Quick start and checks](sqlite-lemon.md#quick-start-and-checks) and
[Pinned sources and attribution](sqlite-lemon.md#pinned-sources-and-attribution).

## Fixed-depth runtime contract

### Abstract transition semantics

[`Runtime/Defs.lean`](../../../Silmaril/Formats/Lemon/Runtime/Defs.lean)
parameterizes the push engine over a grammar `Machine` (which supplies shift,
reduce, accept, error, and invalid decisions) and a relational `Handler` (which
gives semantic values, world effects, and observations for reductions, hooks,
and destructors). One feed may perform several reductions against the same
lookahead before returning. EOF is major code `0` in C and still carries a minor
argument. An initialization context (`%extra_context`) stays bound across calls;
an optional per-feed extra argument (`%extra_argument`) is stored on each feed
and may be read by cleanup; builds omitting either parameter can instantiate it
with `Unit` and omit its struct field. Bindings themselves are immutable in this
profile, though handlers may mutate resources referenced through them.

The model targets a positive fixed `YYSTACKDEPTH` with `YYNOERRORRECOVERY` and
no `error` symbol. It excludes debug tracing, coverage, stack-peak
instrumentation, and concurrent or reentrant access to the same parser object.
The effects at each finite return match `tool/lempar.c`:

| Path | Stack and effects |
| --- | --- |
| Init | Set state and major to zero at the sentinel (slot 0). Top and base point to slot 0; end points inclusively to the last inline slot (`capacity - 1`). Init leaves the sentinel minor and the extra-argument field unspecified. |
| Syntax error | Run the syntax-error hook, then discard the lookahead. The stack at the point of error stays live. |
| Accept | Pop the sole root above the sentinel and run the accept hook. The template calls neither a root nor a lookahead destructor here; actions must account for their values. An initialized engine at the sentinel can accept another feed if its context satisfies the caller's protocol. |
| Fixed overflow (shift or empty reduction) | Drain the live stack top-first, then run the overflow hook. The template does not call a destructor for the attempted lookahead on this path. |
| Finalize / Free | Finalize relinquishes remaining live entries top-first (including a no-op for symbols with no destructor) without resetting the C top field. The contract returns raw storage and requires Init before another feed. Free then invokes the supplied outer release callback. |

### Byte ownership and storage lifecycle

[`Runtime/Memory/Defs.lean`](../../../Silmaril/Formats/Lemon/Runtime/Memory/Defs.lean)
models bounded, aligned byte regions (`Memory`) with logical release-domain
ownership (`owner`) and active-object tokens (`activeObject`). Live slots own
semantic values through `Encoding.ownsValues` and hold byte representations of
control, major, and minor fields, with `minor` allowed to mask inactive union
bytes and padding; slot 0 owns no minor. Frames preserve bytes outside
`sizeof(yyParser)` and tokens belonging to other objects.

Outer `Allocator` callbacks (`AllocCall`, `FreeCall`) record allocator-domain
world effects and pair allocation with a release callback from the same domain.
Allocation may return `none` (null) with callback world effects while leaving
memory unchanged. A free wrapper with `nullFree = true` returns immediately on
null without invoking the release callback; `YYPARSEFREENEVERNULL` sets
`nullFree = false`, disabling that guarded branch.

`Spec.init` and `Spec.finalize` also accept caller-borrowed storage
(`Storage.borrowed bytes`) whose size is at least `sizeof(yyParser)` with the
required alignment. Size is a precondition on caller memory because the C
initializer takes no size argument and parser capacity is a compile-time entry
count including the sentinel. Finalize returns `Raw` storage and preserves any
caller bytes outside `sizeof(yyParser)`. Builds defining
`*_ENGINEALWAYSONSTACK` (`heapAPI = false`) omit the Alloc/Free pair.
`Fallback` is a pure table query independent of any parser object.

### Proved Lean theorems and kernel-checked examples

[`Runtime/Memory/Thms.lean`](../../../Silmaril/Formats/Lemon/Runtime/Memory/Thms.lean)
proves six theorems (standard axioms; proofs in
[`Proofs/Formats/Lemon/Runtime/Memory.lean`](../../../Silmaril/Proofs/Formats/Lemon/Runtime/Memory.lean)):

- `Feed.preservesCapacity` and `Trace.preservesCapacity`: single feeds and
  multi-feed traces preserve `stack.length < capacity`.
- `Layout.slot_in_object`: under `Layout.WellFormed`, every slot
  `index < capacity` lies within `[base, base + objectSize)`.
- `Raw.excludes_live`: `Raw` storage (including post-`Finalize` storage) cannot
  satisfy `Spec.live` without a fresh `Init`.
- `Spec.alloc_free_restores_storage`: a direct `Spec.alloc`/`Spec.free` pair
  restores the exact byte, owner, and active-object footprint and guarantees the
  release callback belongs to the allocation's domain.
- `Spec.alloc_null_unchanged`: a failed (null) allocation leaves memory
  unchanged while permitting callback world effects.

[`Runtime/Tests.lean`](../../../Silmaril/Formats/Lemon/Runtime/Tests.lean)
exercises acceptance and reuse, syntax error, overflow, successful and null
allocation, the `nullFree = false` restriction, borrowed storage reinitialization,
and rejection of `Spec.free` on borrowed storage.

**Scope limit:** these theorems are about the Lean transition and byte-layout
relations. A byte-to-machine refinement connecting compiled x86-64 code to
`Runtime.Memory`, and an instantiation for SQLite's grammar and C semantic
actions, remain open.

## Native layout and ABI evidence

Under `--push`, [`tools/sqlite-lemon/check.sh`](../../../tools/sqlite-lemon/check.sh)
compiles [`LemonAbi.c`](../../../tests/formats/sqlite-lemon/LemonAbi.c) against the
standalone `parse.c` (both default and extended profiles) rather than the
amalgamation, because the amalgamation defines `sqlite3Parser_ENGINEALWAYSONSTACK`
and omits `Alloc`/`Free`. `LemonAbi.c` statically asserts the macro profile
(`YYSTACKDEPTH == 50`, `YYDYNSTACK == 1`, `YYNOERRORRECOVERY == 1`,
`YYPARSEFREENEVERNULL == 1`), all six C wrapper signatures via `_Generic`, and
(gated on Linux x86-64 LP64) the struct sizes, alignments, and field offsets.
`nm` checks all six defined global `T` exports (`sqlite3Parser`,
`sqlite3ParserInit`, `sqlite3ParserAlloc`, `sqlite3ParserFinalize`,
`sqlite3ParserFree`, `sqlite3ParserFallback`).

The [fixed-depth native fixture](../../../tests/formats/sqlite-lemon/fixtures/lemon-push.y)
additionally checks callback size (`sizeof(yyParser)`), null allocation, guarded
null free, successful allocation/free, borrowed reinitialization, and
preservation of a 2-byte suffix adjacent to the caller's `yyParser`.

| Type | Checked Linux x86-64 LP64 layout |
| --- | --- |
| `yyParser` | Size 1232, alignment 8. `yytos` at 0, `pParse` at 8, `yystackEnd` at 16, `yystack` at 24, inline array `yystk0` at 32 (`32 + 50 × 24 = 1232`). |
| `yyStackEntry` | Size 24, alignment 8. Two-byte `stateno` (`YYACTIONTYPE`) at 0, two-byte `major` (`YYCODETYPE`) at 2, 16-byte `minor` (`YYMINORTYPE`) at 8. |
| `Token` | Size 16, alignment 8. Text pointer `z` at 0, 32-bit length `n` at 8. |

Under the [System V AMD64 ABI](https://gitlab.com/x86-psABIs/x86-64-ABI) for the
checked C signatures:

- `sqlite3Parser(void *, int, Token)`: handle in `rdi`, major `int` in `esi`,
  two INTEGER eightbytes of `Token` in `rdx` (`z`) and `rcx` (low 32 bits hold
  `n`).
- `sqlite3ParserAlloc(void *(*)(u64), Parse *)`: allocator callback in `rdi`,
  context in `rsi`, returned pointer in `rax`.
- `sqlite3ParserInit(void *, Parse *)`: handle in `rdi`, context in `rsi`.
- `sqlite3ParserFinalize(void *)`: handle in `rdi`.
- `sqlite3ParserFree(void *, void (*)(void *))`: handle in `rdi`, release
  callback in `rsi`.
- `sqlite3ParserFallback(int)`: token code in `edi`, fallback code in `eax`.

SQLite declares `%extra_context` (`Parse *pParse`) and omits `%extra_argument`.
The Lean runtime leaves layout, byte encodings, and calling convention
parametric.
[Pinned grammar](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/parse.y)

### SQLite growable stack and driver boundary

SQLite sets `YYNOERRORRECOVERY` and `YYPARSEFREENEVERNULL`, starts with 50
inline entries, and enables `YYDYNSTACK` via `%realloc` and `%free`. Extending
the fixed-depth model to a growable stack requires tracking an external stack
block, its allocator domain, and the context-dependent depth limit: the first
resize copies inline entries into heap storage; later resizes may relocate the
block and rebase `yytos` and `yystackEnd`; a failed resize must preserve the
prior storage through overflow cleanup; and `Finalize` must release any external
stack block before the caller releases the parser object.

The current port models fixed-depth stacks (including the traced SQLite pushes
that stayed on the 50-entry inline array). SQLite's driver
([`src/tokenize.c`](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/src/tokenize.c))
separately owns tokenization, automatic trailing-semicolon insertion where
needed, the `Parse` context, stopping rules, and SQL execution.
[Pinned template](https://github.com/sqlite/sqlite/blob/1e4e45df2465b56feeccc75f413be502768f95a9/tool/lempar.c)

## Transferring an ET_REL contract to an executable

Silmaril's public x86-64 static linking and ELF binding layers define the
obligations for lifting a standalone relocatable parser object (`ET_REL`) to a
linked executable:

1. **Specify and prove the translation unit.** Pin a standalone parser object,
   its ABI, compilation flags (`Unit.Config`), and source contract. Annotate its
   defined and undefined globals in `Unit.TU`, and prove its entry points as
   `FnSpec` contracts linked to `Runtime.Memory` via a representation lemma.
   `TU.Sat` quantifies over slots, well-formed placements (`WellPlaced`), symbol
   valuations, relocated unit images (`TU.image`), step indices, and flag-aware
   extending contexts (`Extends`). Justify every relocated call and data
   reference in `TU.image`; the `tu_sat_of_code` shortcut applies only when
   `u.object.relocations = []`.
   [Unit](../../../Silmaril/X86/Link/Unit/Defs.lean) ·
   [Contract](../../../Silmaril/X86/Link/Contract/Defs.lean) ·
   [Function specs](../../../Silmaril/X86/Link/FnSpec/Thms.lean)

2. **Discharge imported guarantees and table data.** Use `AbiCompatible` to
   check unit ABI tags and `ImportsClosed` to supply a provider (up to
   `FnSpec.Sub`) for each named import. Non-executable linked sections (`.rodata`
   parser tables, `.data`, `.bss`) enter the precondition frame via
   `data_section_ro` (`bytesPtRO`) and `data_section_rw` (`bytesPt`) under
   `ImageLoaded` and `ImagePerms`. Allocation and release function pointers
   arrive as caller arguments, so the caller precondition must supply their
   callback ABI and paired release domain. On the raw `link_compose` path,
   assumed external/absolute symbols (`ext`) require ABI external-tag checks
   (`externalsTag` / `policy.externals`) and safety proofs at their resolved
   addresses; by contrast, `validated_compose` currently requires strictly
   closed imports (`ImportsClosed (logicOn I) units []`).
   [ABI](../../../Silmaril/X86/Link/Abi/Defs.lean) ·
   [Composition](../../../Silmaril/X86/Link/Contract/Thms.lean) ·
   [Data-section lemmas](../../../Silmaril/X86/Link/FnSpec/Thms.lean)

3. **Validate each linked image.** Pin the input objects, selected archive
   members (provenance), link arguments, output bytes, and a linker `Witness`
   (`layout`, `dropped`, `absolute`, `entry`). `validateN_sound` proves
   `Validated`, relating the bytes to `Relocation.link` on
   `prepare parsed W.dropped` (which runs `Profile.normalize` for static weak
   resolution and clearing `SHF_MERGE`/`SHF_STRINGS`, followed by
   `dropSections`) and checking that each linked section sits byte-exactly (with
   zero fill and matching permissions) in a `PT_LOAD` segment. `validated_compose`
   requires `prepare parsed W.dropped = units.map TU.object`; using the opt-in
   `validateProfileN` / `ValidatedProfile` path (non-default `W.profile` or
   merged-string `W.pieces`) requires a bridge to the composed units. The static
   relocation profile in `Relocation.link` supports only `R_X86_64_64`, `PC32`,
   `PLT32`, `32`, and `32S` (`-fno-pic -no-pie` and `--no-relax`), and rejects
   COMMON, TLS, IFUNC, section groups, and GOT/PLT synthesis or relaxation.
   [Validation defs](../../../Silmaril/X86/Link/Validate/Defs.lean) ·
   [Validation theorems](../../../Silmaril/X86/Link/Validate/Thms.lean) ·
   [x86-64 relocation profile](../../../Silmaril/X86/Linking/Defs.lean)

4. **Establish loaded preconditions and dynamic-ELF limits.** Under closed
   imports, `validated_compose` yields step-indexed partial correctness (`SafeN`,
   not termination) at each export's linked address given entry liveness,
   `ImageLoaded`, an aligned stack (`FnSpec.EntryAligned`) with sufficient
   budget, and a framed `SysVPre`. Startup and callback preconditions are proved
   separately. On the file-binding side, `ElfBind.Bound` resolves `.symtab` or
   `.dynsym` selectors to a virtual address, `ElfBind.CodeAt` checks the bytes
   in a read-only executable `PT_LOAD` segment, `ElfBind.code_loaded` derives
   fetchable code bytes (`mem.fetchBytes`) and `InImage` from `CodeAt`,
   `Placement`, and `RoLoaded` (without taking a symbol hypothesis directly),
   and `DynElf.run_sparse` lifts sparse chunk reads to whole-file reads. Connect
   the bound virtual address and code slice to the validated unit before
   combining them; dynamic relocation, GOT/PLT initialization, and symbol
   interposition remain outside these theorems and require a separate loader
   argument.
   [Loaded function specs](../../../Silmaril/X86/Link/FnSpec/Thms.lean) ·
   [ELF binding defs](../../../Silmaril/Elf/Link/ElfBind/Defs.lean) ·
   [ELF binding theorems](../../../Silmaril/Elf/Link/ElfBind/Thms.lean) ·
   [Sparse dynamic-ELF reader](../../../Silmaril/Elf/Link/Dyn/Elf/Thms.lean)

### First target artifact and remaining limits

A concrete first artifact can use one fixed-depth grammar with an observable
destructor, one non-LTO, `-fno-pic -no-pie` parser object, and two small static
ELFs linked with `--no-relax` placing the exact object at different addresses,
covering both successful and failed outer allocation. Compiling with PIC can
introduce unsupported relocations—for example, SQLite references to
`sqlite3CtypeMap` can emit `R_X86_64_REX_GOTPCRELX`, which requires separate
handling outside `Relocation.link`. The
[public LibMini example](../../../Silmaril/Machine/Link/Examples/LibMiniClient/Thms.lean)
demonstrates end-to-end validation through a loaded `FnSpec` (`len1_composed`).
A Lemon byte-to-machine representation lemma, a relocation-parametric parser
`TU.Sat` proof, and the two certified links remain future work. Because
inlining, LTO, and amalgamation can alter both the C API and object boundaries,
any contract must be established against the actual compiled artifact.

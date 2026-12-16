# From SQLite LLVM IR to Neel Krishnaswami’s typed SSA

**[Neel Krishnaswami](https://github.com/neel-krishnaswami)** developed the
[λ_iter calculus](../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean) in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).
This application uses his typed terms through [SimpleProfiles](sqlite-ssa-simple-profiles.md)
and [CallsABI](sqlite-ssa-calls.md). The LLVM forms, translation, certificates
and comparison proofs are new Silmaril work. They make no corrections to
Krishnaswami’s calculus.

## Coverage

Clang 19 emitted **1,592 function definitions** from the SQLite authors’
[3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
([copyright](https://sqlite.org/copyright.html)). For **19 selected complete
definitions** Lean checks the LLVM spelling and proves a rewrite to a simple
profile under explicit guards. **All 19** have typed λ_iter translations.
`Views.catalog_translated` checks this in both pointer views.
**18** use the unextended shared profiles. `Examples.catalog_coverage`
identifies the one body requiring the local i32 bitwise AND operation.

All 19 names occur among the 1,620 sized text symbols of the pinned GCC
library. **Two** have first-return comparisons with the mapped GCC image here.
The Clang IR is a separate compilation of the same source. GCC did not consume
it. No conclusion about the other functions follows from a symbol match.

| [C definition in the pinned amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c) | GCC virtual address | LLVM observation and shared profile |
| --- | --- | --- |
| [sqlite3_libversion_number](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L188462) | `0x13820` | Return i32 3054001, `versionBody` |
| [sqlite3_str_length](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L34112) | `0x10060` | Null gives zero. Otherwise load `nChar` at byte 24 with `align 8`. The join selects the value by predecessor, `lengthBody` |
| [memjrnlFileSize](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L110099) | `0x120b0` | Load i64 at byte 24, store it through the second argument, return i32 zero, `fileSizeBody` |
| [pthreadMutexEnter](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244) | `0x15590` | Tail call to `pthread_mutex_lock`, discard i32, return void, `enterBody` |
| [sqlite3MemRoundup](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L28499) | `0xff10` | Signed no-wrap add of 7, mask with −8, range check, `Views.roundupBody` |

The [catalog](../../../Silmaril/SSA/SQLite/LLVMLifting/Examples/Defs.lean)
also gives addresses, sizes and full Clang definitions for seven more
constants, four unguarded i32 reads, two outparam stores and the unlock wrapper.
The clear operations use argument two of `nolockCheckReservedLock` and argument
four of `memdbAccess`. Arguments keep their prototype order and type, including
unused ones.

## Using the certificates

Import [`Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms`](../../../Silmaril/SSA/SQLite/LLVMLifting/Examples/Thms.lean).
Names below are relative to `Silmaril.SSA.SQLite.LLVMLifting`.

1. A [`Fixture`](../../../Silmaril/SSA/SQLite/LLVMLifting/Text/Defs.lean)
   contains the literal Clang definition, name, proposed form and a kernel
   proof of exact equality with `Body.render`. This fixes register uses,
   branch destinations, phi labels, flags, alignment and metadata IDs.
2. [`Fixture.validate?`](../../../Silmaril/SSA/SQLite/LLVMLifting/Defs.lean)
   takes candidate text, the caller’s allowlist, input and output object
   spans, and typed arguments. `Fixture.validate_iff` states exactly when
   it produces a `Rewrite`. `Rewrite.correct` equates `Body.eval` and the
   interpretation of `Rewrite.tree` for every heap, grant list and handler.
   A certificate does not imply that the grants or the handler permit a return.
3. [`Body.compile?`](../../../Silmaril/SSA/SQLite/LLVMLifting/Iter/Defs.lean)
   constructs one acyclic typed `Program` for a function and allowlist.
   `Program.agrees` compares its tree on **all arguments**.
   [`Program.correct`](../../../Silmaril/SSA/SQLite/LLVMLifting/Iter/Thms.lean)
   compares its execution with LLVM on inputs satisfying `Body.Safe`.
   The nullable template compiles at offset 24 using the shared length term.

The [general rewrite](../../../Silmaril/SSA/SQLite/LLVMLifting/Thms.lean)
is `Body.lower_correct`. Theorems `Examples.version_tree`, `length_tree`,
`fileSize_tree` and `enter_tree` identify the four shared λ_iter terms
before assigning meanings to their effects. Corresponding `*_eval` rules
expose their observations. This gives C and MLIR translations a common
comparison target. The [C2 comparisons](../../../Silmaril/Compiler/C/CLifting/LLVM.lean)
cover eight constant queries, length, file size and the open mutex wrapper.
No correctness claim about a C compiler follows.

## Body types and checked void pointers

For a new client, import [`LLVMLifting.Views.Translation`](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Translation.lean).
The following names are relative to `LLVMLifting.Views`.

1. Start from [`required f`](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Defs.lean)
   or supply a [CallsABI dialect](sqlite-ssa-call-views.md) with additional
   sorts, fields or callees. `check? f text dialect` returns a `Binding`
   only for an exact catalog match with the original prototype, required
   field layouts and every sort in `locals f`. `registers f` lists the
   numbered instruction results. `Binding.register_projection` identifies
   their sort projection with the one used by `Dialect.voidTerm`.
2. Select `.typed` or `.voidPtr`. `Binding.translate?` gives a typed
   target once per body and view. `interface` preserves the ordered
   machine prototype, ABI and call table. `projectArgs` maps the arguments
   forward without merging parameters. The void view still needs the
   original dialect. Distinct legal prototypes can become identical.
3. [`Binding.validate?`](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Access.lean)
   takes the view, arguments, live `PtrContext` and source and destination
   packets. The packets carry the original `PtrSpec` and allocation
   identity separately from the ABI bits. The checker binds each used
   argument to its packet, calls `reconstruct?`, checks all required
   member views and recovers the LLVM spans from the same live blocks.
   It also checks `Body.Safe`. Ignored arguments need no object evidence.
4. [`Binding.validate_project` and `Invocation.same`](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Thms.lean)
   preserve acceptance and observations under projection for the same
   snapshot. `Invocation.translated` proves the rewrite to the chosen
   λ_iter translation. Byte grants and the handler domain still apply.

For example, in `sqlite3_str_length`, `%2` is a local `i1`, `%4`
is the `u32*` view of `nChar`, and `%5` and `%7` are `i32`.
The GEP also mentions `i8` and `i64`. The void view changes `%4`
to `void*` and retains the null branch and the original read obligation.
`space_zero` covers every access. `Access.original` and
`Access.member_fits` preserve the packet and identify the common live
allocation of the root and projected member. A file handle requires
evidence for the `MemJournal` view, its embedded `FilePoint` and the
`sqlite3_int64` field. The output prototype spells its type
`sqlite_int64*`. The two addresses may alias. An opaque `sqlite3_pcache`
handle needs a live `PCache1`. The hidden index data follows the
96-byte public header. Both mutex wrappers require a readable and
writable `pthread_mutex_t` at member zero before invoking the handler.

[`Views.Profiles`](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Profiles.lean)
compares LLVM directly to four [nominal SSA programs](../../../Silmaril/SSA/SimpleProfiles/Nominal/SQLite.lean).
`version_profile`, `length_profile`, `file_profile` and `enter_profile`
use the shared scalar result, checked memory interpreter or open helper
relation. `SharedObjects` requires the same live blocks and consistent
origins with sufficient capacities for the listed tag/address pairs.
From that agreement and validated packets the proofs derive LLVM
alignment and SSA liveness. `SimpleProfiles.Nominal.viaVoid_eq` proves
identical target syntax after either lowering of these nominal terms.
For the other 15 the target uses scalar ABI sorts after admission.

The common scalar operations omit AND. `roundupBody` binds an integer
sum and uses one typed request for the mask. Its syntactic effect index
is `.imp`. `and32Impl` is fixed and `roundup_tree` shows that expansion
always produces the pure result, with no calls or memory effects.
`Binding.compile?` reports the coverage of the shared compiler alone.

The [view regressions](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Checks.lean)
check a sample invocation of every fixture in both views. Restrictive
snapshots exercise missing locals, legal but incorrect layouts, a
mistyped helper with identical void projection, stale or mismatched
pointer metadata, denied permissions, aliasing and signed overflow.
These snapshots are synthetic. LLVM and machine addresses alone cannot
establish effective types, freshness or permissions.

## Prototype checks and MLIR comparisons

Import [`Silmaril.SSA.SQLite.LLVMLifting.Tagged.Thms`](../../../Silmaril/SSA/SQLite/LLVMLifting/Tagged/Thms.lean).
LLVM 19 represents each pointer here with the same opaque `ptr` spelling.
[`Tagged.required`](../../../Silmaril/SSA/SQLite/LLVMLifting/Tagged/Defs.lean)
records the C declaration, extra allowed views and foreign callees of each
catalog entry. These are separately supplied annotations. The C
[layout check](../../../scripts/sqlite-llvm-lifting/layout.c) tests the
compatibility of all 19 function prototypes, both external prototypes,
and the relevant field offsets, sizes and alignments with Clang.
Typedef spelling and the mapping to Lean tags are reviewed annotations.

Use `Tagged.check? fixture text body` with a
[`CallsABI.Nominal.Body`](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Defs.lean).
It checks the function name and form against the catalog, exact LLVM text,
body well-formedness, exact caller prototype and ABI, required views and
nominal callees. Extra well-formed sorts and distinct callees are allowed.
`Binding.signature` and `Binding.permitted` prove that erasure supplies
the scalar prototype and permissions. `Binding.rewrite?` takes nominal
arguments and checks the per-input guards. `Binding.compile?` yields the
existing typed scalar-ABI target. `catalog_checked` and `catalog_compilation`
check all 19 interfaces and identify the sole gap in the common compiler.
This earlier interface checks prototypes and selected views. Use
`Views.check?` above to check the instruction-local sorts and layouts too.

- `length_of_live` derives the offset-24 guard from a live 32-byte
  `sqlite3_str` with eight-byte alignment. `ready_of_within` generalizes the argument
  to aligned, contained accesses in a live allocation.
- `fileSize_of_live` uses the 80-byte `MemJournal` behind a
  `sqlite3_file` handle and an eight-byte `sqlite_int64` output.
  The two locations may share an allocation.
- `enter_of_live` uses the checked `sqlite3_mutex` layout to project
  member zero as a `pthread_mutex_t`. `mutex_effects` preserves the
  nominal handler’s entire finite observation for either wrapper.

These rules take the live allocation table and object interpretations as
inputs. A matching pointer tag alone cannot prove a cast valid, authorize
a dereference or establish a lock invariant. The [negative tests](../../../Silmaril/SSA/SQLite/LLVMLifting/Tagged/Checks.lean)
include well-formed interfaces that have identical ABI erasures but use
the wrong pointee type.

[`Tagged.MLIR`](../../../Silmaril/SSA/SQLite/LLVMLifting/Tagged/MLIR.lean)
compares the four functions directly with the
[native SQLite MLIR programs](../../../Silmaril/SSA/MLIR/SQLite/Thms.lean).
`length_mlir` uses at least three blocks of fuel and `fileSize_mlir` at
least one. A denied access remains denied. A successful LLVM return packs
the same bits and heap into a completed MLIR result. `version_mlir`
compares the closed scalar results. `enter_mlir` compares one block and
the entire finite trace and post-state for the same handler.

## Defined executions

The semantic reference is the [LLVM 19 language reference](https://releases.llvm.org/19.1.0/docs/LangRef.html).
The supported forms use little-endian x86-64, SysV LP64 and ordinary
address-space-zero pointers.

- Arguments are concrete typed bits. The interpreter excludes undef, poison
  inputs and uninitialized bytes. It reuses the [native LLVM scalar block and
  add evaluator](../../../Silmaril/SSA/MLIR/LLVM/Defs.lean).
  `add_defined_iff` specifies the signed and unsigned overflow checks.
  Failed flags produce poison, represented by absence of defined bits.
  `roundup_eq` proves the mask satisfies the unsigned range [0, 0xfffffff9).
  The signed guard is essential at 0x7ffffff9.
- The caller identifies live objects with correct pointer provenance.
  `Inbounds` requires a nonnegative signed i64 byte displacement, a base in
  the object and a nonwrapping result at most one past its end.
  `gep_address` relates the modular pointer calculation to a natural-number
  index. `load_eq` removes the GEP only when the complete access fits and
  its address satisfies the declared alignment. A null branch skips the
  GEP and load entirely.
- Grants authorize initialized reads and writable accessible bytes. The
  client must justify type-based alias metadata, object lifetimes and the
  absence of data races. The model is sequential and nonvolatile. Both
  pointers use the same heap. Copying reads the initial bytes before writing.
  No disjointness assumption or reordering is needed. A denied access has
  no successful observation. The model does not enumerate LLVM UB behaviors.
- The two interprocedural forms are direct SysV foreign calls of type
  `ptr → i32`. `Examples.permittedCalls` independently assigns one permitted
  callee to each wrapper. The typed handler supplies the exact domain, reply,
  event sequence and post-state. Only finite, non-unwinding returns with
  defined replies are compared. No purity, guaranteed return, mutex ownership
  or PLT resolution is inferred. Other call kinds in CallsABI have no LLVM
  template here.

## Comparison with the GCC ELF

Import [`Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting.Thms`](../../../Silmaril/Elf/Corpus/SqliteNativeCompilers/LLVMLifting/Thms.lean).
Both rules require a valid ELF placement, the read-only mapping `RoLoaded`
and an entry RIP equal to the load bias plus the indicated symbol address.

- `length_image` and `length_image_of_firstReturn` use the [certified
  eleven-byte body and dynamic symbol 288](../../../Silmaril/Elf/Corpus/SqliteNativeCompilers/GccStrLengthFile/CFG/Thms.lean).
  Supply a readable return slot. For nonzero RDI,
  [`SharedLength`](../../../Silmaril/Machine/SQLite/LLVMLifting/Defs.lean)
  requires a valid aligned field, a read grant and equality of four **input
  bytes** between the machine memory and SSA heap. The proof derives the
  x86 read and shows RAX equals the zero-extended LLVM result. Both memories
  are unchanged. Null requires no field premise.
- `version_symbol`, `version_code_at` and `version_image` identify dynamic
  symbol 311, check its six code bytes and use a System V ABI entry.
  At the first return RAX is 3054001, its low 32 bits equal the LLVM result,
  the ABI return condition holds and memory is unchanged.

The GCC mutex entry jumps to the PLT at `0xfae0`. Relating that transfer
to the LLVM helper additionally requires a binding and matching callee
semantics. The file-level comparisons above cover only length and version.

## Replay and trust boundary

The [GCC receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) records
GCC 14.2.0-19 and binutils 2.44. Replay requires Debian trixie on x86-64,
Clang and LLVM 19.1.7-3+b1, binutils, Python 3 and the repository’s Lean
toolchain. The [replay script](../../../scripts/sqlite-llvm-lifting/replay.py)
uses the receipt’s `-O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC`
and `SOURCE_DATE_EPOCH=1762128000`, with `-S -emit-llvm` for Clang.
It checks both ELF paths, verifies the complete LLVM module with `opt-19`
and compares the generated fixture file byte for byte.

| Input or output | SHA-256 |
| --- | --- |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `libsqlite3.so`, corpus and staged default O2 unstripped | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| Complete Clang `sqlite3.ll` | `c2ff2244b8ad874bc5ecf909446706aee234fac349986c6f7a48691582708029` |

```sh
python3 scripts/sqlite-llvm-lifting/replay.py
lake build --wfail +Silmaril.SSA.SQLite.LLVMLifting.Examples.Checks \
  +Silmaril.SSA.SQLite.LLVMLifting.Tagged.Checks \
  +Silmaril.SSA.SQLite.LLVMLifting.Tagged.MLIR \
  +Silmaril.SSA.SQLite.LLVMLifting.Views.Checks \
  +Silmaril.SSA.SQLite.LLVMLifting.Views.Profiles \
  +Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting.Thms
lake env lean -DwarningAsError=true scripts/sqlite-llvm-lifting/Audit.lean
```

The hashes, compiler invocation and extraction of function extents are
external checks. The full module hash pins the data layout, attributes,
callee declarations and metadata referenced by number. The kernel checks
equality with the selected texts and theorems about their restricted
interpretation. It does not parse arbitrary LLVM or prove the interpretation
adequate for the whole language. [Regressions](../../../Silmaril/SSA/SQLite/LLVMLifting/Examples/Checks.lean)
exercise changed text, overflow, invalid addresses, missing grants, aliasing,
mistyped calls and a handler with mandatory state changes and events.

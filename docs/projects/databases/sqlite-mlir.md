# SQLite translation validation with MLIR and Neel Krishnaswami’s SSA

**[Neel Krishnaswami](https://github.com/neel-krishnaswami)** authored
[the intrinsic λ_iter calculus and metatheory in *ssa-v2*](https://github.com/neel-krishnaswami/ssa-v2/tree/80df7eaef18731316a51ccf036a32b6eb662b033).
See the [source and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).
These dialects, rewrites and comparisons are new Silmaril work. They make
no changes to the upstream calculus. The examples come from the SQLite
authors’ [3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
under [SQLite’s public-domain dedication](https://sqlite.org/copyright.html).

## Scope of the machine proofs

Of 1,620 defined, positive-size function symbols in the pinned ELF’s
`.symtab`, three have return proofs here. A fourth has a proof up to a
foreign transfer. The four complete symbol extents total 32 bytes and
12 decoded instructions. No result about the other symbols follows.

| Amalgamation definition | ELF address, size | MLIR observation | Machine theorem |
|---|---|---|---|
| [sqlite3_libversion_number](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L188462) | `0x13820`, 6 B | Return i32 3054001 | `version_return` |
| [sqlite3_str_length](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L34112) | `0x10060`, 11 B | Zero on null, otherwise read i32 at +24 | `length_return` |
| [memjrnlFileSize](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L110099) | `0x120b0`, 10 B | Read i64 at +24, store it through the second argument, return zero | `size_return` |
| [pthreadMutexEnter](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244) | `0x15590`, 5 B | Call `pthread_mutex_lock` and discard the i32 status | `mutex_at_plt` |

The [machine theorems](../../../Silmaril/Machine/MachineIR/MLIRSQLite/Thms.lean)
are in `Silmaril.Machine.MachineIR.MLIRSQLite`. They require a fetchable
code image. The length proof reuses the [Open first-return proof](../../../Silmaril/Machine/Region/X86/SqliteStrLength/Thms.lean).
Version and size use validated [MachineIR](../../../tools/sqlite-machine-ir/README.md)
rows, including its flag-preserving XOR rewrite, and respectively two
and four independent `Str9FsXN.step` retirements through RET. They
establish the saved RIP, RSP increment, return bits and memory effect.
The first three require a readable saved return address.

The [ELF theorems](../../../Silmaril/Elf/Corpus/SqliteMLIR/Thms.lean)
reuse the public query certificates. `size_symbol` and `mutex_symbol`
check the local names, addresses, exact extents and instruction bytes
at symbol table indices 91 and 166. `Silmaril.Elf.Corpus.SqliteMLIR.loaded`
supplies all four instruction images at any valid placement of the
read-only segments. The caller still supplies the entry PC, data and stack.

`read_word` derives the x86 word from equality of the input bytes and
the shared profile’s grant. `Readable` checks bounds without wrapping.
`OutputSafe` requires write permission and separation from the code and
return slot. It permits overlap with the input. The copy theorem gives
the final abstract heap and the exact native store with its frame.
The wrapper’s single fetched instruction jumps to `bias + 0xfae0`
with RDI and stack unchanged. The
[lock import proofs](../../../Silmaril/Elf/Corpus/SqliteMLIR/Lock/Thms.lean)
check one additional six-byte instruction in the PLT, outside the four
symbol extents. `Lock.readsImport` reads relocation 171 in `DT_JMPREL`
and its strong reference to `pthread_mutex_lock@GLIBC_2.2.5`.
`Lock.matchesCall` checks the name against the permitted ABI site.
`Lock.transfer` proves that two fetched jumps reach the word read at
`bias + 0x10f558` and change only RIP. That word may point to a lazy
resolver or an interposed provider. Dynamic symbol resolution, the
pthread implementation, synchronization and eventual return remain external.

## Combined C and machine results

Import [`Silmaril.Compiler.C.MLIRSQLite.Thms`](../../../Silmaril/Compiler/C/MLIRSQLite/Thms.lean).
Its [observations](../../../Silmaril/Compiler/C/MLIRSQLite/Defs.lean)
relate the [C2 programs](sqlite-c-lifting.md), the checked Clang LLVM
forms, native MLIR, intrinsic SSA and the fetched GCC instructions.
Clang and GCC compiled the same source independently.

| Theorem in `Silmaril.Compiler.C.MLIRSQLite` | C2 fuel | Result and conditions |
|---|---|---|
| `version` | ≥6 | EAX is 3054001. C returns its signed interpretation. No data access. |
| `length` | ≥10 | The same i32 determines the signed C return and zero-extended RAX. Only a non-null RDI needs `SharedLength` and `SameField` byte agreement. |
| `size` | ≥15 | One i64 snapshot determines the C store, profile heap and x86 store. Requires `CopyReady`, both LLVM `Ready` checks, `Readable` and `OutputSafe`. |
| `enter` | ≥14 for closed C2 | RDI represents a live, aligned mutex. Closed C2 reports an unsupported external. The open C call, LLVM, MLIR and SSA agree on every finite trace and final world admitted for its typed first member. |

In the first three theorems, code and a saved return slot suffice for
instruction and stack access. In the fourth, the machine reaches the
PLT with its stack untouched. `Lock.transfer` optionally extends that
execution to the currently installed slot address. Neither theorem assumes
a successful lock or a zero status.

`queries` also compares all eight constant C queries with LLVM, ordered
MLIR and intrinsic SSA. Together with the getter, copy and wrapper this
gives **11 source comparisons**. The seven additional queries add no
machine proofs here. The C preprocessing, declaration selection and
Cerberus frontend are trusted. The kernel checks the resulting typed
programs. C2's byte memory and signed conversions describe the selected
profile, with no claim of ISO C validity for arbitrary pointer casts.

## Dialect and rewrites

Import [`Silmaril.SSA.MLIR.SQLite.Thms`](../../../Silmaril/SSA/MLIR/SQLite/Thms.lean).
Names here are relative to `Silmaril.MLIR.SQLite`.

[Body](../../../Silmaril/SSA/MLIR/SQLite/Defs.lean) uses existing typed
MLIR operands, arithmetic and [ordered CF](../../../Silmaril/SSA/MLIR/CF/Ordered/Defs.lean).
It interprets effects in the [shared SSA profiles](sqlite-ssa-simple-profiles.md).

- `scalar` has no effects. `Pure.check_sound` validates a replacement
  for a closed MLIR LLVM block after whole-body admission and translation
  to total arithmetic. `Pure.check_ssa` transports the rewrite to native
  LambdaSSA. Unsupported operations, flags, undef and poison are refused.
- `memory` gives a common little-endian heap with grants for contiguous
  buffers, pointed fields and output slots. `field_run` eliminates a CF
  diamond and its join. `copyOut_run` preserves read-before-write.
  `forward?` returns a replacement MLIR body with a proof for every value
  and heap at the checked addresses and grants. It requires exact window
  equality and read permission. Partial overlap cannot justify forwarding.
- `wrappers calls` uses the function’s [allowlist and ABI](sqlite-ssa-calls.md)
  for local, foreign, Linux syscall and resolved indirect sites. CF slots
  carry bits. The scalar declaration retains the pointer sort and prototype.
  `discard_calls` hides only the reply and preserves the handler’s
  precondition, ordered events and final world.

At a [nominal call site](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Thms.lean),
`Nominal.request_iff` characterizes the checks on the caller, callee,
scope and ordered operand indices. `Request.emit_calls` preserves the
call under any continuation on the erased reply. `Request.calls` handles
a discarded reply. The client must justify the scope tags and recheck
subsequent sites. `lock_operands` rejects the parent `sqlite3_mutex`
slot in place of its `pthread_mutex_t` member. `lock_projection` uses
the [shared layout](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Examples.lean)
and a live, aligned allocation to justify the member at the same address.

For a scope containing MLIR branch predicates, use
[Nominal.Locals](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Locals/Thms.lean)
with the [shared local dialect](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Views/Defs.lean).
`emit_iff` checks the body and layouts, allowed sorts including `allowI1`,
slot widths and selected operand tags. By-value records have no scalar
slot. Pointers to records do. `emit_tree` gives the request and every
reply continuation. `emit_request` embeds the atom-only API above.

Use `emit?` in the typed view first. `emit_project` proves that projecting
data pointers to `void*` produces the same lowered block. The original
callee and function-pointer prototypes survive. A projected check alone
cannot validate source tags. `lock_views` exhibits this failure in a
synthetic scope containing an i1 and both pointer slots. To replay it,
run `lake build --wfail +Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Thms`.
For `Dialect.voidTerm`, `void_call` and the SysV and Linux packet
comparisons, see the [shared view proofs](sqlite-ssa-call-views.md).
To recover a typed data pointer, `reconstruct?` needs the original
`PtrSpec` and a live `PtrContext`. Slot width cannot supply this evidence.

`specialize_run` uses [blockwise CF validation](../../../Silmaril/SSA/MLIRSSA/CF/Thms.lean)
to resolve a pure entry branch at one fixed input, at every fuel.
`version_ssa`, `strLength_ssa`, `fileSize_ssa` and `mutexEnter_ssa`
connect the examples to the four intrinsic λ_iter terms. The effectful
comparisons equate request trees before interpreting effects. One fuel
unit executes one block. An exhausted budget returns `none` inside
the tree and retains earlier requests. The memory interpreter can
separately reject an access. Calls describe finite returns only.

The model assumes defined scalar and pointer bits, live objects, valid
provenance and sequential, initialized, nonvolatile memory. The machine
observations alone cannot establish C effective types, TBAA, freedom from
races or LLVM’s inbounds and alignment promises. Both imported field loads
require 8-byte alignment, including the i32 length read. The null arm
needs no accessible field. The helper example uses the release-build
mutex layout with the native lock at offset zero.

## Whole functions in typed and void-pointer views

Import [Nominal.Functions.Execution](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/Execution.lean).
The [four functions](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/SQLite.lean)
reuse the [nominal SSA schemas](../../../Silmaril/SSA/SimpleProfiles/Nominal/SQLite.lean).
The names below are relative to `Silmaril.MLIR.SQLite.Nominal.Functions`.

| Function | Values and objects beyond the entry prototype | Intrinsic SSA comparison |
|---|---|---|
| `version` | Only the i32 constant | `version_tree` |
| `length` | i1 null test, i32 join argument, guarded `sqlite3_str.nChar` | `length_tree` |
| `size` | Checked `MemJournal` view, embedded `FilePoint`, i64 snapshot | `size_tree` |
| `enter` | Projected `pthread_mutex_t*` and unused i32 status | `enter_tree` |

The [function type](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/Defs.lean)
requires a well-formed schema, a predicate policy and a checked block
for the entry and every label. `ScopeOK` checks allowed local sorts and
widths. `bodyOK` checks arithmetic operands, cell and callee operands,
new bindings and yields. `termOK` checks both edges and the return.
Records use the original checked layouts. Pointer fields may have
forward or recursive pointees. A record by value has no scalar slot.
Integer arithmetic cannot introduce a pointer. A raw address cannot
establish object identity.

[The typing proofs](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/Thms.lean)
include `bindings_allowed` for every newly bound value, used or unused.
`Function.voidPtr` projects all data-pointer annotations and proves the
new typing obligations. It keeps the original operation and layout
metadata, the code-pointer prototypes, the ABI and the call allowlist.
`Function.run_project` preserves the full request tree at every fuel.
The corresponding SSA lowering is
[`viaVoid_eq`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Thms.lean).

- `Function.specialize` resolves a pure entry branch at a fixed input.
  `specialize_run` proves equality at that input and every fuel.
  `specialize_project` proves that the two transformations commute.
- [`forwardCell?`](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/Forward.lean)
  eliminates an immediate reload through the same operand and cell.
  It checks the whole read grant, preserves typing in either view and
  proves equal results for every heap and fixed object table. The store
  still checks liveness and write permission.

**Check the typed body first.** The [regressions](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/Checks.lean)
show that a void-only checker can miss a skipped mutex projection or
an edge carrying the wrong pointer. They also reject a hidden i64,
a disallowed predicate, pointer masking, a partial read grant and
invalid provenance, alignment, address space, access or nullability.

### Using the original pointer metadata

[`LLVM.sources_fit`](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/LLVM.lean)
and [`Silmaril.Compiler.C.MLIRSQLite.Packets.sources_fit`](../../../Silmaril/Compiler/C/MLIRSQLite/Packets/Thms.lean)
check the four MLIR schemas against the LLVM and C body tables.
`SourceFits.bindings` places each intermediate MLIR result in the
corresponding source table. LLVM retains extra GEP and field-pointer
sorts. C retains the forward `sqlite3_io_methods*` and the function
designator. For the journal, the C and LLVM entry takes `sqlite3_file*`.
The MLIR and SSA bodies start after the downcast to `MemJournal*`.
Their projected prototypes agree. The downcast requires separate evidence.

`lengthVoid`, `Packets.sizeVoid` and `Packets.enterVoid` use the
[shared packet checks](sqlite-c-lifting-views.md). An erased pointer
retains its bits, allocation and offset, and original descriptor.
The context checks effective type, address space, alignment, extent,
nullability and required permissions against the expected descriptor.
The file and journal, and the mutex and lock, each require two valid
views at the same location. A null getter still checks its descriptor.
Access to bytes also requires grants. These examples use address space
zero and a unique live origin for each tag and address in a snapshot.

`length_packet`, `Packets.size_packet` and `Packets.enter_packet`
preserve rejection as well as success. Apply `Packets.length_return`
and `Packets.size_return` to the packet equalities in
[the fetched C2 and LLVM comparisons](../../../Silmaril/Compiler/C/CLifting/Views/Machine.lean).
Rewrite `enterPacket` by `← Packets.enter_packet` in `enter_fetched`.
The transfer and the finite call relation are separate conclusions.
The [LLVM comparisons](../../../Silmaril/SSA/MLIR/SQLite/Nominal/Functions/LLVM.lean)
also use LLVM's own packet checks. The object tables must agree at
the relevant tags and addresses. Registers and plain MLIR slots supply
only bits. They cannot certify the external context.

## From the checked LLVM forms

[ImportLLVM](../../../Silmaril/SSA/MLIR/SQLite/ImportLLVM/Thms.lean)
lowers the [Clang catalog](sqlite-llvm-lifting.md) to ordered CF.
`catalog_coverage` checks that **19 of 19** fixtures translate with the
caller-specific allowlists. Clang emitted **1,592** function definitions.
The templates cover constants, rounding, direct and nullable field reads,
out-parameter clears and copies, and discarded calls.

- `translate_tree` equates the ordered run with the erased request tree,
  with three or more blocks of fuel. `translate_program` also compares
  the intrinsic SSA tree for any successful compilation. **18** catalog
  bodies compile in the shared scalar, memory and call signatures.
- The [extended SSA translation](../../../Silmaril/SSA/SQLite/LLVMLifting/Views/Translation.lean)
  supplies a deterministic bitwise AND for `sqlite3MemRoundup`.
  `catalog_translated` checks **19 of 19** in each view.
  `Nominal.Functions.LLVM.translated_tree` compares the translation
  with the ordered MLIR tree. `invocation_project` equates observations
  from typed and void-pointer invocations checked against the same
  original LLVM table and pointer evidence. Four of the 19 also have
  the whole-function nominal MLIR certificates described above.
- `translate_correct` requires the LLVM body's invocation-specific
  `Safe` proof. `checked` consumes the certificate from
  `Fixture.validate?`, which also checks the text and call environment.
  These theorems preserve memory rejection and finite call effects.
  `roundup_needs_guard` exhibits a signed overflow on which unchecked
  erasure would produce a defined result despite LLVM poison.

## Reproduce

The [receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) specifies
GCC 14.2.0-19, binutils 2.44 and the ELF64 little-endian SysV LP64 build.
Rebuilding with its shared-library commands reproduced the pinned SHA-256.

| File | SHA-256 |
|---|---|
| `libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |

```sh
make check CHECK_TARGETS='+Silmaril.SSA.MLIR.SQLite.Tests +Silmaril.Compiler.C.MLIRSQLite.Thms +Silmaril.Elf.Corpus.SqliteMLIR.Lock.Thms'
lake build --wfail +Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Checks \
  +Silmaril.SSA.MLIR.SQLite.Nominal.Functions.LLVM +Silmaril.Compiler.C.MLIRSQLite.Packets.Thms
SOURCE_DATE_EPOCH=1762128000 python3 scripts/sqlite-c-lifting/replay.py --rebuild
python3 scripts/sqlite-llvm-lifting/replay.py
```

To inspect the four functions with Debian LLVM/MLIR 19.1.7, run from
a scratch directory containing the pinned `sqlite3.c`.

```sh
SOURCE_DATE_EPOCH=1762128000 clang-19 -O2 -g0 -ffile-prefix-map=/build/sqlite=. \
  -DSQLITE_THREADSAFE=1 -MMD -fPIC -S -emit-llvm sqlite3.c -o sqlite3.ll
llvm-extract-19 -S sqlite3.ll --func=sqlite3_str_length --func=sqlite3_libversion_number \
  --func=memjrnlFileSize --func=pthreadMutexEnter -o selected.ll
mlir-translate-19 --import-llvm selected.ll -o selected.mlir
mlir-opt-19 selected.mlir -o /dev/null
```

MLIR 19 prints the data-layout entries in varying order. To compare
the extracted modules across invocations, sort the 16 entries by
their bytes and hash the result. This keeps each layout value and
every byte outside that list. The snippet expects this specific MLIR
printer and module header.

```sh
python3 -I - selected.mlir <<'PYTHON'
import hashlib
import pathlib
import sys

for name in sys.argv[1:]:
    raw = pathlib.Path(name).read_bytes()
    begin = b"module attributes {dlti.dl_spec = #dlti.dl_spec<"
    end = b">} {\n"
    head, layout = raw.split(begin)
    spec, tail = layout.split(end, 1)
    tag = b"#dlti.dl_entry<"
    assert spec.startswith(tag)
    entries = spec[len(tag):].split(b", " + tag)
    assert len(entries) == 16 and all(e.endswith(b">") for e in entries)
    ordered = tag + (b", " + tag).join(sorted(entries))
    print(hashlib.sha256(head + begin + ordered + end + tail).hexdigest(), name)
PYTHON
```

Repeating the extraction with a `--func` for each of the 19
[catalog definitions](../../../Silmaril/SSA/SQLite/LLVMLifting/Examples/Defs.lean)
also passed `mlir-opt-19`. The hashes with sorted layout entries were
stable over 20 imports of each extraction.

| Extracted definitions | SHA-256 with sorted layout entries |
|---|---|
| Four machine examples | `bb022fc2a496c18d1a6d7c7e824f13ca503f9f010b41272e5e953b4bcee287f9` |
| All 19 fixtures | `1a8f0aeb3d0b534f0935b151326a9181df2887ea75bd20eb0bccd61c4a0014f0` |

The importer warned about layout tokens `m:e` and `n8:16:32:64`.
Importing the complete module failed at `llvm.load.relative.i64`.
This external inspection checks the printed forms. The Lean translation
starts from the checked LLVM templates and constructs native MLIR terms.
It makes no claim about the external MLIR parser or arbitrary LLVM text.

[Tests](../../../Silmaril/SSA/MLIR/SQLite/Tests.lean) distinguish exhaustion
from rejection, a guarded read from speculation, partial from exact
aliasing, and a void wrapper from dropping its call. The headers check
an altered return constant, a dead poison binding and a wrong displacement.

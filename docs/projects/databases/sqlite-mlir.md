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

`read_word` derives the x86 word from equality of the input bytes and
the shared profile’s grant. `Readable` checks bounds without wrapping.
`OutputSafe` requires write permission and separation from the code and
return slot. It permits overlap with the input. The copy theorem gives
the final abstract heap and the exact native store with its frame.
The wrapper’s single fetched instruction jumps to `bias + 0xfae0`
with RDI and stack unchanged. Dynamic symbol resolution, the pthread
implementation, synchronization and eventual return remain external.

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
  carry bits. The declaration retains the pointer sort and prototype.
  `discard_calls` hides only the reply and preserves the handler’s
  precondition, ordered events and final world.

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

## Reproduce

The [receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) specifies
GCC 14.2.0-19, binutils 2.44 and the ELF64 little-endian SysV LP64 build.
Rebuilding with its shared-library commands reproduced the pinned SHA-256.

| File | SHA-256 |
|---|---|
| `libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |

```sh
make check CHECK_TARGETS='+Silmaril.SSA.MLIR.SQLite.Tests +Silmaril.Machine.MachineIR.MLIRSQLite.Thms'
```

[Tests](../../../Silmaril/SSA/MLIR/SQLite/Tests.lean) distinguish exhaustion
from rejection, a guarded read from speculation, partial from exact
aliasing, and a void wrapper from dropping its call. The headers check
an altered return constant, a dead poison binding and a wrong displacement.

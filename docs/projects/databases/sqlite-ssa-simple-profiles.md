# Simple SQLite functions in Neel Krishnaswami’s typed SSA

**[Neel Krishnaswami](https://github.com/neel-krishnaswami)** wrote
[the intrinsic λ_iter syntax and metatheory in *ssa-v2*](https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Iter/Syntax.lean).
See the [source and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).
Silmaril uses his `SSA.Sig`, `Ty`, `Var`, `Tm` and effect indices directly.
The dialects, interpreter, lifts and proofs on this page are new Silmaril work.
They make no corrections to the upstream calculus.
The examples come from the SQLite authors’ [3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip).
See [SQLite’s copyright statement](https://sqlite.org/copyright.html).

Import [`Silmaril.SSA.SimpleProfiles.Thms`](../../../Silmaril/SSA/SimpleProfiles/Thms.lean).
Names below are relative to `Silmaril.SSA.SimpleProfiles`.

## What is checked

[Four typed bodies](../../../Silmaril/SSA/SimpleProfiles/SQLite.lean) reduce to
[shared effect trees](../../../Silmaril/SSA/SimpleProfiles/Defs.lean).
The equalities hold for every bit-pattern input. The memory and call
interpreters separately determine whether a return is possible.

| Amalgamation definition | GCC ELF address and size | Optimized LLVM shape | SSA theorem |
| --- | --- | --- | --- |
| [sqlite3_libversion_number](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L188462) | `0x13820`, 6 B | Return i32 3054001 | `version_tree` |
| [sqlite3_str_length](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L34112) | `0x10060`, 11 B | Null test, branch, i32 read at +24, phi with zero | `length_tree` |
| [memjrnlFileSize](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L110099) | `0x120b0`, 10 B | i64 read at +24, store through second argument, return i32 zero | `fileSize_tree` |
| [pthreadMutexEnter](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244) | `0x15590`, 5 B | Tail call to `pthread_mutex_lock`, return void | `enter_tree` |

The ELF has 1,620 defined, nonzero-size `STT_FUNC` entries in `.symtab`.
These four cover 32 bytes and 12 instructions, including returns and the
tail jump to the PLT at `0xfae0`. The table records an inspection of three
representations. The proofs start from hand-written SSA terms. This topic
certifies no automatic translation from C, LLVM, MLIR or x86 and supplies
no whole-binary equivalence theorem.

## Constructing and interpreting a body

[`Body d ε s`](../../../Silmaril/SSA/SimpleProfiles/Syntax.lean) contains
a term of signature `d.ssa` and a proof of `acyclic`. The check excludes
iteration even in an untaken branch. `s` is the input and output prototype
from [CallsABI](sqlite-ssa-calls.md). `Body.tree` takes arguments in prototype
order. New let-bindings go at de Bruijn index zero. `denote` evaluates
operands left to right and evaluates only the chosen arm of a case.

| Dialect | Permitted requests | Observation |
| --- | --- | --- |
| `scalar` | None | `Tree.value` returns a total scalar or unit |
| `memory` | Fixed byte-offset loads and stores | `Tree.runMem` returns a value and final byte heap, or `none` |
| `wrappers env` | Only a `CallsABI.Site env` | `Tree.runCalls` relates initial state, ordered events, result and final state |

All three share literals, a pointer null test and
[MLIR signless modular arithmetic](../../../Silmaril/SSA/MLIR/Arith/Defs.lean).
`scalar_done` rules out requests. `fold_binary` and `add_zero` rewrite
actual typed terms. The latter uses an SSA variable whose producer has
already run.

## Memory and aliasing

Build `Grants` once per invocation, using absolute, half-open read and
write spans. A grant can describe an entire contiguous buffer, a field
or a single out-parameter. `allowed_buffer` gives the exact bounds check.
A null base, a wrapping address or an access crossing the end of every
grant is rejected. All pointers use one heap. The raw `load` and `store`
use [Silmaril’s little-endian byte codec](../../../Silmaril/Prelude/Bytes/Digits/Thms.lean).
Use `runMem` to enforce permissions.

The [memory rules](../../../Silmaril/SSA/SimpleProfiles/Memory.lean) give
the following guarantees.

- `runMem_frame` preserves every byte outside the write grants.
  `runMem_reads` makes success and the result depend only on the read
  grants. `runMem_agree` also preserves agreement on initially equal bytes.
- `forward?` returns a replacement and a proof for every initial heap
  when the effective addresses are equal, the types match and the read is
  authorized. The store remains checked. `forward_let` performs the same
  rewrite under typed lets with an arbitrary continuation.
- `hoist?` moves a load across a store only for disjoint byte windows.
  `swapWrites` uses the same separation condition. Distinct base addresses
  alone do not suffice. The [tests](../../../Silmaril/SSA/SimpleProfiles/Tests.lean)
  exhibit a one-byte overlap that changes the returned value.
- `length_null` needs no permission. `length_nonnull` reads
  [`sqlite3_str.nChar`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L21414).
  `fileSize_run` and `fileSize_readback` copy the old
  [`MemJournal.endpoint.iOffset`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L109857)
  even under partial overlap. `fileSize_alias` proves the entire heap
  unchanged for an authorized copy onto the same field.

This observation hides transient writes, access order and fault details.
No accesses are volatile, atomic or concurrent. The byte model permits
misaligned overlap. A C adapter must establish live objects, layout,
initialization, effective types, valid pointer provenance and legal aliasing.
It must justify the unsigned-to-signed `nChar` conversion or bound the
value by `INT_MAX`. An LLVM adapter must discharge `noundef`, `inbounds`,
alignment (8 here), applicable alias metadata and any overflow flags.
Operands must be defined and free of poison. An x86 adapter must connect
the heap to mapped pages and account for the ABI, flags and stack. Two
rejections give no evidence of a defined return.

## Calls

The caller’s allowlist fixes the target, ABI and prototype of each local,
foreign, syscall or indirect site. Wrappers have no primitive heap
operations of their own. Their handlers can still modify memory or other
world state. The [call rules](../../../Silmaril/SSA/SimpleProfiles/Calls.lean)
preserve these transitive effects.

- `runCalls_bind` threads the post-state and concatenates traces.
  `runCalls_frames` bounds final changes by the union of the admitted
  handlers’ footprints. `runCalls_events` bounds events by the handlers’
  event sets. Both require bounds on the **complete** helper executions.
- `runCalls_expand` replaces helpers with trees over another allowlist
  given per-site equality of returning relations. `runCalls_inline`
  specializes to a checked deterministic summary. `runCalls_returns`
  supplies a return witness when every admitted call has one.
- `enter_calls` identifies the native CallsABI interpretation.
  `enter_effects` hides only the helper’s integer status. The input is
  the address of the [first mutex field](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31022).
  Binding the PLT to the intended provider, proving the mutex is live
  and initialized, and justifying lock ownership remain external obligations.

Only finite returning traces are modeled. No fairness, termination,
blocking, deadlock or pthread implementation theorem is assumed.

## Reproduction

The [ELF receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) records
GCC 14.2.0-19 and binutils 2.44 on little-endian x86-64 SysV LP64.
Debian Clang 19.1.7 produced the separate optimized LLVM comparison.

| Artifact | SHA-256 |
| --- | --- |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| Optimized LLVM text | `c2ff2244b8ad874bc5ecf909446706aee234fac349986c6f7a48691582708029` |

```sh
lake build --wfail +Silmaril.SSA.SimpleProfiles.Tests
lake env leanchecker --fresh Silmaril.SSA.SimpleProfiles.Tests
make check CHECK_TARGETS=+Silmaril.SSA.SimpleProfiles.Tests

elf=corpus/elf/sqlite/x86_64/libsqlite3.so
for f in sqlite3_libversion_number sqlite3_str_length memjrnlFileSize pthreadMutexEnter; do
  objdump -d --disassemble="$f" "$elf"
done
readelf -sW "$elf" | awk '/Symbol table .*symtab/{s=1} s&&$4=="FUNC"&&$7!="UND"&&$3>0{n++} END{print n}'
tmp=$(mktemp -d)
(cd corpus/sqlite/upstream/sqlite-amalgamation-3540100 &&
  clang-19 -O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 \
    -MMD -fPIC -S -emit-llvm sqlite3.c -o "$tmp/sqlite3.ll")
sha256sum "$tmp/sqlite3.ll"
```

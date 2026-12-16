# Simple SQLite functions in Neel Krishnaswami’s typed SSA

**[Neel Krishnaswami](https://github.com/neel-krishnaswami)** wrote
the [intrinsic λ_iter syntax](../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean) and
[metatheory](../compilers/ssa-v2/README.md) in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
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

## Nominal bodies and checked object accesses

Import [`Silmaril.SSA.SimpleProfiles.Nominal.Thms`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Thms.lean).
Names in this section are relative to `Silmaril.SSA.SimpleProfiles.Nominal`.
This extension uses [CallsABI.Nominal](sqlite-ssa-calls.md) for declarations,
sorts, layouts and live locations. It is new work on Krishnaswami’s λ_iter.

- [`Schema`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Defs.lean) binds
  a `CallsABI.Nominal.Body` to record layouts and scalar object names.
  `Schema.typed` uses the body’s `Sort` as its base types. This restricts
  unused binders, intermediate operands, products and both arms of a case.
  Applications require the precise nominal prototype of an admitted site.
  Float locals cannot be used as integers or passed under this integer ABI.
- [`Program`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Erasure.lean)
  requires a checked schema, an acyclic term and the declared entry tuple
  and result. `eraseTerm` lowers all operands to scalar storage types.
  `Op.src_bits`, `Op.trg_bits` and `erase_acyclic` justify the new
  endpoints and acyclicity. Effectful symbols retain the exact field,
  projection or checked call site. This last lowering also maps floats and
  function pointers to their bit representations.
- `Schema.recoverCell?` checks a proposed nominal field or buffer element
  against its actual type, scalar representation and byte offset. Success
  returns a certificate. `recoverCell_complete` proves completeness for
  a declared cell. Field paths traverse embedded records only. A pointer
  field such as `FileChunk.pNext` stays a pointer. An opaque or recursive
  tag does not authorize a dereference.

### Two ways to lower pointers

[CallsABI.Views](sqlite-ssa-call-views.md) supplies the two views of
the per-function type environment. `Schema.locals` instantiates its
`Dialect`, and `locals_wf` transfers schema validity. These profiles
use atomic base sorts and a sum of units for the null-test predicate.
The common local dialect admits `i1` and the named record layouts.
Record operations address member storage. The profile has no primitive
for copying a record by value.

1. [`voidTerm`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Views.lean)
   maps a term to `Schema.signature k .voidPtr`. Its base types belong
   to the shared `Body.voidPtr`. All data pointers have the sort
   `.ptr "void"`. Function pointer prototypes and float sorts survive.
   `local_projection` proves agreement with the common type projection.
   The profile-specific traversal handles memory and checked subobject
   instructions in addition to the admitted call sites.
2. `lower` maps either view to storage bits. `viaVoid_eq` proves the
   **entire** resulting SSA term equal to direct `eraseTerm`, after
   aligning the context and result types. Both paths thus use identical
   effect symbols, metadata and interpreter checks. The proof covers
   all syntax. Execution still requires acyclicity.

A bare void term can type-check after an invalid pointer substitution.
Only projection from a checked `Program` provides the original typing
evidence. For example, the two distinct mutex pointer sorts coincide
in the void view. Omitting the first-member projection would bypass
the allocation check. Neither a raw ABI match nor a void prototype
licenses such a rewrite.

### Dynamic preconditions

[`Objects`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Execution.lean)
is external evidence. The adapter must supply a live allocation table and
an authoritative origin for each used pair of nominal tag and address.
This model requires an unambiguous origin for each such pair, including
pointers read from memory. It cannot distinguish two pointers of the same
sort with identical bits but different provenance in the same world.
Stale pointers, effective types, initialization, pointer representations,
legal aliasing and provider-specific preconditions remain obligations of
the adapter. A declared layout alone grants no access.

`Objects.recover?` checks tag, native address space zero, non-nullness,
address equality, allocation, bounds and alignment. `cell_member`
derives aligned, nonwrapping subobject validity at the requested offset.
`first_identity` proves that a zero-offset projection preserves the block,
allocation identity and offset. In a helper wrapper this check uses the
current world at the projection. In a memory body the object table is
fixed and each load or store still needs its byte grant.

`erase_pure`, `erase_memory` and `erase_helper` relate the nominal
interfaces to checked execution on erased operands. Dropping metadata
checks altogether is a separate operation. `runMemory_forget` and
`runHelpers_forget` preserve successful executions in that direction.
`checked_frame` gives the same memory frame as before. `runMemory_eq`
gives two-way equality, including grant rejection, with sufficient live
object evidence for every potential reply. `forward_cell` eliminates
a reload of the same nominal cell, retaining the shared metadata check
on the store and requiring read permission for the omitted load.

[`Objects.fromPackets`](../../../Silmaril/SSA/SimpleProfiles/Nominal/Packets.lean)
takes a trusted descriptor table and separately supplied void packets.
It uses CallsABI’s `reconstruct?` on the original `PtrSpec` and live
`PtrContext`. `packetOrigin_checked` proves preservation of the
descriptor, allocation, space, span and stipulated read/write conditions.
The requested extent cannot exceed the validated span. A valid null has
no live object. `lengthPacket` checks even null input packets at entry.
Its descriptor requires a readable 32-byte object when non-null.
`lengthPacket_eq` proves exact agreement with the old getter for every
valid typed packet, including a possible rejection by the byte grants.

### SQLite instances

The [nominal bodies](../../../Silmaril/SSA/SimpleProfiles/Nominal/SQLite.lean)
describe the same four functions tabulated above. They add no binary
coverage. `version_plain`, `length_plain`, `file_plain` and `enter_plain`
identify the previous scalar trees after removing metadata.

- `length_checked` requires a live, aligned 32-byte `sqlite3_str` only on
  the non-null branch. The read grant need cover only its four-byte field.
- `file_checked` uses a local `i64` absent from the public prototype.
  It reads `MemJournal.endpoint.iOffset` and writes through
  `sqlite_int64*`. The body specializes the first parameter **after** the
  source downcast from `sqlite3_file*`. The caller must establish the
  dynamic type before applying it. No arbitrary cast rule is provided.
- `enter_checked` requires consistent origins for the outer
  `sqlite3_mutex` and the embedded `pthread_mutex_t`. It retains the
  foreign helper’s entire returning trace and final state.

The [regressions](../../../Silmaril/SSA/SimpleProfiles/Nominal/Tests.lean)
include a missing local sort, equal-width wrong pointees, a wrong offset,
an invalid field path, missing or dead origins, a non-native address
space, misalignment, failed bounds, absent grants and conflicting
allocation identities. Packet tests reject altered nullability and weakened
read requirements. Exact journal aliasing with consistent metadata
preserves the whole heap.

```sh
lake build --wfail +Silmaril.SSA.SimpleProfiles.Nominal.Tests
lake env leanchecker --fresh Silmaril.SSA.SimpleProfiles.Nominal.Tests
make check CHECK_TARGETS=+Silmaril.SSA.SimpleProfiles.Nominal.Tests
```

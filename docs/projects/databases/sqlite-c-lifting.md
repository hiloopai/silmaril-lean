# SQLite C functions in Neel Krishnaswami’s typed SSA

**[Neel Krishnaswami](https://github.com/neel-krishnaswami)** wrote the
[typed λ_iter calculus](../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean),
its proofs and the accompanying *ssa-v2* notes. Silmaril uses revision
`80df7eaef18731316a51ccf036a32b6eb662b033` with his permission.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[source correspondence](../../ssa/guides/ssa-krishnaswami.md). The C certificates,
lowering rules and cross-language proofs below are new Silmaril work.
They make no corrections to the upstream calculus.

## Results

Lean checks 11 selected C definitions from SQLite 3.54.1. Ten have returning
C2 executions under the stated guards. One has an open foreign call. All 11
have comparisons with the [Clang LLVM forms](sqlite-llvm-lifting.md).
**Three returning leaves and one call boundary** also have comparisons with
[independently fetched x86](../../../tools/sqlite-machine-ir/profiles.md).
The selection covers 11 of 1,620 defined, nonempty ELF `.symtab` function
entries and 5 of 276 such `.dynsym` entries. This measures symbol coverage.
It does not validate the entire binary, loader or compiler.

Names below are relative to `Silmaril.Compiler.C.CLifting`. Import
[`Bridge.Thms`](../../../Silmaril/Compiler/C/CLifting/Bridge/Thms.lean)
for the combined statements. The returned state, load, store or external
event in each statement comes from the x86 interpreter.

| Amalgamation definition | ELF VA | Shared SSA body and observation | Theorem |
| --- | --- | --- | --- |
| [sqlite3_libversion_number](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L188462) | `0x13820` | `versionBody` returns 3054001 | `Bridge.version` |
| [sqlite3_str_length](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L34112) | `0x10060` | `lengthBody` returns zero on null, otherwise the bits of unsigned `nChar` at +24 | `Bridge.length` |
| [memjrnlFileSize](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L110099) | `0x120b0` | `fileSizeBody` snapshots `endpoint.iOffset` at +24, writes eight bytes through the second argument and returns zero | `Bridge.size` |
| [pthreadMutexEnter](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244) | `0x15590` | `enterBody` passes the address of `mutex` at +0 to `pthread_mutex_lock`, PLT `0xfae0`, and discards the integer status | `Bridge.enter` |

`queryCall` and `queryLLVM` also cover `sqlite3_threadsafe` (1),
`sqlite3_keyword_count` (147), `sqlite3_global_recover`, `noopMutexInit`,
`noopMutexEnd`, `pthreadMutexInit` and `pthreadMutexEnd` (all zero).
[Replay](../../../scripts/sqlite-c-lifting/replay.py) lists all 11 source
lines, virtual addresses and symbol sizes.

The [guide to body types and pointer views](sqlite-c-lifting-views.md) describes the
checked local sorts, record layouts and reconstruction of typed inputs
from void packets. It also connects these inputs to ordered MLIR.

## Using a rewrite

* [`Thms`](../../../Silmaril/Compiler/C/CLifting/Thms.lean) gives
  `Constant.sound`, `Getter.sound`, `Copy.sound` and `LockWrapper.factor`.
  A certificate checks a prepared C2 function, parameter slots, typed
  expressions, control flow and, where applicable, member lookup.
  `queryCertificate`, `lengthCertificate`, `sizeTypedCertificate` and
  `enterTypedCertificate` discharge these structural obligations on the
  quoted programs. `queryCall`, `lengthCall`, `sizeCall` and the wrapper
  factorization allow arbitrary extra fuel above 6, 10, 15 and 14 respectively.
* [`Signatures`](../../../Silmaril/Compiler/C/CLifting/Signatures.lean)
  checks each body’s fixed SysV declaration, allowed calls and
  [nominal sorts](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Defs.lean).
  `Signatures.{query,length,size,enter}_matches` prove `Body.WF` and
  declaration agreement. `Signatures.lock_checked` checks the actual
  external prototype. Only the lock wrapper has an allowed callee.
  The common [CallsABI](sqlite-ssa-calls.md) also supports local, indirect
  and syscall targets. These C examples exercise one direct foreign call.
* [`Validate`](../../../Silmaril/Compiler/C/CLifting/Validate.lean) provides
  `length?` and `size?`. Supply a C1 environment, SSA grants and byte heap,
  and nominal arguments. On success, `.val` is the [SSA tree](sqlite-ssa-simple-profiles.md)
  and `.property k` proves its result and the corresponding `C2.callFn`
  equation. `length?_isSome` and `size?_isSome` characterize rejection.
  The checks do not execute the candidate functions.
* [`LLVM`](../../../Silmaril/Compiler/C/CLifting/LLVM.lean) exposes
  `queryLLVM`, `signaturesLLVM`, `lengthLLVM`, `sizeLLVM` and `enterLLVM`
  without any machine state. The Clang and GCC compilations are independent.

## Meaning of the premises

* The x86 results require exact loaded instructions, a readable saved
  return address for each returning leaf and successful accesses.
  SysV arguments come from RDI and RSI. C2 interprets the low 32 result
  bits as signed. In particular, the conversion of an out-of-range
  unsigned length uses the model’s two’s-complement wrap. A portable
  nonnegative C result requires `nChar ≤ INT_MAX`.
* `SameField` requires permission and agreement with a successful C1
  read of four initialized bytes only on the non-null path.
  `CopyReady` adds a writable, backed destination. The destination may
  be uninitialized. The write is little-endian, sets initialization
  flags and preserves the C caller’s frame. The source is read first.
  The byte models allow overlap. The machine write must avoid the code
  and return slot. LLVM and SSA agree on the entire projected final heap.
  C and x86 may start with different bytes outside the selected read.
* LLVM `Ready` checks object bounds, address arithmetic, access size and
  emitted eight-byte alignment. Applying the result to C and LLVM requires
  live objects, defined inputs with no poison or undef, valid pointer
  provenance, effective types and aliasing compatible with the emitted
  TBAA metadata. Accesses are sequential and nonvolatile. The C
  `sqlite3_file *` must designate a real `MemJournal`, and the output
  must designate a writable `sqlite_int64`. A pointer tag or byte grant
  alone cannot establish these facts.
* `Signatures.enter_nominal` relates a live `sqlite3_mutex` to its
  embedded `pthread_mutex_t`. The common site checks the latter type
  before erasure. `LockWrapper.arguments_eq` verifies the C address
  calculation. `LockWrapper.factor` propagates helper errors and shows
  what the C continuation does on a scalar reply. `enterUnsupported`
  proves that closed C2 rejects this unresolved external.
  `LockWrapper.sound` uses an explicit handler at that boundary.
  `Bridge.enter` proves the jump and equates the possible finite returns,
  ordered event and final world under the given machine monitor. The
  client must justify PLT resolution, liveness, synchronization and
  effects. No proof of lock acquisition, termination or pthread internals
  follows from the jump.

## Inputs and trust

The [SQLite authors](https://sqlite.org/copyright.html) publish the
[3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip).
The existing [GCC receipt](../../../corpus/elf/sqlite/x86_64/receipt.json)
and [preprocessing record](../../../corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/build-queries/preprocessing.json)
specify the x86-64, ELF64 little-endian, SysV LP64 build. GCC 14.2.0-19
and binutils 2.44 reproduce both pinned outputs with the receipt flags.

| Artifact | SHA-256 |
| --- | --- |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `translation-unit.i` | `31992f073781a1cdbd06ee2a00b2de14b62d87b5e81199dbb6a0fb7dfb7b6f1d` |
| `libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |

[`Source`](../../../Silmaril/Compiler/C/CLifting/Source.lean) selects
half-open byte ranges from the existing preprocessed file. Each context
contains one whole function and its needed declarations. The only edit
within a selected declaration omits GNU `nothrow` and `nonnull(1)`
attributes at bytes [294460, 294529) of the
[GNU C Library](https://www.gnu.org/software/libc/) lock prototype.
The wrapper has an explicit non-null guard. The GCC line markers that
survive extraction need not give original locations for every token.
Use the definition lines above for source lookup.

At elaboration the native [Cerberus frontend](../../../NOTICES/Cerberus/README.md)
produces typed Ail. Lean checks the rules against constructor terms from
that frontend and the existing C2 semantics. Hash verification, GCC,
context selection, frontend elaboration and quotation are trusted.
There is no proof of equivalence to elaborating the entire translation
unit or of ISO C adequacy. No additional SQLite source or binary is bundled.

## Reproduce

From the repository root, use the pinned Lean toolchain and Python 3
with GNU readelf. Omit `--rebuild` to inspect the checked-in artifacts
without GCC. The rebuild writes to a temporary directory.

```sh
python3 scripts/sqlite-c-lifting/replay.py --rebuild
make check CHECK_TARGETS='+Silmaril.Compiler.C.CLifting.Views.Tests'
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/sqlite-c-lifting/Audit.lean
```

Replay the C lifting modules through the pinned Lean kernel with the
[repository driver](../../../tools/compiler-explorer/Replay.lean).
Each process checks one module against its compiled imports.

```bash
set -euo pipefail
git ls-files 'Silmaril/Compiler/C/CLifting/*.lean' 'Silmaril/Proofs/Compiler/C/CLifting/*.lean' |
  sed -e 's#/#.#g' -e 's/\.lean$//' |
  LEAN_NUM_THREADS=1 lake env bash -ec '
    while read -r mod; do
      SILMARIL_REPLAY_MODULE="$mod" lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
    done'
```

To replay the full dependency closure into an empty environment, run
`lake env leanchecker --fresh Silmaril.Compiler.C.CLifting.Views.Tests`.

[Tests](../../../Silmaril/Compiler/C/CLifting/Tests.lean) include the null
path, signed high bit, rejected prototype substitution, wrong constant,
uninitialized and mismatched bytes, denied writes, self-copy and
misalignment. Executable guards complement the kernel-checked examples.

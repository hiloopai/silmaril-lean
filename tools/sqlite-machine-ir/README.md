# SQLite machine SSA

**Neel Krishnaswami** wrote [*ssa-v2*](../../docs/ssa/ssa-v2/README.md).
The dialect uses his intrinsically typed λ_iter syntax at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, published with his permission.
See [the attribution notice](../../NOTICES/KrishnaswamiSSA/README.md).
The pinned commit's root tree is `f608b75ea0f8c34a7a320e0a0e6316d376f73f3f`.
The machine dialect, extra operands, monitors, translations and their proofs
are new Silmaril work. They make no corrections to the upstream calculus.
They reuse the separately credited [x86](../../Silmaril/X86),
[lambda-SSA](../../Silmaril/SSA/Isotope/LambdaSSA) and
[allocation history](../../Silmaril/Machine/Allocation/Defs.lean) developments.

## Check the public SSA imports

The following client uses Krishnaswami’s syntax in the `SSA` namespace
and Silmaril’s translation theorem in `Silmaril.Machine.MachineIR`.
It checks that reading back the intrinsic program with a given fuel
bound yields the corresponding lambda-SSA term. This is a statement
about syntax. It makes no claim that the program terminates within
that bound.

Run from the repository root with the pinned Lean toolchain.

```sh
set -eu
lake build --wfail +Silmaril.Machine.MachineIR.Thms \
  +Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms \
  +Silmaril.SSA.Krishnaswami.Thread.Sig.Thms \
  +Silmaril.SSA.Krishnaswami.Std.Sig.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Machine.MachineIR.Thms
import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms
import Silmaril.SSA.Krishnaswami.Thread.Sig.Thms
import Silmaril.SSA.Krishnaswami.Std.Sig.Thms

#check SSA.Sig
#check SSA.Tm
#check SSA.ThrKind.acquire
#check SSA.Std.SEOp.alloc

namespace Silmaril.Machine.MachineIR
example (t : Table) (fuel : Nat) :
    Iter.readback (Iter.program [] t fuel) = some (SSA.program t fuel) :=
  Iter.program_readback [] t fuel
end Silmaril.Machine.MachineIR
LEAN
```

## Reproduce

The [corpus receipt](../../corpus/elf/sqlite/x86_64/receipt.json) records the
default GCC build of the [SQLite 3.54.1 amalgamation](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100).
The [SQLite authors dedicate their code to the public domain](https://sqlite.org/copyright.html).
The input library is an unstripped little-endian ELF64 shared object for
GNU/Linux x86-64, SysV LP64. It is 1,208,160 bytes.

| Input | SHA-256 |
|---|---|
| `libsqlite3.so` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| `sqlite3.c` | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `sqlite3.h` | `d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c` |

Run from the repository root with the pinned Lean toolchain, Python 3.11+
and GNU binutils 2.44. The optional byte-for-byte rebuild uses Debian GCC
14.2.0-19 and the system headers and linker in the receipt.

```sh
d=$(mktemp -d)
(
  cd corpus/sqlite/upstream/sqlite-amalgamation-3540100
  export SOURCE_DATE_EPOCH=1762128000
  gcc -O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 \
    -MMD -fPIC -c sqlite3.c -o "$d/sqlite3.o"
  gcc -shared -Wl,-soname,libsqlite3.so -o "$d/libsqlite3.so" "$d/sqlite3.o" -lm
)
cmp "$d/libsqlite3.so" corpus/elf/sqlite/x86_64/libsqlite3.so
lake build --wfail +Silmaril.Machine.MachineIR.Checks
make check CHECK_TARGETS=+Silmaril.Machine.MachineIR.Checks
lake env lean -DwarningAsError=true tools/sqlite-machine-ir/Audit.lean
# Replay the complete proof and dependency closure in a fresh kernel environment.
(ulimit -s 131072; lake env leanchecker --fresh Silmaril.Machine.MachineIR.Checks)
python3 tools/sqlite-machine-ir/inventory.py "$d/inventory"
```

## Measured coverage

[The inventory script](inventory.py) fixes the ELF digest, walks GNU
`objdump -dwz -M intel` boundaries including padding, and verifies each
slice and complete section span against the file and the RX load segment.
[Lean](Inventory.lean) runs the candidate builder and validator and compares
each exact decode with the decode of the available 15-byte window. It also
checks the stronger open-machine criterion for the first three rows below.
`instructions.csv` records section, VA, file offset, bytes, assembly and
decode path and symbolic summary lane. `report.json` includes counts by section, mnemonic, path and import,
plus symbol extents and direct transfers. The script compares all four complete
worked examples and the named PLT offsets with the disassembly.

| Path | Sites | Meaning |
|---|---:|---|
| `bir` | 211,085 | Scoped BIR expressions, ordered effects, register and flag outputs |
| `integer` | 480 | Str9FsXN, including 90 REP sites and 5 LOCK OR sites |
| `simd` | 2,957 | Sse9 XMM movement, zeroing, unpack |
| `scalar` | 334 | Scalar SSE arithmetic, comparisons, conversions and moves |
| `relative` | 90 | RIP-relative binary64 reads |
| `sse2`, `packed` | 56 + 49 | Packed lane operations and shuffles |
| `baseInt` | 20 | Bit tests/updates and double shifts |
| `small`, `string` | 8 + 3 | Narrow destinations and REP STOSB |
| Unclassified | 0 | |

The sweep covers 867,507 bytes in `.init`, `.plt`, `.plt.got`, `.text`
and `.fini`. All 215,082 sites (58,200 distinct slices) have a translation.
The first three paths account for 214,522 sites. The initial lowering for the 3,997 sites outside
`bir` uses typed concrete operations. The dispatcher below gives each a
symbolic summary. There are 1,626 defined function
rows in `.symtab` and 1,617 distinct nonempty extents. Every such extent
partitions into classified slices. There are 10,520 direct and 630 indirect
calls, and 9,423 direct and 265 indirect unconditional jumps.

**This is a static measurement.** The ELF binding, disassembler boundaries
and census are outside the kernel. The scan includes unreachable code and
does not prove CFG closure, termination, loader/linker behavior, C/LLVM
equivalence or whole-library correctness. The kernel certificates concern
the specified slices and the general checker implications.

### Combined dispatcher

[Dispatch](../../Silmaril/Machine/MachineIR/Dispatch/Defs.lean)
returns the selected summary. The sweep calls `Dispatch.fromBytes` on
each site and independently checks acceptance by all four lanes. It
rejects ambiguous or inconsistent choices. It records missing decodes
and concrete fallbacks separately. In this build, all 1,617 distinct
nonempty function extents are covered by symbolic instruction summaries.

| Symbolic lane | Sites | Unique byte slices |
|---|---:|---:|
| Scoped BIR | 211,085 | 56,597 |
| [Integer effects](../../docs/projects/databases/sqlite-int.md) | 511 | 229 |
| [SIMD](../../Silmaril/Machine/SQLiteSIMD/README.md) | 3,062 | 1,132 |
| [Scalar floating point](../../docs/projects/sqlite-fp.md) | 424 | 242 |
| Concrete fallback or missing decode | 0 | 0 |

The [dispatch theorems](../../Silmaril/Machine/MachineIR/Dispatch/Thms.lean)
compose the individual lane proofs. `Dispatch.certify` produces proof
of an exact decode, summary equality on every input and BIR scope.
`Dispatch.step` retains the original operation if no lane accepts it.
It never tries a second interpretation after a runtime fault.
`Dispatch.step_eq` preserves refusals and all results.
`Dispatch.program_iff`, `run_sound`, `run_legacy` and `segments_sound`
transfer lexical evaluation, bounded execution and completed imports.
A successful translation can still yield an undefined-condition stop,
architectural fault or explicit model limit. The integer plans have
functional continuations. The four representations have distinct
grammars and do not provide one universal first-order optimizer.

## API and proof boundary

Under [`Silmaril.Machine.MachineIR`](../../Silmaril/Machine/MachineIR),
the [instruction plans and dispatch](../../Silmaril/Machine/MachineIR/Plan/README.md)
work independently of SQLite. Import `SQLite` for this binary’s sites and symbol summaries.

* `compile` builds an `Op` for one exact byte slice. `validate_sound`
  proves equality on **every input**, including fault outcomes. Only
  decoded Ext/Ext8/Ext9 forms reach the existing
  [Bir9X lifter](../../Silmaril/X86/Bir9/X/Thms.lean). `Scope.block`
  checks widths, unique GPR outputs, flag expressions and SSA result
  slots before use. `scope_suffix` relates the check to the actual
  environment after any successful prefix.
* `assemble` accepts explicit boundaries. `wellFormed` checks all rows,
  disjoint intervals and no wrap. `run (checkedStep (lookup table)) k s`
  fetches the current bytes and validates the row on every step. Missing,
  changed, undecodable or invalid entries are explicit refusals. Unknown
  flags, traps, arithmetic, memory and SIMD faults and model limits are
  distinct stops. No arbitrary successor is granted. A non-refused
  execution agrees with the combined direct interpreter by `run_sound`.
* `legacy_retirement` and `run_legacy` transfer successful executions to
  the independently fetched `X86.Str9FsXN.step`, with MXCSR preserved.
  The remaining paths use the specified lane executors directly. The model
  tracks GPRs, RIP, FS base, six arithmetic flags with undefined bits,
  XMM0–15, MXCSR and permission-checked byte memory. It assumes DF clear,
  supported CPU features and sequential memory. REP can re-enter the same
  RIP. LOCK OR has a sequential state effect. Neither implies a mutex
  event or a weak-memory theorem. x87, AVX, CET enforcement, architectural
  flag nondeterminism, signal delivery and hardware correspondence are
  outside this profile.
* [`Operands`](../../Silmaril/Machine/MachineIR/Operands.lean) extends the
  handwritten model for 90 + 8 sites. Binary64 memory sources use next
  RIP plus signed disp32. A private GPR supplies the base to the existing
  scalar executor. GPRs are restored, RIP advances by eight, and flags,
  upper-lane rules, NaNs, rounding, MXCSR updates and faults come from that
  executor. NEG AL/AX, CMOVNE r16,m16 and MOVSX r16,m8 reuse narrow writes.
  CMOV reads even on a false condition. See the [Intel SDM](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html),
  vols. 1 and 2.
* [`Iter.sig`](../../Silmaril/Machine/MachineIR/Iter.lean) instantiates
  Krishnaswami's [`SSA.Sig`, `SSA.Tm`](../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean).
  A pure PC test selects a branch. An effectful checked step produces
  a new state or a failure. `Iter.program_readback` identifies the bounded
  intrinsic term with the lambda-SSA export. `SSA.program_typed` proves
  its type in any surrounding context. `SSA.program_iff` characterizes
  **all** its lexical evaluations by the executable run. The linear
  dispatch and bounded unrolling serve as reference semantics.
* `Rewrite.check_sound` validates independently scoped alternatives by
  normalizing both sides. The existing BIR simplifier and a new self-XOR
  fold preserve the entire result, including flags and faults.
  `Rewrite.propose` refuses unverified replacements. `Rewrite.select_sound`
  and `Rewrite.run_sound` allow a list of independently proved partial
  backends with ordered fallback. Raw addresses carry no C provenance
  or LLVM poison assumptions. No pointer cast, alias law, load elimination,
  floating-point reassociation or effect reordering follows from these rules.

## Worked examples

[Agreement with the shared SSA bodies](profiles.md) covers
`sqlite3_str_length`, `pthreadMutexEnter`, `sqlite3_libversion_number` and
`memjrnlFileSize`. The four extents contain 12 instruction sites. Three
have complete return proofs and the lock wrapper has a transfer proof
with a conditional external interpretation. The [typed entry checks](profiles.md#typed-and-void-pointer-entries)
connect these observations to nominal SSA, Clang LLVM and MLIR.

[Certificates](../../Silmaril/Machine/MachineIR/SQLite.lean) use kernel
computation on independently written summaries. The [tests](../../Silmaril/Machine/MachineIR/Checks.lean)
separate kernel rejection examples from executable state observations.

* `sqlite3_str_length` at `0x10060`, 11 bytes, corresponds to
  `sqlite3.c:34112` and the `nChar` field at line 21419.
  `SQLite.length_bytes`, `length_valid` and `length_legacy` certify the
  exact table. `clearEax_eq` folds the initial XOR to zero. Discarding
  the flag update is rejected. The tests take both branches, check a
  high-bit field result, and reject changed code and an unreadable field.
  The [existing first-return theorem](../../Silmaril/Machine/Region/X86/SqliteStrLength/Thms.lean)
  gives the null/field result under its code, return-slot and read premises.
* `pthreadMutexEnter` at `0x15590`, five bytes, corresponds to
  `sqlite3.c:31244–31272`. `SQLite.mutexEnter_fetched` proves the transfer
  to the lock PLT at `0xfae0` for any bias with the given entry mapping.
  The stack, arguments and memory are unchanged. The subsequent lock
  operation needs independent binding and execution evidence.

## Completed imports

[`External`](../../Silmaril/Machine/MachineIR/External/Defs.lean) recognizes
18 of 66 named undefined dynamic symbols (including weak symbols in the
denominator). They account for 466 of 564 observed direct calls or jumps
to imported PLT entries. The other 48 names, indirect callback targets
and syscalls have no handler here. [`SQLite.plt`](../../Silmaril/Machine/MachineIR/SQLite.lean) records offsets only.

`admit_spec` recovers the resolver result, current actor, SysV return
check and observed transition. The check reads the saved return slot,
checks stack alignment and advance, nonvolatile GPRs, FS and MXCSR control.
`Lift` additionally requires a caller-justified private footprint, stable
visible bytes and permissions outside the write set, realized heap
extents and preservation of the realloc prefix. `segments_sound`
transfers the whole finite event trace with those same external witnesses.

* The lock protocol supports default and recursive GNU pthread attributes
  (type 0/1, four-byte attribute, 40-byte mutex), eligible trylock busy
  (16), and successful init, destroy, lock and unlock. Static initializers
  need evidence. `take_exclusive` excludes other holders. Only the first
  acquire and final release transfer ownership. Busy and recursive events
  are separate. Robust, process-shared and blocking transitions are absent.
* Create with null attributes reads the returned handle, records the
  callback and argument and issues a fresh generation. Errors 1, 11 and
  22 produce no child. `World.finish` requires the current generation and
  an independently established callback result. `join_completed` checks
  completion, result delivery and removal. SQLite's synchronous fallback
  after create failure remains caller code.
* The libc allocation profile uses one arena, 16-byte alignment and
  positive sizes, bounded on success by SQLite's allocation cap.
  `Grant.step` proves the existing resource transition. `grant_frame`
  preserves other names, and `failed_resize_preserves` protects live
  bytes. Retired addresses may be reused with fresh names. Zero-size
  allocation/resize, allocator internals and usable-size queries are excluded.
* Buffer observations check the destination and copied/filled bytes,
  memcpy disjointness, memmove snapshot semantics, memcmp result sign
  and the first NUL for strlen. C object validity is a separate premise.
  These finite checks can be expensive for large or hostile lengths.

The lock, thread and allocation events correspond to Krishnaswami's
[`SSA.ThrKind`](../../Silmaril/SSA/Krishnaswami/Thread/Sig/Threads/Defs.lean)
and [standard heap operations (`SSA.Std.SEOp`)](../../Silmaril/SSA/Krishnaswami/Std/Sig/Thms.lean).
The monitor assumes a consistent initial world, distinct live generations,
valid pthread layouts, ownership and a justified linearization point.
A scheduler must supply actual child executions, nominal name relations
and protected-resource invariants. The monitor alone proves neither a
pthread implementation nor a refinement to the concurrent pool.

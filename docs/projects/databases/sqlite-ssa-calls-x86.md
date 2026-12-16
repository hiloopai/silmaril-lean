# SQLite call validation on x86-64

**Neel Krishnaswami** wrote *ssa-v2*, including the intrinsically typed
λ_iter syntax used by the [SQLite call dialect](sqlite-ssa-calls.md).
Its revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The ABI adapters, ELF lock proofs and composition rules are new Silmaril
work. They use the existing native ABI, MachineIR and staged ELF models.
The PLT argument follows the earlier [unlock proof](../../../Silmaril/Elf/Corpus/SqliteMutex/Unlock/Thms.lean).
No change to the upstream calculus is required.

## Scope and result

The checked symbol is `pthreadMutexEnter` in the default SQLite 3.54.1
ELF64 little-endian LP64 library. This covers **one of 1,620** nonempty
defined `STT_FUNC` entries in `.symtab`, all five bytes of that function
and the first six bytes of its PLT entry. Six zero-sized function symbols
are excluded. The caller-facing `sqlite3_mutex_enter` and helper body
are outside that count. The proof follows the populated jump slot, with
no lazy resolver execution. It validates no other function or syscall
site in the library.

| Evidence | Established fact |
| --- | --- |
| [Amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244) | In the GCC preprocessed body only the lock call on the member `mutex` has an effect. GCC verifies member offset 0, size 40 and alignment 8 in this profile. |
| Clang 19.1.7, LLVM IR | The internal void function forwards the same `ptr noundef` operand in one `tail call i32` to `pthread_mutex_lock`, then executes `ret void`. |
| [Staged ELF](../../../Silmaril/Elf/Corpus/SqliteCallsABI/Thms.lean) | `symbol`, `code` and `relocation` prove symbol identity, both instruction byte sequences in the executable segment and the strong versioned import. |
| [MachineIR and SSA](../../../Silmaril/Elf/Corpus/SqliteCallsABI/MachineIR/Thms.lean) | `nominal_enter` combines the typed source member, both wire steps, the MachineIR operation and the SSA call with the same lock event and updated world. |

The C and LLVM rows are compiler observations. The ELF and MachineIR
rows are Lean results. The bridge starts at the checked member and
typed operation. It does not parse either compiler's output in Lean or
verify a C or LLVM compiler pass. LLVM is a separate Clang compilation
of the same source, outside the GCC build pipeline.

## Binding, return and effects

Use `Silmaril.Elf.Corpus.SqliteCallsABI`.

1. At load bias `B`, `to_plt` retires a relative jump from `B+0x15590`
   to `B+0xfae0`. `to_target` reads the 64-bit slot at `B+0x10f558`.
   The ELF relocation is `DT_JMPREL[171]`, type `R_X86_64_JUMP_SLOT`,
   symbol 66, `pthread_mutex_lock@GLIBC_2.2.5`, addend 0. Both
   instructions preserve the registers other than RIP, flags and memory.
   The file proof is at link-time offsets. Execution requires successful
   fetches, PC equality and an actual slot value. Identifying the
   provider, executable load mappings and valid address ranges remain
   loader obligations.
2. `at_helper` preserves the native SysV entry contract for the
   pointer while changing the PC and result from void to int.
   `forward_return` recovers the original caller's postcondition with
   the same write footprint and stack link for any int status.
   `checked_return` also transports a successful summary comparison
   at this boundary to the finite SSA observation.
3. `machine_entry` relates the MachineIR instruction and open machine
   step to the first wire step. `machine_return` requires the existing
   [completed-call lift](../../../Silmaril/Machine/MachineIR/External/Thms.lean).
   It recovers the resolver, actor, return checks, wrapper event and
   preservation of bytes and permissions outside the 40-byte mutex
   and separately justified private footprint. `inline_lock` works
   under any continuation. `sample_acquisition` checks one acquisition
   and rejects a competing actor.

The MachineIR lock monitor models successful linearized acquisition.
The broader status-discard rule does not force success. Live storage,
initialization, proper use of recursive mutexes, ownership, no invalid
aliasing, defined source values and absence of relevant poison or undef
are explicit obligations. The helper may block. These results establish
neither provider implementation correctness nor progress of a real
pthread, kernel or scheduler.

## ABI API

Import [Thms](../../../Silmaril/X86/ABI/SQLite/CallsABI/Thms.lean).
The namespace is `Silmaril.SSA.SQLite.CallsABI.X64`.

- `observeSysV?` resolves local and foreign names in separate tables.
  For indirect dispatch the admitted address must be the actual entry PC.
  `sysv_target` proves the binding and exit PC checks.
  `observe_sysv` proves exact argument and return recovery from the
  [native ABI contracts](../systems/x86-abi-sysv.md).
  `sysv_frame` recovers the saved GPRs, stack, direction flag, x87 mode,
  control-state obligations and memory frame for direct results. Packet
  decoding alone does not check that frame. Caller-saved GPRs, arithmetic
  flags, vector data and status bits need not survive.
- `observeLinux?` checks the actual EAX against the
  [native Linux catalogue](../systems/x86-abi-linux.md), the admitted
  prototype, two-byte continuation and preserved GPRs.
  `linux_selected`, `linux_prototype` and `observe_installed` prove
  selection and packet recovery. RAX retains raw result bits including
  errno. RCX and R11 may change. Argument four uses R10. Instruction
  fetch, actual kernel execution, memory effects and non-GPR state
  require independent evidence. Compat, unknown, nonordinary and
  unsupported prototypes are rejected.
- `agrees_iff` characterizes the finite checker on a captured packet,
  required operands, summary, trace and two worlds. The observation
  must be justified separately. There is no universal equivalence
  claim from accepting a sample. The [regressions](../../../Silmaril/X86/ABI/SQLite/CallsABI/Tests.lean)
  include a raw Linux read error, narrow integer inputs, excess return
  bits, changed saved registers, mistyped and unbound targets, wrong
  arguments, a missing event and the wrong final state.

## Reproduction

The [receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) pins
GCC 14.2.0-19 and binutils 2.44. The rebuilt shared object matched
byte-for-byte. SHA-256 digests follow.

| File | SHA-256 |
| --- | --- |
| sqlite3.c | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| libsqlite3.so | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| sqlite3.ll from Debian Clang 19.1.7 (3+b1) | `c2ff2244b8ad874bc5ecf909446706aee234fac349986c6f7a48691582708029` |

Run the receipt commands and the following comparison in a scratch
directory with the pinned amalgamation named `sqlite3.c`.

```sh
export SOURCE_DATE_EPOCH=1762128000
clang-19 -O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC \
  -S -emit-llvm sqlite3.c -o sqlite3.ll
grep -A3 'define.*@pthreadMutexEnter(' sqlite3.ll
readelf -Wr libsqlite3.so | grep pthread_mutex_lock
objdump -d --disassemble=pthreadMutexEnter libsqlite3.so
```

Build from the repository root. For kernel replay the
[driver](../../../tools/compiler-explorer/Replay.lean) checks each
named module on top of its imports in a separate process.

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteCallsABI.MachineIR.Thms \
  +Silmaril.X86.ABI.SQLite.CallsABI.Tests
SILMARIL_REPLAY_MODULE=Silmaril.Proofs.Elf.Corpus.SqliteCallsABI.MachineIR \
  lake env lean tools/compiler-explorer/Replay.lean
```

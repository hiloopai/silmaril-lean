# Untimed Linux futex calls in Sail

Import `Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Thms`.
This is a contract for the raw native Linux x86-64 syscall boundary.
The refinement target is [Sail.Futex](../Futex/Defs.lean).
The proof assumes a serialization of the concrete operations satisfying
`Step`. It does not verify the Linux kernel, glibc or a pthread implementation.

## Supported calls

`decode mode nr xs` takes a syscall number and ordered 64-bit register words,
as in [Process.Mt](../../../../../Process/Mt/Defs.lean). Use number 202.
`args mode op ptr val` constructs the four argument words used by normal
low-level locks. `decode_iff` specifies the entire accepted language.

| Operation | Shared opcode | Private opcode | Third argument | Fourth argument |
| --- | ---: | ---: | --- | --- |
| WAIT | 0 | 128 | Low 32 bits of the expected value | Required, zero (no timeout) |
| WAKE | 1 | 129 | Positive, at most 2³¹ − 1 | Ignored |

The first argument is the byte address of a four-byte aligned, nonwrapping
word. The second argument must equal the whole opcode word. Unused arguments
are ignored. High bits on a wake count or opcode are excluded even where
Linux would truncate them. Legacy wake can select a waiter before testing
its limit, so zero and negative limits are excluded.

| Transition | Raw return in RAX | Sail observation |
| --- | --- | --- |
| Readable word differs | −11 (`EAGAIN`, also `EWOULDBLOCK`) | Mismatch, slot unchanged |
| Word matches | No return | Atomic comparison and pending registration |
| Wake | Number selected | Mark distinct pending waiters on this key selected |
| Resume after selection | 0 | Woken |
| Unselected, spurious return | 0 | Spurious |
| Unselected, interrupted return | −4 (`EINTR`) | Spurious |

`again` and `intr` encode negative numbers modulo 2⁶⁴. `wake_result`
proves the returned count is exact even on a signed reading. These are raw
syscall results. A libc `syscall` wrapper can return −1 and set `errno`.
The glibc low-level helper discards positive wake counts. Its internal
private selector is 0, which produces UAPI flag 128.

`decode = none` excludes a call. It never fabricates a kernel errno.
Likewise an undefined key or a missing byte on WAIT supplies no step.
Misalignment (`EINVAL`, 22), bad user addresses or access failures
(`EFAULT`, 14), PI mismatches and unavailable operations are outside the
refinement. WAKE does not read the word. The subset excludes timeouts,
clock flags, bitsets, requeue, wake-op, PI, robust lists, waitv, cancellation,
signal handlers, automatic restarts and other ABIs. Interruption models a
user-visible return only. Linux can retry internally after a scheduler
wake. Spurious success is a conservative permission for callers to retry.

## Keys and linearization

Use one fixed mode and one address namespace per run. Supply a stable partial
`key : Futex.Addr → Option K` for the live, valid user mappings. `KeyUnique`
requires equality of defined keys to imply equality of addresses.
For private operations all participants share one address space. A private
key depends on that address space as well as the virtual address. Shared
operations require a consistent backing object and offset across participants.
The ABI uses the pointer itself as the Sail address. Different virtual
aliases, different address spaces with conflicting mappings, mixed modes,
address reuse, unmapping and outside waiters are excluded. General
cross-process use would require a proved mapping to common addresses and
shared bytes before applying this contract.

At the linearization point, `matches_iff`, `differs_iff` and `missing_iff`
relate the four consecutive little-endian bytes to `Futex.readWord`.
The snapshot must agree with the kernel comparison. Atomic user updates
must be indivisible and ordered against that same comparison and queue
registration. A wake serializes with queue operations and fills the limit
or exhausts the eligible waiters. It supplies no future wake credit, word
write, buffer drain, acquire edge or ownership. There is no FIFO, fairness
or progress guarantee. In particular, a zero wait return conveys no proof
of a word change. Lock clients must retry their atomic acquisition.

## Simulation and scheduling

`step_sound` converts the byte and kernel-key rules into `Futex.Step`.
`handler_sound` lifts this to the actual typed handler. Use
`run M shared mode key P` with the following model and snapshot pairs.
The corresponding `Futex.*Initial` and `Futex.*Final` tests are unchanged.

| Model `M` | `shared` | Word seen by WAIT |
| --- | --- | --- |
| `Futex.scModel T` | `id` | Current shared bytes |
| `Futex.tsoModel T` | `XState.memory` | Committed bytes, without local forwarding |
| `Futex.raModel T` | `RA.finalMem` | Latest value of each byte, without advancing views |

`extend` reuses the gated memory handler and environment of `Futex.extend`.
`run` also gates private ticks, which the underlying `Control.Program.run`
cannot gate on its own. Both pending and selected callers must resume
before taking another private, memory or syscall step. Use interleaved
control to keep other threads from modifying their locals. Independent
environment ticks can still propagate buffered stores.

`translate` keeps the memory offers and all possible control successors
for corresponding request/reply pairs. It commutes with thread interleaving.
With `KeyUnique`, `run_step`, `run_finite`, `run_infinite` and `run_visible`
simulate ABI executions in `Futex.run` with identical states and event
labels. The converse need not hold. A control receiving an abstract unit
reply cannot distinguish the raw return codes. A concrete selected resume
always returns zero. Only a pending waiter may report interruption.

The [restriction functor](../Extension/Defs.lean) keeps the joint state
and restricts simulations to memory operations and environment steps.
`forget_eq` identifies its object here with the forgotten Sail futex model.
`memory_run` equates the gated schedulers on injected memory programs.
For mixed executions, apply `Futex.erase_visible` to `run_visible`.
That one-way projection guesses hidden replies and forgets blocking.
Race policies, including mixed write/write UB, must check the gated offers
and full executions before any such erasure. This adapter adds no race
policy and gives no synchronization to plain memory accesses.

## LambdaSSA and process models

`invoke_typed` types an [Isotope LambdaSSA](../../../../../SSA/Isotope/LambdaSSA/Defs.lean)
instruction with a 64-bit pointer, a 32-bit operand and a 64-bit result.
`operand_words` decodes the zero-extended operand. `eval_iff` consumes a
complete fragment of a thread's projected futex events. `completed_immediate`
and `completed_resume` construct these fragments from ABI steps. A pending
event alone cannot bind a result. The two endpoints can use different
snapshots. This local replay follows the approach of
[BlockBridge](../BlockBridge/README.md) and requires separate global
feasibility. See that development for the relationship to Neel
Krishnaswami's *ssa-v2* (`80df7eaef18731316a51ccf036a32b6eb662b033`).

[Process.Mt](../../../../../Process/Mt/Defs.lean) requires a synchronized
caller at entry. It ignores the timeout and permits shorter selections.
It runs selected continuations immediately with zero and has no interruption
rule. A whole-process simulation would need the admission and fullness
premises, thread-table correspondence and administrative resume steps.
[Process.LPS](../../../../../Process/LPS/Sys/Futex.lean) has a separate
single-task private model with no waiters and no matching-wait continuation.

`Machine` cannot import `Process`. This downstream example checks the
process rules' guards and encodings in the permitted dependency direction.

```lean
module

import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Thms
import Silmaril.Process.Mt.Defs

open Silmaril.Machine.MemInterface.V2.Sail FutexABI
open Silmaril.Process
open Silmaril.X86.MemoryModel.Tso (readMem)

example : nrFutex = Mt.nrFutex ∧ again = Mt.errAgain := ⟨rfl, rfl⟩
example (mode : Mode) : Mt.WaitOp (opcode mode .wait) ∧ Mt.WakeOp (opcode mode .wake) := by
  cases mode <;> decide

private theorem backing (m : Memory) (p n : Nat) :
    Memory.readBacking m.bytes p n = readMem m.bytes.get? p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.readBacking, readMem, ih]
    cases m.bytes.get? p <;> cases readMem m.bytes.get? (p + 1) n <;> rfl

example (m : Memory) (a : Futex.Addr) (v : Reg) (ok : m.checkSpan .read a.val 4 = true) :
    m.readBytes a.val 4 = some (Mt.le 4 v) ↔
      Futex.readWord m.bytes.get? a = some (v.setWidth 32) := by
  simp only [Memory.readBytes, Memory.readWith, ok, ↓reduceIte, backing]
  exact matches_iff _ _ _

example {S : Type} {th : Nat → Option (Mt.TRec S)} {a : Futex.Addr} {w : Futex.Slots Nat}
    {n : Nat} {ws : List Nat} (slots : ∀ t, Mt.Waiting th a.val t ↔ w t = .pending a)
    (pick : Mt.Wakes th a.val n ws)
    (full : ws.length = n ∨ ∀ t, Mt.Waiting th a.val t → t ∈ ws) :
    Futex.Selection w a n ws.toFinset ∧ ws.toFinset.card = ws.length :=
  selection_of_wakes slots pick full
```

## What remains for lock validation

The multithreaded normal low-level lock uses 0 for free, 1 for acquired
and 2 for acquired with possible waiters. Its fast path tries an acquire
compare-and-exchange. The slow path can observe 2 with a relaxed load,
wait for 2 and retry an acquire exchange. Unlock exchanges in 0 with
release ordering and may wake one waiter. Acquire and release belong to
the user atomics. Plain byte accesses have no such guarantee.

A verification must implement the loop in SSA, prove ownership and
visibility against the mutex specification, and relate the atomic word
updates, syscall wrapping, retries and memory ordering to a pinned glibc
build. Translation validation must cover the chosen architecture, compiler,
options, generated code, calling convention, mutex layout and bookkeeping.
The private single-thread optimization, elision, destruction/reuse,
condition-variable variants and other mutex kinds need separate treatment.

## Public references

* Linux 6.12, `adc218676eef25575469234709c2d87185ca223a` —
  [UAPI operations][uapi], [syscall number][table], [errno values][errno],
  [errno aliases][aliases], [dispatch][dispatch], [keys][keys],
  [wait and wake][waitwake], [x86 signal restart][signals].
* GNU libc 2.41, `74f59e9271cbb4071671e5a474e7d4f1622b186f` —
  [normal lock][lock], [unlock][unlock], [low-level atomics][atomics],
  [slow path][slow], [syscall wrappers][wrappers], [futex contract][contract].

[uapi]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/uapi/linux/futex.h
[table]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/entry/syscalls/syscall_64.tbl
[errno]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/uapi/asm-generic/errno-base.h
[aliases]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/uapi/asm-generic/errno.h
[dispatch]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/futex/syscalls.c
[keys]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/futex/core.c
[waitwake]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/futex/waitwake.c
[signals]: https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/kernel/signal.c
[lock]: https://github.com/bminor/glibc/blob/74f59e9271cbb4071671e5a474e7d4f1622b186f/nptl/pthread_mutex_lock.c
[unlock]: https://github.com/bminor/glibc/blob/74f59e9271cbb4071671e5a474e7d4f1622b186f/nptl/pthread_mutex_unlock.c
[atomics]: https://github.com/bminor/glibc/blob/74f59e9271cbb4071671e5a474e7d4f1622b186f/sysdeps/nptl/lowlevellock.h
[slow]: https://github.com/bminor/glibc/blob/74f59e9271cbb4071671e5a474e7d4f1622b186f/nptl/lowlevellock.c
[wrappers]: https://github.com/bminor/glibc/blob/74f59e9271cbb4071671e5a474e7d4f1622b186f/sysdeps/nptl/lowlevellock-futex.h
[contract]: https://github.com/bminor/glibc/blob/74f59e9271cbb4071671e5a474e7d4f1622b186f/sysdeps/nptl/futex-internal.h

## Check

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Tests +Silmaril.Process.Mt.Defs
d=$(mktemp -d)
awk '/^```lean$/ {show=1; next} /^```$/ {show=0} show' \
  Silmaril/Machine/MemInterface/V2/Sail/FutexABI/README.md > "$d/ProcessFutex.lean"
lake env lean -DwarningAsError=true "$d/ProcessFutex.lean"
```

# The arena lock sites of the pinned glibc `__libc_malloc`

Scope: Ubuntu glibc 2.39-0ubuntu8.9 `libc.so.6` on x86-64 Linux, the file
`examples/elf/pinned/glibc-libc.so.6` (SHA-256
`3a15d66867d83762c7f2f1e37359cb8f6c5743edb369c65285cb0b1c4f7498bf`).

On its multithreaded path, `__libc_malloc` locks the thread's arena with the
inlined private low-level lock (`lll_lock`), calls `_int_malloc`, and unlocks
it (`lll_unlock`). `mutex` is the first field of `struct malloc_state`, so the
lock word is the dword at the arena pointer, held in R12:

| Site | Address | Bytes | Instruction |
| --- | --- | --- | --- |
| acquire | `0xad7dd` | `f0 41 0f b1 14 24` | `lock cmpxchg [r12], edx` (EAX 0, EDX 1) |
| release | `0xad7ff` | `41 87 14 24` | `xchg [r12], edx` (EDX 0) |

[`MallocArenaLock/Thms`](../../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/Thms.lean)
proves that dynamic lookup of `__libc_malloc@@GLIBC_2.2.5` gives the
796-byte definition at `0xad750`, that both byte sequences are the file's
bytes in the executable segment inside that extent, that they decode to the
two `Atomic9` instructions, and that each is one locked four-byte
read-modify-write at R12.

[`MallocArenaLock/ProcessStep/Thms`](../../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/ProcessStep/Thms.lean)
proves one `MtProc` step of the TSO multithreaded process at each site. The
explicit premises are: a live configuration whose selected thread is running
at the site, the bytes mapped executable at RIP, no primitive or library
contract at RIP, the register values set by the preceding instructions, the
old word readable at R12 (0 for the acquire, any of 0, 1, 2 for the release),
write permission on that dword, an empty store buffer for the thread, and an
environment supplying the decoded access. The acquire writes 1, sets ZF (the
following `jne` to `__lll_lock_wait_private` falls through) and advances RIP
by six. The release writes 0, returns the old word in RDX and advances RIP by
four. Each changes backing only inside the dword.

The abstract lock is `free` or `held tid`; the word represents it as 0 for
free and 1 or 2 for held (the word names no owner, so the owner is ghost).
`acquire_refines` and `release_refines` read the two steps as the abstract
`Acquire tid` and `Release tid` transitions.

## The contended lock

[`MallocArenaLock/Contended/Thms`](../../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/Contended/Thms.lean)
proves that dynamic lookup of `__lll_lock_wait_private@@GLIBC_PRIVATE` gives
dynsym 1114 (81 bytes at `0x98fc0`) and of `__lll_lock_wake_private@@GLIBC_PRIVATE`
dynsym 1144 (25 bytes at `0x99080`); that each helper's whole extent is the
listed bytes in the executable segment; that the malloc-side spans (`jne` at
`0xad7e3`, `mov rdi, r12; call; jmp` at `0xada18`, `cmp edx, 1; jg` at
`0xad803`) are the file's bytes inside `__libc_malloc`; that the call and the
branches target the helper and the join `0xad7e9`; and that `xchg [rdi], eax`
decodes to one locked dword RMW at RDI. On values, the exchange of 2 keeps the
0/1/2 representation (`exchange_represents`): reading 0 is the acquire, reading
1 or 2 leaves the ghost owner unchanged, and the release wakes exactly when it
read 2.

[`MallocArenaLock/Contended/ProcessStep/Thms`](../../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/Contended/ProcessStep/Thms.lean)
proves, for one thread of `MtProc env tso` with an empty store buffer:

| Theorem | From | To |
| --- | --- | --- |
| `acquire_fails_process_step` | fast `lock cmpxchg`, word 1 or 2 | word unchanged, ZF clear |
| `failed_to_slow_call` | after it | `0xada1b`, RDI = R12 |
| `entry_contended`, `entry_other` | helper entry, word 2 / other | wait set-up / exchange with EAX 2 |
| `exchange_process_step`, `exchange_refines` | `xchg [rdi], eax` (EAX 2), any word `w` | word 2, EAX `w`; `Acquire` iff `w = 0` |
| `exchanged_acquired`, `exchanged_busy` | after the exchange | `ret` (`w = 0`) / wait set-up |
| `wait_setup` | `0x98fd6` | `syscall` with `futex(rdi, FUTEX_WAIT_PRIVATE, 2, NULL)` |
| `futex_wait_blocks`, `futex_wait_again` | that `syscall` | blocked (word 2) / `-EAGAIN` (word not 2) |
| `waiter_spurious` | blocked | resumed with 0 |
| `woken_retries`, `again_retries`, `interrupted_retries` | resumed with 0, `-EAGAIN`, `-EINTR` | back to the exchange with EAX 2 |
| `slow_join` | the helper's `ret` | `jmp` to the join `0xad7e9` |
| `fast_join` | after the successful fast acquire | the join `0xad7e9` |
| `release_decides` | after the release exchange read `w` | `0xada28` (wake) iff `w = 2`, else `0xad80c` |
| `wake_setup`, `futex_wake` | wake helper entry | `syscall` waking at most one waiter |

`fast_join`, `release_decides` start from the cores `acquired` and `released`
of the uncontended steps above, so the two milestones compose at those cores.

Premises, beyond those of the uncontended steps: the helper bytes `Loaded` at
their link-time addresses; `Plain env memory sites` (no primitive or library
contract at the plain sites, and access lists with no write); for `futex`,
a 4-aligned word. The `futex` arms are the process model's (`MtStep`): the
compare with 2 and the block are one atomic step on the shared memory, with the
caller drained. A waiter resumes with 0 when another thread's `futex_wake`
lists it (any at most one waiter; which one is not fixed) or spuriously at any
time; the model has no signals and never returns `-EINTR`, but the helper's
handling of it is proved. Other `futex` errors reach `__libc_fatal` and are not
covered. All paths are runs of the one thread; they show what it can do, not
that the scheduler runs it.

### Contract with arena traversal

These files take the lock word's address as a register premise (R12 on the
malloc side, RDI in the helpers) and assume only that the dword there is
readable and writable and holds a `LockWord`. Whatever establishes that R12 is
the arena `mutex` (TLS `thread_arena`, `arena_get2`, `reused_arena`, the arena
list) is the arena-traversal work's, and these files neither import nor
change it. Conversely, traversal can use the lock as the abstract
`Lock`/`Represents` of `MallocArenaLock.Defs` without depending on any
instruction proof here.

## Safety over interleavings

[`MallocArenaLock/Protocol/Thms`](../../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/Protocol/Thms.lean)
defines the 0/1/2 protocol as an abstract transition system: the word and a
ghost phase per thread (`out`, `fast`, `slow`, `waiting`, `blocked`, `held`,
`waking`), with one transition per linearization point of the pinned code
(fast acquire, failed fast acquire, exchange of 2, `FUTEX_WAIT` blocking or
returning `-EAGAIN`, spurious resumption, release, `FUTEX_WAKE` of any list of
at most one blocked thread, possibly empty) and the ghost moves `begin` and
`peek`. Release is defined only for a `held` thread. The ownership invariant
`Inv` says the word represents a `Lock` whose owner is exactly the `held`
thread. Proved: `step_inv`, `init_reach_inv` (every run of a correctly
initialized lock keeps `Inv`), `mutual_exclusion`, `unlocked_iff` (0 iff no
holder) and `busy_owner` (1 or 2: exactly one holder). `handoff` runs it with
thread 2 blocked while thread 1 holds, releases and wakes it, and thread 2
acquiring on its next exchange; `wake_nobody` reaches a state with the lock
free, thread 2 blocked and no waker left, so no lost-wake-up freedom follows
from this model.

[`MallocArenaLock/Safety/Thms`](../../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/Safety/Thms.lean)
relates configurations of `MtProc env tso` to protocol states (`Abs`: the
shared word, no pending buffered store overlapping it, and each thread's
record agreeing with its phase: a thread at one of the five sites `AtAcquire`,
`AtExchange`, `AtRelease`, `AtWait`, `AtWake` of the word has that site's
phase, and the threads blocked on the word are exactly the `blocked` ones).

| Theorem | Premises | Statement |
| --- | --- | --- |
| `site_sim` | `SiteEnv`, `Ready`, `Abs` | a step moving a thread at a site is a protocol run |
| `flush_sim` | `Abs` | every store-buffer flush keeps `Abs` |
| `spurious_sim` | `Abs` | a spurious wake-up on the word is `resume` |
| `step_sim` | the above and `Frame` | every process step is a protocol run |
| `reach_sim`, `reach_safe` | along a run; `Init` | every reachable configuration has `Abs` and `Inv` |
| `release_exclusive`, `reach_release_exclusive` | `Inv` | two threads at the release of one word are equal |
| `release_reads_busy` | `Inv` | the release reads 1 or 2 |

`site_sim` inverts the actual step: whichever `MtStep` rule changes the
record of a running thread at a site is that thread's own step (other
threads' wakes, exits and clones leave it alone), and at the site the
pinned bytes fix its next action, so the result is the existing fast
acquire, failed fast acquire, exchange, release, `futexBlock`/`futexAgain`
or `futexWake` step. A plain step at the three locked sites must commit to
the shared memory because `SiteEnv` makes its access list a barrier (the
decoded lists are: `acquire_barrier`, `release_barrier`, `exchange_barrier`).

Explicit assumptions: `SiteEnv` (no primitive or library contract at the
sites); `Ready` at every reachable configuration (the pinned code in every
thread's view, the word writable); `Abs` and `Init` at the start (correct
arena initialization); and the client/frame premise `Frame` at every
reachable configuration, for every step that is not a flush, not a spurious
wake-up on the word and moves no site thread: it leaves the word's bytes
alone, leaves no pending store to the word in any buffer (including
unrelated stores that merely overlap it), and admits a ghost update by
`begin`/`peek`/`resume` after which `Agrees` holds. Through `Agrees`, this
carries *release only by the current owner* (a thread reaching `AtRelease` is
`held`) and *no other `FUTEX_WAIT` on the word*. It does not assume mutual
exclusion, `Inv`, or that a wake hands over the lock.

`Frame` is the remaining bridge: discharging it for the actual program means
stepping the paths between sites (the `jne`, the `call`s and their buffered
stack pushes, the helper's entry and retry loop, `_int_malloc` for the
owner) under interleaving, which these files do not do.

## Not covered

* Discharging `Frame` for the program: joining the per-thread steps above
  into one run between sites (the `call`s, whose stack pushes are buffered
  stores under TSO, the helper's entry read and branches, `_int_malloc`), and
  proving that the shared word and code survive other threads' steps
  (`Ready` is a per-configuration premise). No concrete multi-thread run of
  the process is exhibited; the interleaving examples are protocol runs.
* Trylock (`__libc_lock_trylock`, used by `reused_arena`).
* The `futex` arms themselves are trusted (written from `futex(2)`), not
  proved of Linux; other threads' buffered stores to the word are visible to
  `FUTEX_WAIT` only once flushed. The model's `FUTEX_WAKE` may wake *no*
  thread even when one waits (`Wakes` bounds the list by `n` only), so it
  cannot support a no-lost-wake-up proof as it stands. `futex` errors other
  than `-EAGAIN` and `-EINTR` (the `__libc_fatal` path).
* Mutual exclusion without the `Frame`, `Ready` and initialization premises;
  no lost wake-up (the model's wake may wake nobody, `wake_nobody`), and
  progress or fairness.
* Reachability of either site from a call, and the facts the premises
  assume: R12 holds `thread_arena` from the TLS slot, the arena is mapped and
  initialized, and the thread is in the multithreaded path
  (`__libc_single_threaded` clear).
* Signal handlers that re-enter `malloc` while a thread holds the lock,
  `fork` handlers (`__malloc_fork_lock_parent`), and the arena list locks.
* The other lock sites (`free`, `realloc`, `calloc`, `arena_get2`, the retry
  path at `0xada4e`).

The single steps and per-thread paths are not a refinement of the whole
lock; the safety result is conditional on `Frame`.

```sh
lake build --wfail Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.Thms \
  Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.Thms \
  Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.Thms \
  Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.Thms
```

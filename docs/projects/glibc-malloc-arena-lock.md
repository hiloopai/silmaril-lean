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

[`MallocArenaLock/Thms`](../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/Thms.lean)
proves that dynamic lookup of `__libc_malloc@@GLIBC_2.2.5` gives the
796-byte definition at `0xad750`, that both byte sequences are the file's
bytes in the executable segment inside that extent, that they decode to the
two `Atomic9` instructions, and that each is one locked four-byte
read-modify-write at R12.

[`MallocArenaLock/ProcessStep/Thms`](../../Silmaril/Elf/Staged/Pinned/GlibcLibc/MallocArenaLock/ProcessStep/Thms.lean)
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

## Not covered

* The 0/1/2 protocol beyond these two steps: the contended acquire
  (`__lll_lock_wait_private`, which exchanges in 2 and blocks), and the wake
  decision after the release (`cmp edx, 1; jg` to `__lll_lock_wake_private`).
* Trylock (`__libc_lock_trylock`, used by `reused_arena`).
* The private futex: `FUTEX_WAIT_PRIVATE` compare-and-block, `FUTEX_WAKE_PRIVATE`,
  spurious wake-ups, and the interaction of either with the TSO buffers of
  other threads.
* Mutual exclusion over all interleavings, no lost wake-up, and progress.
* Reachability of either site from a call, and the facts the premises
  assume: R12 holds `thread_arena` from the TLS slot, the arena is mapped,
  initialized and aligned, and the thread is in the multithreaded path
  (`__libc_single_threaded` clear).
* Signal handlers that re-enter `malloc` while a thread holds the lock,
  `fork` handlers (`__malloc_fork_lock_parent`), and the arena list locks.
* The other lock sites (`free`, `realloc`, `calloc`, `arena_get2`, the retry
  path at `0xada4e`).

These are two single steps, not a refinement of the whole lock.

```sh
lake build --wfail Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.Thms
```

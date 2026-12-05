module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.Defs
import Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep

/-! # The contended arena lock as TSO process steps

Every theorem is about the multithreaded x86-64 process `MtProc env tso` and
one thread `tid`, starting at an already reached site. The common premises:

* **Code:** the pinned helper (or malloc span) is `Loaded` at its link-time
  address in the shared memory (`Contended.Thms` proves those are the file's
  bytes). Loading the object at that address is a premise, not a theorem.
* **Environment:** `Plain env memory sites` — at the plain sites the
  environment installs no primitive or library contract and its access lists
  name no write (`NoWrites`); at the locked exchange, the decoded access list.
* **TSO:** the stepping thread's store buffer is empty. The locked exchange
  and `syscall` need it on x86 anyway; along the plain paths here nothing is
  buffered, because none of their instructions writes memory.

Paths are `MtReach` runs in which only that thread steps and only its core
changes (`runAt`): they say what the thread *can* do, not that the scheduler
lets it, and nothing about other threads in between beyond what the shared
word premises state at the step that reads them.

**Futex premises.** `futex_wait_blocks` and `futex_wait_again` are the
process model's `FUTEX_WAIT` arms (`MtStep.futexBlock`, `.futexAgain`): the
compare of the word with 2 and the block are **one atomic step on the shared
memory**, taken with the caller's buffer drained, at a 4-aligned word. That
atomicity is the model's (trusted, from `futex(2)`), not proved of Linux.
A blocked thread resumes with 0 by `futex_wake` of another thread (any list
of at most one waiter, so the model does not fix *which* waiter) or by a
spurious wake-up (`waiter_spurious`) at any time. The model has no signals,
so it never returns `-EINTR`; the helper's check for it is covered anyway
(`interrupted_retries`). Other error values reach `__libc_fatal` and are not
covered.

**Not claimed:** mutual exclusion over all interleavings, absence of lost
wake-ups, progress or fairness (the scheduler is nondeterministic and need
not run a woken thread), reachability of the sites from a call, that RDI/R12
hold a mapped, initialized arena, the stack push of the `call`s, signal
re-entry and fork.
-/

public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (MtCfg MtStep MtReach PrimTable Base TRec TsoS setTh tso)
open Silmaril.Process.Mt.X86 (Env Core mtX MtProc)
open Silmaril.X86
open Silmaril.X86.Ext
open Silmaril.Machine.LittleEndian (encodeWords)

/-! ## Configurations -/

/-- A running thread's configuration is `runAt` of itself, so the paths below start at any
configuration with the thread at the site. -/
theorem runAt_self {γ : Type} {config : MtCfg Core γ TsoS} {tid : Nat} {thread : TRec Core}
    {core : Core} (selected : config.th tid = some thread) (running : thread.st = .run core) :
    runAt config tid thread core = config :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.runAt_self
    selected running

/-! ## Entry of `__lll_lock_wait_private` -/

/-- Entry of the wait helper with the word already `contended`: `mov eax, [rdi]; cmp eax, 2; je`
goes straight to the wait set-up. -/
theorem entry_contended {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env))
    (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fc0)
    (word : config.ms.mem.readBytes (core.core.read .rdi).toNat 4 =
      some LockWord.contended.bytes) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd6 ∧ next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.entry_contended
    live code plain empty rip word

/-- Entry of the wait helper with any other word: to the exchange, with EAX 2. -/
theorem entry_other {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) {w : LockWord}
    (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fc0)
    (word : config.ms.mem.readBytes (core.core.read .rdi).toNat 4 = some w.bytes)
    (other : w ≠ .contended) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.entry_other
    live code plain empty rip word other

/-! ## The exchange of 2 -/

/-- **The exchange of 2.** A running thread at the mapped `xchg [rdi], eax` (`0x98fd0`) with RAX
2 and any lock word `w` at RDI, a drained buffer and the decoded locked access takes one
`MtProc` step: the word becomes 2, RAX holds `w`, RIP advances by two, and backing changes only
inside the dword. -/
theorem exchange_process_step {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (w : LockWord) (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (code : Loaded config.ms.mem 0x98fc0 waitBytes) (rip : core.core.rip = 0x98fd0)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (two : core.core.read .rax = 2)
    (old : config.ms.mem.readBytes (core.core.read .rdi).toNat 4 = some w.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .rdi).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses exchange core.core 2)) :
    ∃ after : Memory,
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (exchanged core w) }
          ms := { config.ms with mem := after } } ∧
      config.ms.mem.writeBytes (core.core.read .rdi).toNat LockWord.contended.bytes =
        some after ∧
      after.readBytes (core.core.read .rdi).toNat 4 = some LockWord.contended.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .rdi).toNat 4 :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.exchange_process_step
    w live selected running code rip primitive contract two old writable empty accesses

/-- The exchange of 2 against the ghost-owned lock: afterwards the word is `contended` and
represents `exchangeLock tid w lock`. Reading `unlocked` is the acquire; reading `locked` or
`contended` is a failure to acquire that leaves the owner unchanged. -/
theorem exchange_refines {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (w : LockWord) (lock : Lock) (represents : Represents w lock)
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (code : Loaded config.ms.mem 0x98fc0 waitBytes) (rip : core.core.rip = 0x98fd0)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (two : core.core.read .rax = 2)
    (old : config.ms.mem.readBytes (core.core.read .rdi).toNat 4 = some w.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .rdi).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses exchange core.core 2)) :
    ∃ after : Memory,
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (exchanged core w) }
          ms := { config.ms with mem := after } } ∧
      after.readBytes (core.core.read .rdi).toNat 4 = some LockWord.contended.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .rdi).toNat 4 ∧
      Represents .contended (exchangeLock tid w lock) ∧
      (w = .unlocked → Acquire tid lock (exchangeLock tid w lock)) ∧
      (w ≠ .unlocked → exchangeLock tid w lock = lock ∧ ∃ owner, lock = .held owner) :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.exchange_refines
    w lock represents live selected running code rip primitive contract two old writable empty accesses

/-- After an exchange that read `unlocked`, `test eax, eax; je` reaches the helper's only `ret`,
still with RDI and RSP. -/
theorem exchanged_acquired {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fd0) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (exchanged core .unlocked)) (runAt config tid thread next) ∧
      next.core.rip = 0x99010 ∧ next.core.read .rax = 0 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.core.read .rsp = core.core.read .rsp ∧
      next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.exchanged_acquired
    live code plain empty rip

/-- After an exchange that read `locked` or `contended`, `test eax, eax; je` falls through to
the wait set-up. -/
theorem exchanged_busy {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core} {w : LockWord}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fd0) (busy : w ≠ .unlocked) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (exchanged core w)) (runAt config tid thread next) ∧
      next.core.rip = 0x98fd6 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.exchanged_busy
    live code plain empty rip busy

/-! ## Waiting -/

/-- The wait set-up: `nop; xor r10d, r10d; mov edx, 2; mov esi, 0x80; mov eax, 0xca` ends at the
`syscall` with the arguments of `futex(rdi, FUTEX_WAIT_PRIVATE, 2, NULL)`. -/
theorem wait_setup {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fd6) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fe9 ∧ next.core.read .rax = 0xca ∧ next.core.read .rsi = 0x80 ∧
      next.core.read .rdx = 2 ∧ next.core.read .r10 = 0 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.wait_setup
    live code plain empty rip

/-- **Compare-and-block.** At the wait `syscall`, if the shared word is 2 at that step, the
thread blocks on it in one atomic step; when resumed with `v` it continues at `0x98feb` with RAX
`v`. -/
theorem futex_wait_blocks {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (code : Loaded config.ms.mem 0x98fc0 waitBytes) (rip : core.core.rip = 0x98fe9)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (rax : core.core.read .rax = 0xca) (rsi : core.core.read .rsi = 0x80)
    (rdx : core.core.read .rdx = 2) (aligned : (core.core.read .rdi).toNat % 4 = 0)
    (empty : config.ms.buf tid = [])
    (word : config.ms.mem.readBytes (core.core.read .rdi).toNat 4 =
      some LockWord.contended.bytes) :
    ∃ resume : Word → Core,
      MtProc env tso primitives base config
        (waitAt config tid thread (core.core.read .rdi).toNat resume) ∧
      ResumesAt core 0x98feb resume :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.futex_wait_blocks
    live selected running code rip primitive contract rax rsi rdx aligned empty word

/-- At the wait `syscall`, if the shared word is not 2 at that step, the call returns `-EAGAIN`
at `0x98feb` without blocking. -/
theorem futex_wait_again {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    {bytes : List Byte}
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (code : Loaded config.ms.mem 0x98fc0 waitBytes) (rip : core.core.rip = 0x98fe9)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (rax : core.core.read .rax = 0xca) (rsi : core.core.read .rsi = 0x80)
    (rdx : core.core.read .rdx = 2) (aligned : (core.core.read .rdi).toNat % 4 = 0)
    (empty : config.ms.buf tid = [])
    (word : config.ms.mem.readBytes (core.core.read .rdi).toNat 4 = some bytes)
    (changed : bytes ≠ LockWord.contended.bytes) :
    ∃ resume : Word → Core,
      MtProc env tso primitives base config
        (runAt config tid thread (resume Silmaril.Process.Mt.errAgain)) ∧
      ResumesAt core 0x98feb resume :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.futex_wait_again
    live selected running code rip primitive contract rax rsi rdx aligned empty word changed

/-- A blocked waiter may resume with 0 at any step (a spurious wake-up), whatever the word
holds. -/
theorem waiter_spurious {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core}
    {address : Nat} {resume : Word → Core} (live : config.Live (mtX env)) :
    MtProc env tso primitives base (waitAt config tid thread address resume)
      (runAt config tid thread (resume 0)) :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.waiter_spurious
    live

/-- Resumed with 0 (woken or spurious): `cmp rax, -4096; jbe` and `mov eax, 2` go back to the
exchange. A wake-up is never taken as ownership. -/
theorem woken_retries {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98feb) (rax : core.core.read .rax = 0) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.woken_retries
    live code plain empty rip rax

/-- Resumed with `-EAGAIN`: back to the exchange with EAX 2. -/
theorem again_retries {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98feb) (rax : core.core.read .rax = Silmaril.Process.Mt.errAgain) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.again_retries
    live code plain empty rip rax

/-- Resumed with `-EINTR` (a signal; never produced by the process model): back to the exchange
with EAX 2. -/
theorem interrupted_retries {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98feb) (rax : core.core.read .rax = errIntr) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.interrupted_retries
    live code plain empty rip rax

/-! ## Releasing and waking -/

/-- **The release's wake decision.** After the release exchange (`MallocArenaLock.ProcessStep.release_process_step`) read `w`, `cmp edx, 1; jg`
goes to the wake call (`0xada28`) exactly when `w` is `contended`, and past it (`0xad80c`)
otherwise. -/
theorem release_decides {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) {w : LockWord}
    (code : Loaded config.ms.mem 0xad803 wakeDecisionBytes)
    (plain : Plain env config.ms.mem mallocPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0xad7ff) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (released core w)) (runAt config tid thread next) ∧
      next.core.rip = (if wakes w then 0xada28 else 0xad80c) ∧
      next.core.read .r12 = core.core.read .r12 ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.release_decides
    live code plain empty rip

/-- The wake helper up to its `syscall`: the arguments of `futex(rdi, FUTEX_WAKE_PRIVATE, 1,
NULL)`. -/
theorem wake_setup {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env))
    (code : Loaded config.ms.mem 0x99080 wakeBytes)
    (plain : Plain env config.ms.mem wakePlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x99080) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x99096 ∧ next.core.read .rax = 0xca ∧ next.core.read .rsi = 0x81 ∧
      next.core.read .rdx = 1 ∧ next.core.read .r10 = 0 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.wake_setup
    live code plain empty rip

/-- At the wake `syscall`, the thread wakes any list `woken` of at most one waiter on the word
(possibly none) and continues at `0x99098` with RAX the number woken. Each woken thread resumes
with 0. -/
theorem futex_wake {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    {woken : List Nat}
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (code : Loaded config.ms.mem 0x99080 wakeBytes) (rip : core.core.rip = 0x99096)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (rax : core.core.read .rax = 0xca) (rsi : core.core.read .rsi = 0x81)
    (rdx : core.core.read .rdx = 1) (aligned : (core.core.read .rdi).toNat % 4 = 0)
    (empty : config.ms.buf tid = [])
    (wakes : Silmaril.Process.Mt.Wakes config.th (core.core.read .rdi).toNat 1 woken) :
    ∃ resume : Word → Core,
      MtProc env tso primitives base config
        { config with
          th := setTh (Silmaril.Process.Mt.wakeAll config.th woken) tid
            { thread with st := .run (resume (BitVec.ofNat 64 woken.length)) } } ∧
      ResumesAt core 0x99098 resume :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.futex_wake
    live selected running code rip primitive contract rax rsi rdx aligned empty wakes

/-! ## The fast/slow join in `__libc_malloc` -/

/-- **Failure to acquire on the fast path.** The fast path's `lock cmpxchg [r12], edx` with EAX
0 on a word `w` that is `locked` or `contended` takes one `MtProc` step that leaves the word `w`
(the locked instruction writes it back), puts `w` in EAX and clears ZF. The abstract lock is
unchanged. -/
theorem acquire_fails_process_step {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (w : LockWord) (busy : w ≠ .unlocked)
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (loaded : Loaded config.ms.mem core.core.rip acquireBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (zero : core.core.read .rax = 0)
    (old : config.ms.mem.readBytes (core.core.read .r12).toNat 4 = some w.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .r12).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses acquire core.core 6)) :
    ∃ after : Memory,
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (failedAcquire core w) }
          ms := { config.ms with mem := after } } ∧
      after.readBytes (core.core.read .r12).toNat 4 = some w.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.acquire_fails_process_step
    w busy live selected running loaded primitive contract zero old writable empty accesses

/-- After the failed fast acquire, `jne` goes to the slow call and `mov rdi, r12` passes the
arena word to `__lll_lock_wait_private`. (The `call` itself pushes a return address: a buffered
store under TSO, not covered here.) -/
theorem failed_to_slow_call {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) {w : LockWord} (busy : w ≠ .unlocked)
    (code : Loaded config.ms.mem 0xad7e3 lockBranchBytes)
    (callCode : Loaded config.ms.mem 0xada18 slowCallBytes)
    (plain : Plain env config.ms.mem mallocPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0xad7dd) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (failedAcquire core w)) (runAt config tid thread next) ∧
      next.core.rip = 0xada1b ∧ next.core.read .rdi = core.core.read .r12 ∧
      next.core.read .r12 = core.core.read .r12 ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.failed_to_slow_call
    live busy code callCode plain empty rip

/-- After the fast acquire (`MallocArenaLock.ProcessStep.acquire_process_step`), `jne` falls through to the join at `0xad7e9`. -/
theorem fast_join {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env))
    (code : Loaded config.ms.mem 0xad7e3 lockBranchBytes)
    (plain : Plain env config.ms.mem mallocPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0xad7dd) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (acquired core)) (runAt config tid thread next) ∧
      next.core.rip = 0xad7e9 ∧ next.core.read .r12 = core.core.read .r12 ∧
      next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.fast_join
    live code plain empty rip

/-- After the helper acquired, its `ret` (with the call's return address on the stack) and the
`jmp` at `0xada20` reach the same join at `0xad7e9`, R12 unchanged. -/
theorem slow_join {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env))
    (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (callCode : Loaded config.ms.mem 0xada18 slowCallBytes)
    (plain : Plain env config.ms.mem waitPlainSites)
    (mallocPlain : Plain env config.ms.mem mallocPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x99010)
    (slot : config.ms.mem.readBytes (core.core.read .rsp).toNat 8 =
      some (encodeWords [BitVec.ofNat 64 slowReturnAddress])) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0xad7e9 ∧ next.core.read .rsp = core.core.read .rsp + 8 ∧
      next.core.read .r12 = core.core.read .r12 ∧ next.xmm = core.xmm :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.slow_join
    live code callCode plain mallocPlain empty rip slot

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep

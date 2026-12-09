module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.Defs
import Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep

/-! # One TSO process step at each `__libc_malloc` arena lock site

Each theorem starts at an already reached site, with the thread running, the
site's bytes mapped executable at RIP, and the environment supplying no
primitive or library contract there and the decoded locked access. The
issuer's store buffer must be empty, which a locked instruction requires
under TSO anyway. Reaching the site, R12 holding the thread's arena, and the
arena's mapping and initialization are not established here.
-/

public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (MtCfg MtStep PrimTable Base TRec TsoS setTh tso)
open Silmaril.Process.Mt.X86 (Env Core mtX MtProc)
open Silmaril.X86
open Silmaril.X86.Ext

/-- The acquire's flags make the following `jne` fall through. -/
theorem acquired_zero (core : Core) : (acquired core).core.flags.zero = some true := by
  rfl

/-- **The acquire step.** A running thread at the mapped `lock cmpxchg` with
EAX 0, EDX 1, an unlocked arena word at R12, a drained store buffer and the
decoded locked access takes one `MtProc` step: the word becomes 1, ZF is set,
RIP advances by six, and backing changes only inside that dword. -/
theorem acquire_process_step {γ : Type} (env : Env γ) (primitives : PrimTable γ)
    (base : Base γ) (tid : Nat) (config : MtCfg Core γ TsoS) (thread : TRec Core) (core : Core)
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (loaded : Loaded config.ms.mem core.core.rip acquireBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (zero : core.core.read .rax = 0) (one : core.core.read .rdx = 1)
    (old : config.ms.mem.readBytes (core.core.read .r12).toNat 4 = some LockWord.unlocked.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .r12).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses acquire core.core 6)) :
    ∃ after : Memory,
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (acquired core) }
          ms := { config.ms with mem := after } } ∧
      config.ms.mem.writeBytes (core.core.read .r12).toNat LockWord.locked.bytes = some after ∧
      after.readBytes (core.core.read .r12).toNat 4 = some LockWord.locked.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.acquire_process_step env
    primitives base tid config thread core live selected running loaded primitive contract zero
    one old writable empty accesses

/-- **The release step.** A running thread at the mapped `xchg` with EDX 0
and any lock word `w` at R12 takes one `MtProc` step: the word becomes 0, RDX
holds `w`, RIP advances by four, and backing changes only inside that dword.
Whether the following `cmp edx, 1; jg` then wakes a waiter is not covered. -/
theorem release_process_step {γ : Type} (env : Env γ) (primitives : PrimTable γ)
    (base : Base γ) (tid : Nat) (config : MtCfg Core γ TsoS) (thread : TRec Core) (core : Core)
    (w : LockWord)
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (loaded : Loaded config.ms.mem core.core.rip releaseBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (clear : core.core.read .rdx = 0)
    (old : config.ms.mem.readBytes (core.core.read .r12).toNat 4 = some w.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .r12).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses release core.core 4)) :
    ∃ after : Memory,
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (released core w) }
          ms := { config.ms with mem := after } } ∧
      config.ms.mem.writeBytes (core.core.read .r12).toNat LockWord.unlocked.bytes =
        some after ∧
      after.readBytes (core.core.read .r12).toNat 4 = some LockWord.unlocked.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.release_process_step env
    primitives base tid config thread core w live selected running loaded primitive contract clear
    old writable empty accesses

/-- The acquire step, read against the abstract arena lock: an unlocked word
represents a free lock; afterwards the word is `locked` and represents the
lock held by the stepping thread. -/
theorem acquire_refines {γ : Type} (env : Env γ) (primitives : PrimTable γ)
    (base : Base γ) (tid : Nat) (config : MtCfg Core γ TsoS) (thread : TRec Core) (core : Core)
    (lock : Lock) (represents : Represents .unlocked lock)
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (loaded : Loaded config.ms.mem core.core.rip acquireBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (zero : core.core.read .rax = 0) (one : core.core.read .rdx = 1)
    (old : config.ms.mem.readBytes (core.core.read .r12).toNat 4 = some LockWord.unlocked.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .r12).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses acquire core.core 6)) :
    ∃ (after : Memory) (lock' : Lock),
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (acquired core) }
          ms := { config.ms with mem := after } } ∧
      after.readBytes (core.core.read .r12).toNat 4 = some LockWord.locked.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 ∧
      Acquire tid lock lock' ∧ Represents .locked lock' :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.acquire_refines env
    primitives base tid config thread core lock represents live selected running loaded primitive
    contract zero one old writable empty accesses

/-- The release step, read against the abstract arena lock, for a word that
represents the lock held by the stepping thread (the owner is ghost: the word
names none). Afterwards the word is `unlocked` and represents a free lock. -/
theorem release_refines {γ : Type} (env : Env γ) (primitives : PrimTable γ)
    (base : Base γ) (tid : Nat) (config : MtCfg Core γ TsoS) (thread : TRec Core) (core : Core)
    (w : LockWord) (represents : Represents w (.held tid))
    (live : config.Live (mtX env)) (selected : config.th tid = some thread)
    (running : thread.st = .run core)
    (loaded : Loaded config.ms.mem core.core.rip releaseBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (clear : core.core.read .rdx = 0)
    (old : config.ms.mem.readBytes (core.core.read .r12).toNat 4 = some w.bytes)
    (writable : config.ms.mem.Permitted .write (core.core.read .r12).toNat 4)
    (empty : config.ms.buf tid = [])
    (accesses : env.acc core config.ms.mem = some (MemEvent.atomic9Accesses release core.core 4)) :
    ∃ after : Memory,
      MtProc env tso primitives base config
        { config with
          th := setTh config.th tid { thread with st := .run (released core w) }
          ms := { config.ms with mem := after } } ∧
      after.readBytes (core.core.read .r12).toNat 4 = some LockWord.unlocked.bytes ∧
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 ∧
      w ≠ .unlocked ∧ Release tid (.held tid) .free ∧ Represents .unlocked .free :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.release_refines env
    primitives base tid config thread core w represents live selected running loaded primitive
    contract clear old writable empty accesses

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep

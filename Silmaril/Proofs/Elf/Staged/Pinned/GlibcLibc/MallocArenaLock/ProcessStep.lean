module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.Defs
import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Thms
import Silmaril.X86.Str9FsXN.Thms

public section

namespace Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (MtCfg MtStep PrimTable Base TRec TsoS setTh tso)
open Silmaril.X86
open Silmaril.X86.Ext

private def listedAcquire : Str9FsXN.Instr :=
  .base (.base (.new (.atomic (.cmpxchg .d true (.mem (Mem.ofReg .r12 none 0)) .rdx))))

private def listedRelease : Str9FsXN.Instr :=
  .base (.base (.new (.atomic (.xchg .d (.mem (Mem.ofReg .r12 none 0)) .rdx))))

/-- A permitted write of a dword makes exactly that dword readable back,
when the dword was readable before. -/
theorem readBytes_of_writeBytes {before after : Memory} {address : Nat} {bytes : List Byte}
    (readable : before.Permitted .read address bytes.length)
    (written : before.writeBytes address bytes = some after) :
    after.readBytes address bytes.length = some bytes := by
  have frame := Memory.writeBytes_writesOnly written
  have regions : after.regions = before.regions := frame.1
  have permitted : after.checkSpan .read address bytes.length = true := by
    have same : after.checkSpan .read address bytes.length =
        before.checkSpan .read address bytes.length := by
      simp only [Memory.checkSpan, Memory.permits, regions]
    rw [same]
    exact readable
  have backing : ∀ (offset : Nat) (rest : List Byte), offset + rest.length = bytes.length →
      rest = bytes.drop offset →
      Memory.readBacking after.bytes (address + offset) rest.length = some rest := by
    intro offset rest
    induction rest generalizing offset with
    | nil => intro _ _; rfl
    | cons byte rest ih =>
      intro length dropped
      have bound : offset < bytes.length := by simp at length; omega
      have head : bytes[offset] = byte := by
        have := congrArg List.head? dropped
        simp [List.head?_drop, List.getElem?_eq_getElem bound] at this
        exact this.symm
      have tail : rest = bytes.drop (offset + 1) := by
        have := congrArg List.tail dropped
        simpa [List.tail_drop] using this
      have next := ih (offset + 1) (by simp at length; omega) tail
      simp only [List.length_cons, Memory.readBacking]
      rw [Memory.writeBytes_get written offset bound, head, show address + offset + 1 =
        address + (offset + 1) by omega, next]
      rfl
  have whole := backing 0 bytes (by simp) (by simp)
  simp only [Nat.add_zero] at whole
  unfold Memory.readBytes Memory.readWith
  rw [ite_eq_left permitted, whole]

/-! ## Acquire: `lock cmpxchg [r12], edx` with EAX 0, EDX 1 and an unlocked word -/

theorem acquire_dispatch {γ : Type} (env : Silmaril.Process.Mt.X86.Env γ) (tid : Nat)
    (ghost : γ) (core : Silmaril.Process.Mt.X86.Core) (before : Memory)
    (loaded : Loaded before core.core.rip acquireBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (zero : core.core.read .rax = 0) (one : core.core.read .rdx = 1)
    (old : before.readBytes (core.core.read .r12).toNat 4 = some LockWord.unlocked.bytes)
    (writable : before.Permitted .write (core.core.read .r12).toNat 4) :
    ∃ after,
      before.writeBytes (core.core.read .r12).toNat LockWord.locked.bytes = some after ∧
      Silmaril.Process.Mt.X86.step env tid core before ghost
        (.step (acquired core) (env.acc core before) after) ∧
      before.WritesOnly after (core.core.read .r12).toNat 4 := by
  let address := (core.core.read .r12).toNat
  let after := { before with bytes := Memory.install before.bytes address LockWord.locked.bytes }
  have written : before.writeBytes address LockWord.locked.bytes = some after := by
    unfold Memory.writeBytes
    change before.checkSpan .write address LockWord.locked.bytes.length = true at writable
    rw [ite_eq_left writable]
  have read : loadN before (core.core.read .r12) 4 = some 0 := by
    simp [loadN, old, LockWord.bytes, LockWord.val]
    rfl
  have exec : Str9FsXN.exec listedAcquire core.core before 6 = .ok (acquired core).core after := by
    change Atomic9.exec acquire core.core before 6 = .ok (acquired core).core after
    simp [acquire, Atomic9.exec, Atomic9.execNew, Atomic9.cmpxchgStep, readRM,
      writeRM, Mem.ofReg, Mem.addr, Sz.bytes, Sz.read, zero, one, read, retire,
      acquired]
    rw [show storeN before (core.core.read .r12) 4 1#64 = some after from written]
    rfl
  have actual : Str9FsXN.step ⟨⟨core.core, before⟩, core.xmm⟩ =
      some ⟨⟨(acquired core).core, after⟩, core.xmm⟩ :=
    Str9FsXN.step_of_listed (o := 0) (l := 6) loaded (by simp) (by decide) (by decide +kernel) exec
  have fetched : before.fetchBytes core.core.rip.toNat 6 = some acquireBytes := loaded
  have noSyscall : before.fetchBytes core.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := by
    have head2 := Memory.readWith_sub_range (offset := 0) (len := 2) fetched
      (by decide) (by decide)
    simp only [Nat.add_zero] at head2
    change before.fetchBytes core.core.rip.toNat 2 ≠ _
    unfold Memory.fetchBytes
    rw [head2]
    decide
  refine ⟨after, written, ?_, Memory.writeBytes_writesOnly written⟩
  simp [Silmaril.Process.Mt.X86.step, primitive, contract, noSyscall, actual, acquired]


/-- On a drained issuer, the decoded locked access commits the acquire to shared backing. -/
theorem acquire_process_commit {γ : Type} (env : Silmaril.Process.Mt.X86.Env γ) (tid : Nat)
    (ghost : γ) (core : Silmaril.Process.Mt.X86.Core) (initial : TsoS)
    (loaded : Loaded initial.mem core.core.rip acquireBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (zero : core.core.read .rax = 0) (one : core.core.read .rdx = 1)
    (old : initial.mem.readBytes (core.core.read .r12).toNat 4 = some LockWord.unlocked.bytes)
    (writable : initial.mem.Permitted .write (core.core.read .r12).toNat 4)
    (empty : initial.buf tid = [])
    (accesses : env.acc core initial.mem = some (MemEvent.atomic9Accesses acquire core.core 6)) :
    ∃ after : Memory,
      Silmaril.Process.Mt.X86.step env tid core (tso.view initial tid) ghost
        (.step (acquired core) (some (MemEvent.atomic9Accesses acquire core.core 6)) after) ∧
      tso.user tid (some (MemEvent.atomic9Accesses acquire core.core 6))
        initial after { initial with mem := after } ∧
      initial.mem.writeBytes (core.core.read .r12).toNat LockWord.locked.bytes = some after ∧
      initial.mem.WritesOnly after (core.core.read .r12).toNat 4 := by
  have shared : tso.view initial tid = initial.mem := tso.view_synced empty
  obtain ⟨after, written, dispatched, frame⟩ := acquire_dispatch env tid ghost core initial.mem
    loaded primitive contract zero one old writable
  rw [accesses] at dispatched
  refine ⟨after, ?_, ?_, written, frame⟩
  · rw [shared]
    exact dispatched
  · rw [acquireAccess]
    exact ⟨frame.1, empty, rfl⟩

open Silmaril.Process.Mt.X86 (Env Core mtX MtProc)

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
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 := by
  obtain ⟨after, step, commit, written, frame⟩ :=
    acquire_process_commit env tid config.g core config.ms loaded primitive contract
      zero one old writable empty accesses
  have readable : config.ms.mem.Permitted .read (core.core.read .r12).toNat 4 := by
    unfold Memory.readBytes Memory.readWith at old
    split at old
    · assumption
    · contradiction
  exact ⟨after, MtStep.user live selected running step commit, written,
    readBytes_of_writeBytes readable written, frame⟩

/-! ## Release: `xchg [r12], edx` with EDX 0 and a held word -/

private theorem loadWord (memory : Memory) (address : Word) (w : LockWord)
    (old : memory.readBytes address.toNat 4 = some w.bytes) :
    loadN memory address 4 = some (BitVec.ofNat 64 w.val) := by
  cases w <;> simp [loadN, old, LockWord.bytes, LockWord.val] <;> rfl

theorem release_dispatch {γ : Type} (env : Silmaril.Process.Mt.X86.Env γ) (tid : Nat)
    (ghost : γ) (core : Silmaril.Process.Mt.X86.Core) (before : Memory) (w : LockWord)
    (loaded : Loaded before core.core.rip releaseBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (clear : core.core.read .rdx = 0)
    (old : before.readBytes (core.core.read .r12).toNat 4 = some w.bytes)
    (writable : before.Permitted .write (core.core.read .r12).toNat 4) :
    ∃ after,
      before.writeBytes (core.core.read .r12).toNat LockWord.unlocked.bytes = some after ∧
      Silmaril.Process.Mt.X86.step env tid core before ghost
        (.step (released core w) (env.acc core before) after) ∧
      before.WritesOnly after (core.core.read .r12).toNat 4 := by
  let address := (core.core.read .r12).toNat
  let after := { before with
    bytes := Memory.install before.bytes address LockWord.unlocked.bytes }
  have written : before.writeBytes address LockWord.unlocked.bytes = some after := by
    unfold Memory.writeBytes
    change before.checkSpan .write address LockWord.unlocked.bytes.length = true
      at writable
    rw [ite_eq_left writable]
  have read := loadWord before (core.core.read .r12) w old
  have exec : Str9FsXN.exec listedRelease core.core before 4 = .ok (released core w).core after := by
    change Atomic9.exec release core.core before 4 = .ok (released core w).core after
    simp [release, Atomic9.exec, Atomic9.execNew, Atomic9.xchgStep, readRM,
      writeRM, Mem.ofReg, Mem.addr, Sz.bytes, Sz.read, Sz.write, clear, read, retire, released]
    rw [show storeN before (core.core.read .r12) 4 0#64 = some after from written]
    cases w <;> rfl
  have actual : Str9FsXN.step ⟨⟨core.core, before⟩, core.xmm⟩ =
      some ⟨⟨(released core w).core, after⟩, core.xmm⟩ :=
    Str9FsXN.step_of_listed (o := 0) (l := 4) loaded (by simp) (by decide) (by decide +kernel) exec
  have fetched : before.fetchBytes core.core.rip.toNat 4 = some releaseBytes := loaded
  have noSyscall : before.fetchBytes core.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := by
    have head2 := Memory.readWith_sub_range (offset := 0) (len := 2) fetched
      (by decide) (by decide)
    simp only [Nat.add_zero] at head2
    unfold Memory.fetchBytes
    rw [head2]
    decide
  refine ⟨after, written, ?_, Memory.writeBytes_writesOnly written⟩
  simp [Silmaril.Process.Mt.X86.step, primitive, contract, noSyscall, actual, released]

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
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 := by
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  obtain ⟨after, written, dispatched, frame⟩ := release_dispatch env tid config.g core
    config.ms.mem w loaded primitive contract clear old writable
  rw [accesses] at dispatched
  have readable : config.ms.mem.Permitted .read (core.core.read .r12).toNat 4 := by
    unfold Memory.readBytes Memory.readWith at old
    split at old
    · assumption
    · contradiction
  have step : Silmaril.Process.Mt.X86.step env tid core (tso.view config.ms tid) config.g
      (.step (released core w) (some (MemEvent.atomic9Accesses release core.core 4)) after) := by
    rw [shared]
    exact dispatched
  have commit : tso.user tid (some (MemEvent.atomic9Accesses release core.core 4))
      config.ms after { config.ms with mem := after } := by
    rw [releaseAccess]
    exact ⟨frame.1, empty, rfl⟩
  exact ⟨after, MtStep.user live selected running step commit, written,
    readBytes_of_writeBytes readable written, frame⟩

/-! ## Against the abstract arena lock -/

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
      Acquire tid lock lock' ∧ Represents .locked lock' := by
  obtain ⟨after, step, _, readBack, frame⟩ := acquire_process_step env primitives base tid config
    thread core live selected running loaded primitive contract zero one old writable empty
    accesses
  cases lock with
  | free => exact ⟨after, .held tid, step, readBack, frame, .free, trivial⟩
  | held _ => exact represents.elim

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
      w ≠ .unlocked ∧ Release tid (.held tid) .free ∧ Represents .unlocked .free := by
  obtain ⟨after, step, _, readBack, frame⟩ := release_process_step env primitives base tid config
    thread core w live selected running loaded primitive contract clear old writable empty
    accesses
  refine ⟨after, step, readBack, frame, ?_, .held, trivial⟩
  rintro rfl
  exact represents.elim

end Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep

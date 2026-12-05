module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.Defs
import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.Thms
import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Thms
import Silmaril.X86.Str9FsXN.Thms
import Silmaril.X86.Ext.Lemmas

public section

namespace Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (MtCfg MtStep MtReach PrimTable Base TRec TsoS setTh tso upd)
open Silmaril.Process.Mt.X86 (Env Core mtX MtProc)
open Silmaril.X86
open Silmaril.X86.Ext
open Silmaril.Machine.LittleEndian (encodeWords)

/-! ## Threads of a configuration -/

theorem runAt_selected {γ : Type} (config : MtCfg Core γ TsoS) (tid : Nat) (thread : TRec Core)
    (core : Core) : (runAt config tid thread core).th tid = some { thread with st := .run core } := by
  simp [runAt, setTh, upd]

theorem runAt_runAt {γ : Type} (config : MtCfg Core γ TsoS) (tid : Nat) (thread : TRec Core)
    (first second : Core) :
    runAt (runAt config tid thread first) tid { thread with st := .run first } second =
      runAt config tid thread second := by
  simp only [runAt, setTh]
  congr 1
  funext t
  simp only [upd]
  split <;> rfl

theorem runAt_self {γ : Type} {config : MtCfg Core γ TsoS} {tid : Nat} {thread : TRec Core}
    {core : Core} (selected : config.th tid = some thread) (running : thread.st = .run core) :
    runAt config tid thread core = config := by
  rcases config with ⟨th, ms, ps, g, mt, status⟩
  simp only [runAt, setTh, MtCfg.mk.injEq, and_true]
  funext t
  simp only [upd]
  split
  · subst t
    change th tid = some thread at selected
    rw [selected]
    rcases thread with ⟨st, ctid⟩
    simp_all
  · rfl

/-! ## A plain step that writes nothing -/

/-- Under TSO with a drained issuer, a step with no write commits with the
shared state unchanged. -/
theorem commit_noWrites {state : TsoS} {tid : Nat} {events : Option (List MemEvent.Event)}
    (empty : state.buf tid = []) (quiet : NoWrites events) :
    tso.user tid events state state.mem state := by
  refine ⟨rfl, ?_⟩
  cases events with
  | none => exact ⟨empty, rfl⟩
  | some events =>
    have none : Silmaril.Process.Mt.writesOf events state.mem = [] := by
      unfold Silmaril.Process.Mt.writesOf
      rw [List.filterMap_eq_nil_iff]
      intro event mem
      simp [quiet event mem]
    change (if Silmaril.Process.Mt.barrier events then _ else _)
    split
    · exact ⟨empty, rfl⟩
    · rcases state with ⟨mem, buf⟩
      simp only [none, List.append_nil, TsoS.mk.injEq, true_and]
      funext t
      simp only [upd]
      split
      · next same => subst same; rfl
      · rfl

/-- One plain instruction from the listing that writes no memory: a process
step of the running thread that changes only its core. -/
theorem listed_step {γ : Type} (env : Env γ) (primitives : PrimTable γ) (base : Base γ)
    (tid : Nat) (config : MtCfg Core γ TsoS) (thread : TRec Core) (core next : Core)
    {origin : Word} {code : List Byte} {o l : Nat} {i : Str9FsXN.Instr}
    (live : config.Live (mtX env))
    (loaded : Loaded config.ms.mem origin code)
    (rip : core.core.rip = origin + BitVec.ofNat 64 o) (fit : o + l ≤ code.length)
    (one : o + 1 ≤ code.length)
    (notSyscall : (code.drop o).take 1 ≠ [0x0F] ∨
      (o + 2 ≤ code.length ∧ (code.drop o).take 2 ≠ Silmaril.Process.Mt.X86.syscallBytes))
    (decoded : Str9FsXN.decode ((code.drop o).take l) = some (i, l))
    (exec : Str9FsXN.exec i core.core config.ms.mem l = .ok next.core config.ms.mem)
    (keep : next.xmm = core.xmm)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (empty : config.ms.buf tid = [])
    (quiet : NoWrites (env.acc core config.ms.mem)) :
    MtProc env tso primitives base (runAt config tid thread core)
      (runAt config tid thread next) := by
  have actual : Str9FsXN.step ⟨⟨core.core, config.ms.mem⟩, core.xmm⟩ =
      some ⟨⟨next.core, config.ms.mem⟩, next.xmm⟩ := by
    rw [keep]
    exact Str9FsXN.step_of_listed (x := ⟨⟨core.core, config.ms.mem⟩, core.xmm⟩) loaded rip fit
      decoded exec
  have fetched : config.ms.mem.fetchBytes core.core.rip.toNat 1 = some ((code.drop o).take 1) := by
    have at' : core.core.rip.toNat = origin.toNat + o := by
      rw [rip]; exact loaded.toNat_add (by omega)
    rw [at']
    exact loaded.fetchBytes_sub (by omega) one
  have at' : core.core.rip.toNat = origin.toNat + o := by
    rw [rip]; exact loaded.toNat_add (by omega)
  have noSyscall : config.ms.mem.fetchBytes core.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := by
    intro both
    rcases notSyscall with first | ⟨two, pair⟩
    · have head := Memory.readWith_sub_range (offset := 0) (len := 1) both (by decide) (by decide)
      simp only [Nat.add_zero] at head
      change config.ms.mem.fetchBytes core.core.rip.toNat 1 = some [0x0F] at head
      rw [fetched] at head
      exact first (Option.some.inj head)
    · have whole : config.ms.mem.fetchBytes core.core.rip.toNat 2 = some ((code.drop o).take 2) := by
        rw [at']
        exact loaded.fetchBytes_sub (by omega) two
      rw [whole] at both
      exact pair (Option.some.inj both)
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  have stepped : Silmaril.Process.Mt.X86.step env tid core (tso.view config.ms tid) config.g
      (.step next (env.acc core config.ms.mem) config.ms.mem) := by
    rw [shared]
    simp only [Silmaril.Process.Mt.X86.step, primitive, contract, noSyscall, ite_false, actual]
  have step := MtStep.user (U := mtX env) (M := tso) (P := primitives) (base := base)
    (C := runAt config tid thread core) live (runAt_selected config tid thread core) rfl
    stepped (commit_noWrites empty quiet)
  have same := runAt_runAt config tid thread core next
  simp only [runAt] at step same ⊢
  rw [← same]
  exact step


/-- A plain `Ext` form, as the listing decoder returns it. -/
def wrapN (i : Ext.Instr) : Str9FsXN.Instr := .base (.base (.str9 (.ext9 (.ext8 (.base i)))))

/-- One plain `Ext` instruction at a site where `Plain` holds. -/
theorem plain_step {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core} {next : State}
    {origin : Word} {code : List Byte} {sites : List Nat} (o l : Nat) (i : Ext.Instr)
    (live : config.Live (mtX env)) (loaded : Loaded config.ms.mem origin code)
    (plain : Plain env config.ms.mem sites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = origin + BitVec.ofNat 64 o)
    (site : (origin + BitVec.ofNat 64 o).toNat ∈ sites)
    (fit : o + l ≤ code.length) (one : o + 1 ≤ code.length)
    (notSyscall : (code.drop o).take 1 ≠ [0x0F] ∨
      (o + 2 ≤ code.length ∧ (code.drop o).take 2 ≠ Silmaril.Process.Mt.X86.syscallBytes))
    (decoded : Str9FsXN.decode ((code.drop o).take l) = some (wrapN i, l))
    (exec : Ext.exec i core.core config.ms.mem l = .ok next config.ms.mem) :
    MtProc env tso primitives base (runAt config tid thread core)
      (runAt config tid thread ⟨next, core.xmm⟩) := by
  obtain ⟨primitive, contract, quiet⟩ := plain core (by rw [rip]; exact site)
  have exec' : Str9FsXN.exec (wrapN i) core.core config.ms.mem l = .ok next config.ms.mem := exec
  exact listed_step env primitives base tid config thread core ⟨next, core.xmm⟩ live loaded rip
    fit one notSyscall decoded exec' rfl primitive contract empty quiet

theorem xor_self_result {n : Nat} (x : BitVec n) : AluOp.resultN .xor x x = 0 := by
  simp [AluOp.resultN]

/-! ## The wait helper: setting up `FUTEX_WAIT_PRIVATE` -/

theorem wait_setup {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fd6) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fe9 ∧ next.core.read .rax = 0xca ∧ next.core.read .rsi = 0x80 ∧
      next.core.read .rdx = 2 ∧ next.core.read .r10 = 0 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0x16 1 (.nop 0) live code plain empty
    (by rw [rip]; decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (exec_nop ..))
  have r := r.tail (plain_step 0x17 3 (.alu .d .xor (.reg .r10) .r10) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (exec_alu_reg (h := by decide) ..))
  have r := r.tail (plain_step 0x1a 5 (.movI32 .rdx 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (exec_movI32 ..))
  have r := r.tail (plain_step 0x1f 5 (.movI32 .rsi 0x80) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (exec_movI32 ..))
  have r := r.tail (plain_step 0x24 5 (.movI32 .rax 0xca) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (exec_movI32 ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · simp only [rip]
    decide
  · exact (congrArg (BitVec.setWidth 64) (xor_self_result _)).trans
      (show BitVec.setWidth 64 (0 : BitVec 32) = 0 by decide)

/-! ## After the exchange: return, or go on to wait -/

theorem exchanged_rax (core : Core) (w : LockWord) :
    Sz.d.read (exchanged core w).core .rax = BitVec.ofNat 32 w.val := by
  cases w <;> rfl

/-- The exchange read `unlocked`: `test eax, eax; je` reaches the helper's `ret`. -/
theorem exchanged_acquired {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fd0) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (exchanged core .unlocked)) (runAt config tid thread next) ∧
      next.core.rip = 0x99010 ∧ next.core.read .rax = 0 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.core.read .rsp = core.core.read .rsp ∧
      next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := exchanged core .unlocked) 0x12 2 (.test .d (.reg .rax) .rax)
    live code plain empty (by simp only [exchanged, rip]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (exec_test_reg ..))
  have r := r.tail (plain_step 0x14 2 (.jcc8 .e 0x3a) live code plain empty
    (by simp only [exchanged, rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_jcc8 (v := true) (h := by simp only [exchanged_rax]; decide) ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl, rfl⟩
  simp only [exchanged, rip]
  decide

/-- The exchange read `locked` or `contended`: `test eax, eax; je` falls
through to the wait set-up. -/
theorem exchanged_busy {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core} {w : LockWord}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98fd0) (busy : w ≠ .unlocked) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (exchanged core w)) (runAt config tid thread next) ∧
      next.core.rip = 0x98fd6 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := exchanged core w) 0x12 2 (.test .d (.reg .rax) .rax)
    live code plain empty (by simp only [exchanged, rip]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (exec_test_reg ..))
  have r := r.tail (plain_step 0x14 2 (.jcc8 .e 0x3a) live code plain empty
    (by simp only [exchanged, rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := false) (h := by cases w <;> simp only [exchanged_rax] <;> trivial) ..))
  refine ⟨_, r, ?_, rfl, rfl⟩
  simp only [exchanged, rip]
  decide

/-! ## The `futex` result: every handled value retries the exchange -/

/-- Woken (by `FUTEX_WAKE` or spuriously): RAX 0, `jbe` back to `mov eax, 2`. -/
theorem woken_retries {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98feb) (rax : core.core.read .rax = 0) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0x2b 6 (.aluA .q .cmp 0xfffff000)
    live code plain empty (by rw [rip]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (exec_cmpA ..))
  have r := r.tail (plain_step 0x31 2 (.jcc8 .be 0xd8) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := true) (h := by simp only [Sz.read, State.read] at rax ⊢; simp only [rax]; decide) ..))
  have r := r.tail (plain_step 0x0b 5 (.movI32 .rax 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl⟩
  simp only [rip]
  decide

/-- `-EAGAIN` (the word was not 2 at the compare): back to `mov eax, 2`. -/
theorem again_retries {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98feb) (rax : core.core.read .rax = Silmaril.Process.Mt.errAgain) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0x2b 6 (.aluA .q .cmp 0xfffff000)
    live code plain empty (by rw [rip]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (exec_cmpA ..))
  have r := r.tail (plain_step 0x31 2 (.jcc8 .be 0xd8) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := false) (h := by simp only [Sz.read, State.read] at rax ⊢; simp only [rax]; decide) ..))
  have r := r.tail (plain_step 0x33 3 (.aluI8 .d .cmp (.reg .rax) 0xf5) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_cmpI8_reg ..))
  have r := r.tail (plain_step 0x36 2 (.jcc8 .e 0xd3) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := true) (h := by simp only [Sz.read, State.read] at rax ⊢; simp only [rax]; decide) ..))
  have r := r.tail (plain_step 0x0b 5 (.movI32 .rax 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl⟩
  simp only [rip]
  decide

/-- `-EINTR` (a signal; not produced by the process model): back to `mov eax, 2`. -/
theorem interrupted_retries {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) (code : Loaded config.ms.mem 0x98fc0 waitBytes)
    (plain : Plain env config.ms.mem waitPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0x98feb) (rax : core.core.read .rax = errIntr) :
    ∃ next : Core, MtReach (mtX env) tso primitives base (runAt config tid thread core)
        (runAt config tid thread next) ∧
      next.core.rip = 0x98fd0 ∧ next.core.read .rax = 2 ∧
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0x2b 6 (.aluA .q .cmp 0xfffff000)
    live code plain empty (by rw [rip]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (exec_cmpA ..))
  have r := r.tail (plain_step 0x31 2 (.jcc8 .be 0xd8) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := false) (h := by simp only [Sz.read, State.read] at rax ⊢; simp only [rax]; decide) ..))
  have r := r.tail (plain_step 0x33 3 (.aluI8 .d .cmp (.reg .rax) 0xf5) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_cmpI8_reg ..))
  have r := r.tail (plain_step 0x36 2 (.jcc8 .e 0xd3) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := false) (h := by simp only [Sz.read, State.read] at rax ⊢; simp only [rax]; decide) ..))
  have r := r.tail (plain_step 0x38 3 (.aluI8 .d .cmp (.reg .rax) 0xfc) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_cmpI8_reg ..))
  have r := r.tail (plain_step 0x3b 2 (.jcc8 .e 0xce) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc8 (v := true) (h := by simp only [Sz.read, State.read] at rax ⊢; simp only [rax]; decide) ..))
  have r := r.tail (plain_step 0x0b 5 (.movI32 .rax 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl⟩
  simp only [rip]
  decide

/-! ## The exchange of 2: `xchg [rdi], eax` with EAX 2 -/

/-- A permitted write of a readable span reads back. (As in `MallocArenaLock`.) -/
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

private def listedExchange : Str9FsXN.Instr :=
  .base (.base (.new (.atomic (.xchg .d (.mem (Mem.ofReg .rdi none 0)) .rax))))

private theorem loadWord (memory : Memory) (address : Word) (w : LockWord)
    (old : memory.readBytes address.toNat 4 = some w.bytes) :
    loadN memory address 4 = some (BitVec.ofNat 64 w.val) := by
  cases w <;> simp [loadN, old, LockWord.bytes, LockWord.val] <;> rfl

theorem exchange_dispatch {γ : Type} (env : Env γ) (tid : Nat) (ghost : γ) (core : Core)
    (before : Memory) (w : LockWord)
    (code : Loaded before 0x98fc0 waitBytes) (rip : core.core.rip = 0x98fd0)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (two : core.core.read .rax = 2)
    (old : before.readBytes (core.core.read .rdi).toNat 4 = some w.bytes)
    (writable : before.Permitted .write (core.core.read .rdi).toNat 4) :
    ∃ after,
      before.writeBytes (core.core.read .rdi).toNat LockWord.contended.bytes = some after ∧
      Silmaril.Process.Mt.X86.step env tid core before ghost
        (.step (exchanged core w) (env.acc core before) after) ∧
      before.WritesOnly after (core.core.read .rdi).toNat 4 := by
  let address := (core.core.read .rdi).toNat
  let after := { before with
    bytes := Memory.install before.bytes address LockWord.contended.bytes }
  have written : before.writeBytes address LockWord.contended.bytes = some after := by
    unfold Memory.writeBytes
    change before.checkSpan .write address LockWord.contended.bytes.length = true at writable
    rw [ite_eq_left writable]
  have read := loadWord before (core.core.read .rdi) w old
  have exec : Str9FsXN.exec listedExchange core.core before 2 =
      .ok (exchanged core w).core after := by
    change Atomic9.exec exchange core.core before 2 = .ok (exchanged core w).core after
    simp [exchange, Atomic9.exec, Atomic9.execNew, Atomic9.xchgStep, readRM,
      writeRM, Mem.ofReg, Mem.addr, Sz.bytes, Sz.read, Sz.write, two, read, retire, exchanged]
    rw [show storeN before (core.core.read .rdi) 4 2#64 = some after from written]
    cases w <;> rfl
  have actual : Str9FsXN.step ⟨⟨core.core, before⟩, core.xmm⟩ =
      some ⟨⟨(exchanged core w).core, after⟩, core.xmm⟩ :=
    Str9FsXN.step_of_listed (o := 0x10) (l := 2) code (by rw [rip]; decide) (by decide)
      (by decide +kernel) exec
  have fetched : before.fetchBytes core.core.rip.toNat 2 = some ((waitBytes.drop 0x10).take 2) := by
    have at' : core.core.rip.toNat = (0x98fc0 : Word).toNat + 0x10 := by
      rw [rip]; exact code.toNat_add (show 0x10 < waitBytes.length by decide)
    rw [at']
    exact code.fetchBytes_sub (by decide) (by decide)
  have noSyscall : before.fetchBytes core.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := by
    rw [fetched]; decide
  refine ⟨after, written, ?_, Memory.writeBytes_writesOnly written⟩
  simp [Silmaril.Process.Mt.X86.step, primitive, contract, noSyscall, actual, exchanged]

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
      config.ms.mem.WritesOnly after (core.core.read .rdi).toNat 4 := by
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  obtain ⟨after, written, dispatched, frame⟩ := exchange_dispatch env tid config.g core
    config.ms.mem w code rip primitive contract two old writable
  rw [accesses] at dispatched
  have readable : config.ms.mem.Permitted .read (core.core.read .rdi).toNat 4 := by
    unfold Memory.readBytes Memory.readWith at old
    split at old
    · assumption
    · contradiction
  have step : Silmaril.Process.Mt.X86.step env tid core (tso.view config.ms tid) config.g
      (.step (exchanged core w) (some (MemEvent.atomic9Accesses exchange core.core 2)) after) := by
    rw [shared]
    exact dispatched
  have commit : tso.user tid (some (MemEvent.atomic9Accesses exchange core.core 2))
      config.ms after { config.ms with mem := after } := by
    rw [exchangeAccess]
    exact ⟨frame.1, empty, rfl⟩
  exact ⟨after, MtStep.user live selected running step commit, written,
    readBytes_of_writeBytes readable written, frame⟩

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
      (w ≠ .unlocked → exchangeLock tid w lock = lock ∧ ∃ owner, lock = .held owner) := by
  obtain ⟨after, step, _, readBack, frame⟩ := exchange_process_step w live selected running
    code rip primitive contract two old writable empty accesses
  refine ⟨after, step, readBack, frame, exchange_represents tid represents, ?_,
    fun busy => exchange_fails tid busy represents⟩
  rintro rfl
  exact exchange_acquires tid represents

/-! ## `futex` system calls -/

/-- The `syscall` of the helpers, as the x86 thread layer reads it. -/
theorem futex_request {γ : Type} {env : Env γ} {tid : Nat} {core : Core} {memory : Memory}
    {ghost : γ} {origin : Word} {code : List Byte} {o : Nat}
    (loaded : Loaded memory origin code) (rip : core.core.rip = origin + BitVec.ofNat 64 o)
    (two : o + 2 ≤ code.length) (bytes : (code.drop o).take 2 = Silmaril.Process.Mt.X86.syscallBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (rax : core.core.read .rax = 0xca) :
    Silmaril.Process.Mt.X86.step env tid core memory ghost
      (.sys Silmaril.Process.Mt.nrFutex
        (core.core.read .rdi :: core.core.read .rsi :: core.core.read .rdx ::
          [core.core.read .r10, core.core.read .r8, core.core.read .r9])
        (Silmaril.Process.Mt.X86.sysK (Silmaril.Process.Mt.X86.pastSys core) 0)
        (Silmaril.Process.Mt.X86.cloneChild (Silmaril.Process.Mt.X86.pastSys core) 0
          (Silmaril.Process.Mt.X86.sysArgs core.core))) := by
  have fetched : memory.fetchBytes core.core.rip.toNat 2 = some Silmaril.Process.Mt.X86.syscallBytes := by
    have at' : core.core.rip.toNat = origin.toNat + o := by
      rw [rip]; exact loaded.toNat_add (by omega)
    rw [at', ← bytes]
    exact loaded.fetchBytes_sub (by omega) two
  simp only [Silmaril.Process.Mt.X86.step, primitive, contract, fetched, ite_true]
  refine ⟨0, ?_⟩
  have notPrctl : ¬((core.core.read .rax).toNat = Silmaril.Process.Mt.X86.nrArchPrctl ∧
      (core.core.read .rdi).toNat = Silmaril.Process.Mt.X86.archSetFs) := by
    intro h
    have := h.1
    rw [rax] at this
    exact absurd this (by decide)
  simp only [notPrctl, ↓reduceIte]
  rw [rax]
  rfl

/-- The resumption of a `syscall` at `rip` (two bytes) is at `rip + 2`. -/
theorem sysK_resumes (core : Core) (rip : Word) (at' : core.core.rip = rip) :
    ResumesAt core (rip + 2) (Silmaril.Process.Mt.X86.sysK (Silmaril.Process.Mt.X86.pastSys core) 0) := by
  intro result
  subst at'
  exact ⟨rfl, rfl, rfl, rfl⟩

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
      ResumesAt core 0x98feb resume := by
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  have request := futex_request (env := env) (tid := tid) (ghost := config.g) code
    (by rw [rip]; decide) (o := 0x29) (by decide) (by decide) primitive contract rax
  rw [← shared] at request
  refine ⟨_, ?_, by simpa [rip] using sysK_resumes core _ rip⟩
  refine MtStep.futexBlock (U := mtX env) live selected running empty request
    (by rw [rsi]; decide) aligned ?_
  rw [rdx]
  exact word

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
      ResumesAt core 0x98feb resume := by
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  have request := futex_request (env := env) (tid := tid) (ghost := config.g) code
    (by rw [rip]; decide) (o := 0x29) (by decide) (by decide) primitive contract rax
  rw [← shared] at request
  refine ⟨_, ?_, by simpa [rip] using sysK_resumes core _ rip⟩
  refine MtStep.futexAgain (U := mtX env) live selected running empty request
    (by rw [rsi]; decide) aligned word ?_
  rw [rdx]
  exact changed

/-- A blocked waiter may resume with 0 at any time (a spurious wake-up). -/
theorem waiter_spurious {γ : Type} {env : Env γ} {primitives : PrimTable γ}
    {base : Base γ} {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core}
    {address : Nat} {resume : Word → Core} (live : config.Live (mtX env)) :
    MtProc env tso primitives base (waitAt config tid thread address resume)
      (runAt config tid thread (resume 0)) := by
  have step := MtStep.spurious (U := mtX env) (M := tso) (P := primitives) (base := base)
    (C := waitAt config tid thread address resume) (t := tid)
    (r := { thread with st := .wait address resume }) live
    (by simp only [waitAt, setTh, upd]; rfl) rfl
  have same : setTh (setTh config.th tid { thread with st := .wait address resume }) tid
      { thread with st := .run (resume 0) } = setTh config.th tid { thread with st := .run (resume 0) } := by
    funext t
    simp only [setTh, upd]
    split <;> rfl
  simp only [waitAt, runAt] at step ⊢
  rw [← same]
  exact step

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
      ResumesAt core 0x99098 resume := by
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  have request := futex_request (env := env) (tid := tid) (ghost := config.g) code
    (by rw [rip]; decide) (o := 0x16) (by decide) (by decide) primitive contract rax
  rw [← shared] at request
  refine ⟨_, ?_, by simpa [rip] using sysK_resumes core _ rip⟩
  refine MtStep.futexWake (U := mtX env) live selected running empty request
    (by rw [rsi]; decide) aligned ?_
  rw [rdx]
  exact wakes

/-! ## The wait helper's entry -/

theorem load_word_exec (s : State) (memory : Memory) (w : LockWord)
    (old : memory.readBytes (s.read .rdi).toNat 4 = some w.bytes) :
    Ext.exec (.load .d .rax (Mem.ofReg .rdi none 0)) s memory 2 =
      .ok { Sz.d.write s .rax (BitVec.ofNat 32 w.val) with rip := s.rip + 2 } memory := by
  have address : (Mem.ofReg .rdi none 0).addr s (s.rip + 2) = s.read .rdi := by
    simp [Mem.ofReg, Mem.addr]
  have read := loadWord memory (s.read .rdi) w old
  have exec := exec_load (s := s) (memory := memory) .d .rax (Mem.ofReg .rdi none 0)
  simp only [show BitVec.ofNat 64 (Instr.load .d .rax (Mem.ofReg .rdi none 0)).length = 2 from rfl,
    address, show Sz.d.bytes = 4 from rfl, read] at exec
  rw [show Ext.exec (.load .d .rax (Mem.ofReg .rdi none 0)) s memory 2 =
    Ext.exec (.load .d .rax (Mem.ofReg .rdi none 0)) s memory from rfl, exec]
  cases w <;> rfl

theorem entry_rax (s : State) (w : LockWord) :
    Sz.d.read { Sz.d.write s .rax (BitVec.ofNat 32 w.val) with rip := s.rip + 2 } .rax =
      BitVec.ofNat 32 w.val := by
  cases w <;> rfl

/-- At the entry, a word already `contended` skips the exchange and goes
straight to the wait set-up. -/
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
      next.core.rip = 0x98fd6 ∧ next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0 4 (.endbr64) live code plain empty
    (by rw [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_endbr64 ..))
  have r := r.tail (plain_step 4 2 (.load .d .rax (Mem.ofReg .rdi none 0)) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (load_word_exec _ _ _ word))
  have r := r.tail (plain_step 6 3 (.aluI8 .d .cmp (.reg .rax) 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_cmpI8_reg ..))
  have r := r.tail (plain_step 9 2 (.jcc8 .e 0x0b) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_jcc8 (v := true) (h := by simp [Sz.read, Sz.write]; decide) ..))
  refine ⟨_, r, ?_, rfl, rfl⟩
  simp only [rip]
  decide

/-- At the entry, any other word goes to the exchange with EAX 2. -/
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
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0 4 (.endbr64) live code plain empty
    (by rw [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_endbr64 ..))
  have r := r.tail (plain_step 4 2 (.load .d .rax (Mem.ofReg .rdi none 0)) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (load_word_exec _ _ _ word))
  have r := r.tail (plain_step 6 3 (.aluI8 .d .cmp (.reg .rax) 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_cmpI8_reg ..))
  have r := r.tail (plain_step 9 2 (.jcc8 .e 0x0b) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_jcc8 (v := false) (h := by cases w <;> first | exact absurd rfl other | (simp [Sz.read, Sz.write]; decide)) ..))
  have r := r.tail (plain_step 0x0b 5 (.movI32 .rax 2) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl⟩
  simp only [rip]
  decide

/-! ## The wake helper up to its `syscall` -/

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
      next.core.read .rdi = core.core.read .rdi ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0 4 (.endbr64) live code plain empty
    (by rw [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_endbr64 ..))
  have r := r.tail (plain_step 4 3 (.alu .d .xor (.reg .r10) .r10) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_alu_reg (h := by decide) ..))
  have r := r.tail (plain_step 7 5 (.movI32 .rdx 1) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  have r := r.tail (plain_step 0x0c 5 (.movI32 .rsi 0x81) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  have r := r.tail (plain_step 0x11 5 (.movI32 .rax 0xca) live code plain empty
    (by simp only [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_movI32 ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · simp only [rip]
    decide
  · exact (congrArg (BitVec.setWidth 64) (xor_self_result _)).trans
      (show BitVec.setWidth 64 (0 : BitVec 32) = 0 by decide)

/-! ## The malloc side: the release's wake decision and the fast/slow join -/

theorem released_rdx (core : Core) (w : LockWord) :
    Sz.d.read (released core w).core .rdx = BitVec.ofNat 32 w.val := by
  cases w <;> rfl

/-- After the release exchange read `w`, `cmp edx, 1; jg` goes to the wake
call exactly when `w` is `contended`, and past it otherwise. -/
theorem release_decides {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env)) {w : LockWord}
    (code : Loaded config.ms.mem 0xad803 wakeDecisionBytes)
    (plain : Plain env config.ms.mem mallocPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0xad7ff) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (released core w)) (runAt config tid thread next) ∧
      next.core.rip = (if wakes w then 0xada28 else 0xad80c) ∧
      next.core.read .r12 = core.core.read .r12 ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := released core w) 0 3 (.aluI8 .d .cmp (.reg .rdx) 1) live code plain empty
    (by simp only [released, rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_cmpI8_reg ..))
  have r := r.tail (plain_step 3 6 (.jcc .g 0x21c) live code plain empty
    (by simp only [released, rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc (v := wakes w) (h := by cases w <;> simp only [released_rdx] <;> rfl) ..))
  refine ⟨_, r, ?_, rfl, rfl⟩
  cases w <;> (simp only [released, rip, wakes]; decide)

/-- The fast acquire's `jne` falls through to the join. -/
theorem fast_join {γ : Type} {env : Env γ} {primitives : PrimTable γ} {base : Base γ}
    {tid : Nat} {config : MtCfg Core γ TsoS} {thread : TRec Core} {core : Core}
    (live : config.Live (mtX env))
    (code : Loaded config.ms.mem 0xad7e3 lockBranchBytes)
    (plain : Plain env config.ms.mem mallocPlainSites) (empty : config.ms.buf tid = [])
    (rip : core.core.rip = 0xad7dd) :
    ∃ next : Core, MtReach (mtX env) tso primitives base
        (runAt config tid thread (acquired core)) (runAt config tid thread next) ∧
      next.core.rip = 0xad7e9 ∧ next.core.read .r12 = core.core.read .r12 ∧
      next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := acquired core) 0 6 (.jcc .ne 0x22f) live code plain empty
    (by simp only [acquired, rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_jcc (v := false) (h := rfl) ..))
  refine ⟨_, r, ?_, rfl, rfl⟩
  simp only [acquired, rip]
  decide

theorem ret_exec (s : State) (memory : Memory) (target : Word)
    (slot : memory.readBytes (s.read .rsp).toNat 8 = some (encodeWords [target])) :
    Ext.exec .ret s memory 1 =
      .ok { s.write .rsp (s.read .rsp + 8#64) with rip := target } memory := by
  change Ext.exec .ret s memory = _
  rw [exec_ret]
  simp only [Insn.exec, popWord_of_readBytes slot]
  rfl

/-- The slow acquire joins the fast path: from the helper's `ret` with the
return address of the call at `0xada1b` on the stack, `ret; jmp` reaches the
join with RSP popped. -/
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
      next.core.read .r12 = core.core.read .r12 ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := core) 0x50 1 (.ret) live code plain empty
    (by rw [rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (ret_exec _ _ _ slot))
  have r := r.tail (plain_step 8 5 (.jmp 0xfffffdc4) live callCode mallocPlain empty
    rfl (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_jmp ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl⟩
  dsimp only
  decide

/-! ## The fast path's failed `lock cmpxchg`: into the slow path -/

private def listedAcquire : Str9FsXN.Instr :=
  .base (.base (.new (.atomic (.cmpxchg .d true (.mem (Mem.ofReg .r12 none 0)) .rdx))))

theorem acquire_fails_dispatch {γ : Type} (env : Env γ) (tid : Nat) (ghost : γ) (core : Core)
    (before : Memory) (w : LockWord) (busy : w ≠ .unlocked)
    (loaded : Loaded before core.core.rip acquireBytes)
    (primitive : env.prims.find? (·.1 == core.core.rip) = none)
    (contract : env.libs.find? (·.1 == core.core.rip) = none)
    (zero : core.core.read .rax = 0)
    (old : before.readBytes (core.core.read .r12).toNat 4 = some w.bytes)
    (writable : before.Permitted .write (core.core.read .r12).toNat 4) :
    ∃ after,
      before.writeBytes (core.core.read .r12).toNat w.bytes = some after ∧
      Silmaril.Process.Mt.X86.step env tid core before ghost
        (.step (failedAcquire core w) (env.acc core before) after) ∧
      before.WritesOnly after (core.core.read .r12).toNat 4 := by
  let address := (core.core.read .r12).toNat
  let after := { before with bytes := Memory.install before.bytes address w.bytes }
  have written : before.writeBytes address w.bytes = some after := by
    unfold Memory.writeBytes
    change before.checkSpan .write address w.bytes.length = true at writable
    rw [ite_eq_left writable]
  have read := loadWord before (core.core.read .r12) w old
  have stored : storeN before (core.core.read .r12) 4 ((BitVec.ofNat 32 w.val).setWidth 64) =
      some after := by
    cases w <;> exact written
  have differs : ¬(0#32 = BitVec.ofNat 32 w.val) := by
    cases w <;> first | exact absurd rfl busy | decide
  have exec : Str9FsXN.exec listedAcquire core.core before 6 =
      .ok (failedAcquire core w).core after := by
    change Atomic9.exec acquire core.core before 6 = .ok (failedAcquire core w).core after
    simp [acquire, Atomic9.exec, Atomic9.execNew, Atomic9.cmpxchgStep, readRM, Mem.ofReg,
      Mem.addr, Sz.bytes, Sz.read, zero, read, retire, failedAcquire, differs, stored]
    cases w <;> first | exact absurd rfl busy | exact ⟨rfl, rfl⟩
  have actual : Str9FsXN.step ⟨⟨core.core, before⟩, core.xmm⟩ =
      some ⟨⟨(failedAcquire core w).core, after⟩, core.xmm⟩ :=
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
  simp [Silmaril.Process.Mt.X86.step, primitive, contract, noSyscall, actual, failedAcquire]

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
      config.ms.mem.WritesOnly after (core.core.read .r12).toNat 4 := by
  have shared : tso.view config.ms tid = config.ms.mem := tso.view_synced empty
  obtain ⟨after, written, dispatched, frame⟩ := acquire_fails_dispatch env tid config.g core
    config.ms.mem w busy loaded primitive contract zero old writable
  rw [accesses] at dispatched
  have readable : config.ms.mem.Permitted .read (core.core.read .r12).toNat 4 := by
    unfold Memory.readBytes Memory.readWith at old
    split at old
    · assumption
    · contradiction
  have step : Silmaril.Process.Mt.X86.step env tid core (tso.view config.ms tid) config.g
      (.step (failedAcquire core w) (some (MemEvent.atomic9Accesses acquire core.core 6)) after) := by
    rw [shared]
    exact dispatched
  have commit : tso.user tid (some (MemEvent.atomic9Accesses acquire core.core 6))
      config.ms after { config.ms with mem := after } := by
    rw [acquireAccess]
    exact ⟨frame.1, empty, rfl⟩
  have back := readBytes_of_writeBytes readable written
  cases w <;> exact ⟨after, MtStep.user live selected running step commit, back, frame⟩

/-- After a failed fast acquire, `jne` goes to the slow call, and
`mov rdi, r12` passes the arena word to the wait helper. -/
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
      next.core.read .r12 = core.core.read .r12 ∧ next.xmm = core.xmm := by
  have r := Relation.ReflTransGen.single (plain_step (primitives := primitives) (base := base)
    (thread := thread) (core := failedAcquire core w) 0 6 (.jcc .ne 0x22f) live code plain empty
    (by simp only [failedAcquire, rip]; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    (exec_jcc (v := true) (h := by cases w <;> first | exact absurd rfl busy | rfl) ..))
  have r := r.tail (plain_step 0 3 (.mov .q (.reg .rdi) .r12) live callCode plain empty
    (by cases w <;> (simp only [failedAcquire, rip]; decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (exec_mov_reg ..))
  refine ⟨_, r, ?_, rfl, rfl, rfl⟩
  cases w <;> (simp only [failedAcquire, rip]; decide)

end Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep

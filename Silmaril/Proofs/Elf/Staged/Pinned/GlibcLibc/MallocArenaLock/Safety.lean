module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.Defs
import Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep
import Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep
import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.Thms
import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Thms
import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.Thms

public section

namespace Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety
open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Env Core mtX MtProc)
open Silmaril.X86
open Silmaril.X86.Ext (Loaded)

variable {γ : Type}

/-! ## Thread tables -/

theorem setTh_self (th : Nat → Option (TRec Core)) (t : Nat) (r : TRec Core) :
    setTh th t r t = some r := by
  simp [setTh, upd]

theorem setTh_other (th : Nat → Option (TRec Core)) {t u : Nat} (r : TRec Core) (ne : u ≠ t) :
    setTh th t r u = th u := by
  simp [setTh, upd, ne]

theorem wakeAll_run {th : Nat → Option (TRec Core)} {ws : List Nat} {u : Nat} {r : TRec Core}
    {c : Core} (sel : th u = some r) (run : r.st = .run c) : wakeAll th ws u = th u := by
  unfold wakeAll
  split
  · rw [sel]; simp [TRec.wake, run]
  · rfl

/-! ## The thread a step moves

A step that changes the record of a running thread `u` is a step *of* `u`:
other threads' steps only touch their own records, wake waiting threads, or
create a fresh one. `StepOf` lists what a step of `u` can be. -/

inductive StepOf (env : Env γ) (u : Nat) (r : TRec Core) (c : Core) :
    MtCfg Core γ TsoS → MtCfg Core γ TsoS → Prop
  | user {C : MtCfg Core γ TsoS} {c' : Core} {es : Option (List MemEvent.Event)} {m : Memory}
      {ms' : TsoS}
      (hs : Silmaril.Process.Mt.X86.step env u c (tso.view C.ms u) C.g (.step c' es m))
      (hm : tso.user u es C.ms m ms') :
      StepOf env u r c C { C with th := setTh C.th u { r with st := .run c' }, ms := ms' }
  | other {C C' : MtCfg Core γ TsoS} {o : UOut Core γ} (hy : C.ms.buf u = [])
      (hs : Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g o)
      (notStep : ∀ c' es m, o ≠ .step c' es m)
      (notFutex : ∀ args k ch, o ≠ .sys nrFutex args k ch) :
      StepOf env u r c C C'
  | futexBlock {C : MtCfg Core γ TsoS} {a op v : Word} {args : List Word} {k : Word → Core}
      {ch : Core} (hy : C.ms.buf u = [])
      (hs : Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g (.sys nrFutex (a :: op :: v :: args) k ch))
      (hop : WaitOp op) (hw : C.ms.mem.readBytes a.toNat 4 = some (le 4 v)) :
      StepOf env u r c C { C with th := setTh C.th u { r with st := .wait a.toNat k } }
  | futexAgain {C : MtCfg Core γ TsoS} {a op v : Word} {args : List Word} {k : Word → Core}
      {ch : Core} {w : List Byte} (hy : C.ms.buf u = [])
      (hs : Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g (.sys nrFutex (a :: op :: v :: args) k ch))
      (hop : WaitOp op) (hw : C.ms.mem.readBytes a.toNat 4 = some w) (hne : w ≠ le 4 v) :
      StepOf env u r c C { C with th := setTh C.th u { r with st := .run (k errAgain) } }
  | futexWake {C : MtCfg Core γ TsoS} {a op n : Word} {args : List Word} {k : Word → Core}
      {ch : Core} {ws : List Nat} (hy : C.ms.buf u = [])
      (hs : Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g (.sys nrFutex (a :: op :: n :: args) k ch))
      (hop : WakeOp op) (hws : Wakes C.th a.toNat n.toNat ws) :
      StepOf env u r c C
        { C with th := setTh (wakeAll C.th ws) u { r with st := .run (k (BitVec.ofNat 64 ws.length)) } }

theorem step_by {env : Env γ} {P : PrimTable γ} {base : Base γ}
    {C C' : MtCfg (mtX env).St γ tso.S}
    {u : Nat} {r : TRec Core} {c : Core} (step : MtStep (mtX env) tso P base C C')
    (sel : C.th u = some r) (run : r.st = .run c) (moved : C'.th u ≠ C.th u) :
    StepOf env u r c C C' := by
  have view : ∀ {ms : TsoS} {t : Nat}, ms.buf t = [] → tso.view ms t = ms.mem :=
    fun h => tso.view_synced h
  cases step with
  | @user t r' s s' es m ms' hl ht hr hs hm =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      exact .user hs hm
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @lib t r' s s' m g' hl ht hr hy hs =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @prim t r' s p args k sp ret sh2 hl ht hr hy hs =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @gettid t r' s args k ch hl ht hr hy hs =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h)
        (by intro _ _ _ h; injection h with h; exact absurd h (by decide))
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @setTid t r' s a args k ch hl ht hr hy hs =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h)
        (by intro _ _ _ h; injection h with h; exact absurd h (by decide))
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @futexBlock t r' s a op v args k ch hl ht hr hy hs hop hal hw =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .futexBlock hy hs hop hw
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @futexAgain t r' s a op v args k ch w hl ht hr hy hs hop hal hw hne =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .futexAgain hy hs hop hw hne
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @futexWake t r' s a op n args k ch ws hl ht hr hy hs hop hal hws =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .futexWake hy hs hop hws
    · exact absurd ((setTh_other _ _ (Ne.symm htu)).trans (wakeAll_run sel run)) moved
  | @spurious t r' a k hl ht hr =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @clone t r' s fl sp ptid ctid tls args k ch t' m' hl ht hr hy hs hf hfresh h0 hmax hpt =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h)
        (by intro _ _ _ h; injection h with h; exact absurd h (by decide))
    · have ne' : u ≠ t' := by rintro rfl; rw [sel] at hfresh; cases hfresh
      exact absurd ((setTh_other _ _ ne').trans (setTh_other _ _ (Ne.symm htu))) moved
  | @exitClear t r' s code args k ch a ws m' hl ht hr hy hs hct hmap hlive hws =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h)
        (by intro _ _ _ h; injection h with h; exact absurd h (by decide))
    · have keep : setTh C.th t { r' with st := .exited } u = some r := by
        simp only [setTh, upd, Ne.symm htu, ite_false]; exact sel
      refine absurd ((wakeAll_run keep run).trans ?_) moved
      simp only [setTh, upd, Ne.symm htu, ite_false]
      rfl
  | @exitPlain t r' s code args k ch hl ht hr hy hs hnc =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      exact .other hy hs (by intro _ _ _ h; cases h)
        (by intro _ _ _ h; injection h with h; exact absurd h (by decide))
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | @exitGroup t r' s code args k ch hl ht hr hy hs =>
    exact absurd rfl moved
  | @base t r' s nr args k ch ret m' g' hl ht hr hy hs hn hb =>
    by_cases htu : t = u
    · subst htu
      rw [sel] at ht; cases ht; rw [run] at hr; cases hr
      rw [view hy] at hs
      refine .other hy hs (by intro _ _ _ h; cases h) ?_
      intro args' k' ch' same
      injection same with same
      subst same
      exact hn (by decide)
    · exact absurd (setTh_other _ _ (Ne.symm htu)) moved
  | flush hf => exact absurd rfl moved

/-! ## Inverting the x86 thread step at a site -/

open Silmaril.Process.Mt.X86 (syscallBytes sysK pastSys cloneChild sysArgs) in
/-- Away from a `syscall`, primitive and library contract, the thread's next
action is determined. -/
theorem step_unique {env : Env γ} {t : Nat} {c : Core} {m : Memory} {g : γ} {o o' : UOut Core γ}
    (prim : env.prims.find? (·.1 == c.core.rip) = none)
    (lib : env.libs.find? (·.1 == c.core.rip) = none)
    (noSys : m.fetchBytes c.core.rip.toNat 2 ≠ some syscallBytes)
    (h : Silmaril.Process.Mt.X86.step env t c m g o)
    (h' : Silmaril.Process.Mt.X86.step env t c m g o') : o = o' := by
  simp only [Silmaril.Process.Mt.X86.step, prim, lib, noSys, ite_false] at h h'
  cases hy : Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ <;> simp only [hy] at h h' <;>
    rw [h, h']

open Silmaril.Process.Mt.X86 (syscallBytes sysK pastSys cloneChild sysArgs) in
/-- At a `syscall` with RAX `0xca`, the thread's next action is `futex` with the
argument registers. -/
theorem step_syscall {env : Env γ} {t : Nat} {c : Core} {m : Memory} {g : γ} {o : UOut Core γ}
    (prim : env.prims.find? (·.1 == c.core.rip) = none)
    (lib : env.libs.find? (·.1 == c.core.rip) = none)
    (sys : m.fetchBytes c.core.rip.toNat 2 = some syscallBytes)
    (rax : c.core.read .rax = 0xca)
    (h : Silmaril.Process.Mt.X86.step env t c m g o) :
    ∃ fl, o = .sys nrFutex (sysArgs c.core) (sysK (pastSys c) fl)
      (cloneChild (pastSys c) fl (sysArgs c.core)) := by
  simp only [Silmaril.Process.Mt.X86.step, prim, lib, sys, ite_true] at h
  obtain ⟨fl, h⟩ := h
  have notPrctl : ¬((c.core.read .rax).toNat = Silmaril.Process.Mt.X86.nrArchPrctl ∧
      (c.core.read .rdi).toNat = Silmaril.Process.Mt.X86.archSetFs) := by
    rw [rax]; intro h; exact absurd h.1 (by decide)
  simp only [notPrctl, ite_false] at h
  refine ⟨fl, ?_⟩
  rw [h, rax]
  rfl

/-- A plain step's access list is the environment's, or none (`arch_prctl`). -/
theorem step_acc {env : Env γ} {t : Nat} {c c' : Core} {m m' : Memory} {g : γ}
    {es : Option (List MemEvent.Event)}
    (prim : env.prims.find? (·.1 == c.core.rip) = none)
    (lib : env.libs.find? (·.1 == c.core.rip) = none)
    (h : Silmaril.Process.Mt.X86.step env t c m g (.step c' es m')) :
    es = none ∨ es = env.acc c m := by
  simp only [Silmaril.Process.Mt.X86.step, prim, lib] at h
  split at h
  · obtain ⟨_, h⟩ := h
    split at h
    · injection h with _ h; exact .inl h
    · cases h
  · split at h
    · injection h with _ h; exact .inr h
    · cases h

/-- A locked access list commits to the shared memory on a drained buffer. -/
theorem user_locked {t : Nat} {es : Option (List MemEvent.Event)} {ms ms' : TsoS} {m : Memory}
    (locked : ∀ l, es = some l → barrier l = true) (hm : tso.user t es ms m ms') :
    ms.buf t = [] ∧ ms' = { ms with mem := m } := by
  obtain ⟨_, hm⟩ := hm
  cases es with
  | none => exact hm
  | some l =>
    simp only [locked l rfl, ite_true] at hm
    exact hm

/-- Two bytes fetched inside a loaded image. -/
theorem fetch_two {m : Memory} {base : Word} {code : List Byte} {rip : Word} (o : Nat)
    (loaded : Loaded m base code) (at' : rip = base + BitVec.ofNat 64 o)
    (fits : o + 2 ≤ code.length) :
    m.fetchBytes rip.toNat 2 = some ((code.drop o).take 2) := by
  rw [at', loaded.toNat_add (by omega)]
  exact loaded.fetchBytes_sub (by decide) fits

/-- **A step of a thread at a locked site.** If the thread's next action on the
shared memory is the plain step to `next` writing `after`, then whatever step
moves the thread is exactly that step, committed to the shared memory. -/
theorem locked_site {env : Env γ} (envOk : SiteEnv env) {u : Nat} {r : TRec Core} {c : Core}
    {C C' : MtCfg Core γ TsoS} {next : Core} {after : Memory} (locked : LockedRip c.core.rip)
    (site : SiteRip c.core.rip)
    (noSys : C.ms.buf u = [] →
      C.ms.mem.fetchBytes c.core.rip.toNat 2 ≠ some Silmaril.Process.Mt.X86.syscallBytes)
    (out : C.ms.buf u = [] →
      Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g (.step next (env.acc c C.ms.mem) after))
    (step : StepOf env u r c C C') :
    C' = { C with th := setTh C.th u { r with st := .run next }, ms := { C.ms with mem := after } } := by
  have prim := envOk.noPrim c site
  have lib := envOk.noLib c site
  cases step with
  | @user c' es m ms' hs hm =>
    have acc := step_acc prim lib hs
    have barrierOk : ∀ l, es = some l → barrier l = true := by
      intro l hl
      rcases acc with acc | acc
      · rw [acc] at hl; cases hl
      · rw [acc] at hl; exact envOk.locked c _ l locked hl
    obtain ⟨empty, rfl⟩ := user_locked barrierOk hm
    rw [tso.view_synced empty] at hs
    have same := step_unique prim lib (noSys empty) hs (out empty)
    injection same with h1 _ h3
    subst h1 h3
    rfl
  | other hy hs notStep _ =>
    exact absurd (step_unique prim lib (noSys hy) hs (out hy)) (notStep _ _ _)
  | futexBlock hy hs _ _ => cases step_unique prim lib (noSys hy) hs (out hy)
  | futexAgain hy hs _ _ _ => cases step_unique prim lib (noSys hy) hs (out hy)
  | futexWake hy hs _ _ => cases step_unique prim lib (noSys hy) hs (out hy)

open Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep
  (acquire_dispatch release_dispatch readBytes_of_writeBytes)
open Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep
  (exchange_dispatch acquire_fails_dispatch)

/-! ## Words and agreement -/

theorem bytes_inj {w w' : LockWord} (h : w.bytes = w'.bytes) : w = w' := by
  cases w <;> cases w' <;> first | rfl | exact absurd h (by decide)

theorem le_two : le 4 (2 : Word) = LockWord.contended.bytes := by decide

theorem readable_of {m : Memory} {a : Nat} {bytes : List Byte} (old : m.readBytes a 4 = some bytes) :
    m.Permitted .read a 4 := by
  unfold Memory.readBytes Memory.readWith at old
  split at old
  · assumption
  · contradiction

/-- Writing a lock word into a writable, readable word reads back. -/
theorem word_after {m : Memory} {a : Nat} {w : LockWord} (w' : LockWord)
    (old : m.readBytes a 4 = some w.bytes) (writable : m.Permitted .write a 4) :
    ∃ after, m.writeBytes a w'.bytes = some after ∧ after.readBytes a 4 = some w'.bytes := by
  have written : m.writeBytes a w'.bytes =
      some { m with bytes := Memory.install m.bytes a w'.bytes } := by
    unfold Memory.writeBytes
    have : m.checkSpan .write a w'.bytes.length = true := by cases w' <;> exact writable
    simp only [this, ↓reduceIte]
  refine ⟨_, written, ?_⟩
  have readable : m.Permitted .read a w'.bytes.length := by cases w' <;> exact readable_of old
  have := readBytes_of_writeBytes readable written
  cases w' <;> exact this

theorem sitePhase_off {a : Nat} {c : Core} {p : Phase} (off : ¬ SiteRip c.core.rip) :
    SitePhase a c p := by
  refine ⟨fun h => absurd (Or.inl h.1) off, fun h => absurd (Or.inr (Or.inl h.1)) off,
    fun h => absurd (Or.inr (Or.inr (Or.inl h.1))) off,
    fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inl h.1)))) off,
    fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inr h.1)))) off⟩

theorem agrees_run {a : Nat} {r : TRec Core} {c : Core} {p : Phase} (off : ¬ SiteRip c.core.rip)
    (ne : p ≠ .blocked) : Agrees a (some { r with st := .run c }) p :=
  ⟨ne, sitePhase_off off⟩

theorem agrees_site {a : Nat} {C : MtCfg Core γ TsoS} {s : St} {u : Nat} {r : TRec Core} {c : Core}
    (abs : Abs a C s) (sel : C.th u = some r) (run : r.st = .run c) :
    s.phase u ≠ .blocked ∧ SitePhase a c (s.phase u) := by
  have := abs.threads u
  rw [sel] at this
  simp only [Agrees, run] at this
  exact this

/-- One thread's record and phase change; the rest of the abstraction is checked. -/
theorem abs_update {a : Nat} {C C' : MtCfg Core γ TsoS} {s : St} {t : Nat} {r' : TRec Core}
    {w : LockWord} {p : Phase} (abs : Abs a C s) (th : C'.th = setTh C.th t r')
    (word : C'.ms.mem.readBytes a 4 = some w.bytes) (pending : NoPending a C'.ms)
    (agrees : Agrees a (some r') p) : Abs a C' ⟨w, upd s.phase t p⟩ := by
  refine ⟨word, pending, fun u => ?_⟩
  rw [th]
  by_cases h : u = t
  · subst h
    rw [setTh_self]
    simpa [upd] using agrees
  · rw [setTh_other _ _ h]
    simpa [upd, h] using abs.threads u

/-! ## The three locked sites -/

theorem acquire_sim {env : Env γ} (envOk : SiteEnv env) {a : Nat} {C C' : MtCfg Core γ TsoS}
    {s : St} {u : Nat} {r : TRec Core} {c : Core} (ready : Ready a C) (abs : Abs a C s)
    (sel : C.th u = some r) (run : r.st = .run c) (at' : AtAcquire a c)
    (step : StepOf env u r c C C') : ∃ s', Reach s s' ∧ Abs a C' s' := by
  have phase := (agrees_site abs sel run).2.1 at'
  obtain ⟨rip, rax, rdx, r12⟩ := at'
  have site : SiteRip c.core.rip := Or.inl rip
  have prim := envOk.noPrim c site
  have lib := envOk.noLib c site
  have code : C.ms.buf u = [] → Loaded C.ms.mem c.core.rip acquireBytes := fun e => by
    have := (ready.code u).1
    rwa [tso.view_synced e, ← rip] at this
  have noSys : C.ms.buf u = [] → C.ms.mem.fetchBytes c.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := fun e => by
    rw [fetch_two 0 (code e) (by simp) (by decide)]; decide
  have old : C.ms.mem.readBytes (c.core.read .r12).toNat 4 = some s.word.bytes := r12 ▸ abs.word
  have writable : C.ms.mem.Permitted .write (c.core.read .r12).toNat 4 := r12 ▸ ready.writable
  by_cases free : s.word = .unlocked
  · obtain ⟨after, written, back⟩ := word_after .locked old writable
    have out : C.ms.buf u = [] → Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g
        (.step (acquired c) (env.acc c C.ms.mem) after) := fun e => by
      obtain ⟨after', written', disp, _⟩ := acquire_dispatch env u C.g c C.ms.mem (code e) prim lib
        rax rdx (free ▸ old) writable
      rw [written] at written'
      cases written'
      exact disp
    obtain rfl := locked_site envOk (Or.inl rip) site noSys out step
    refine ⟨_, .single (Step.fastAcquire phase free), abs_update abs rfl (r12 ▸ back) abs.pending
      (agrees_run ?_ (by decide))⟩
    show ¬ SiteRip (c.core.rip + 6)
    rw [rip]; simp only [SiteRip]; decide
  · obtain ⟨after, written, back⟩ := word_after s.word old writable
    have out : C.ms.buf u = [] → Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g
        (.step (Contended.failedAcquire c s.word) (env.acc c C.ms.mem) after) := fun e => by
      obtain ⟨after', written', disp, _⟩ := acquire_fails_dispatch env u C.g c C.ms.mem s.word free
        (code e) prim lib rax old writable
      rw [written] at written'
      cases written'
      exact disp
    obtain rfl := locked_site envOk (Or.inl rip) site noSys out step
    refine ⟨_, .single (Step.fastFail phase free), abs_update abs rfl (r12 ▸ back) abs.pending
      (agrees_run ?_ (by decide))⟩
    show ¬ SiteRip (c.core.rip + 6)
    rw [rip]; simp only [SiteRip]; decide

theorem exchange_sim {env : Env γ} (envOk : SiteEnv env) {a : Nat} {C C' : MtCfg Core γ TsoS}
    {s : St} {u : Nat} {r : TRec Core} {c : Core} (ready : Ready a C) (abs : Abs a C s)
    (sel : C.th u = some r) (run : r.st = .run c) (at' : AtExchange a c)
    (step : StepOf env u r c C C') : ∃ s', Reach s s' ∧ Abs a C' s' := by
  have phase := (agrees_site abs sel run).2.2.1 at'
  obtain ⟨rip, rax, rdi⟩ := at'
  have site : SiteRip c.core.rip := Or.inr (Or.inl rip)
  have prim := envOk.noPrim c site
  have lib := envOk.noLib c site
  have code : C.ms.buf u = [] → Loaded C.ms.mem 0x98fc0 Contended.waitBytes := fun e => by
    have := (ready.code u).2.2.1
    rwa [tso.view_synced e] at this
  have noSys : C.ms.buf u = [] → C.ms.mem.fetchBytes c.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := fun e => by
    rw [fetch_two 0x10 (code e) (by rw [rip]; decide) (by decide)]; decide
  have old : C.ms.mem.readBytes (c.core.read .rdi).toNat 4 = some s.word.bytes := rdi ▸ abs.word
  have writable : C.ms.mem.Permitted .write (c.core.read .rdi).toNat 4 := rdi ▸ ready.writable
  obtain ⟨after, written, back⟩ := word_after .contended old writable
  have out : C.ms.buf u = [] → Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g
      (.step (Contended.exchanged c s.word) (env.acc c C.ms.mem) after) := fun e => by
    obtain ⟨after', written', disp, _⟩ := exchange_dispatch env u C.g c C.ms.mem s.word (code e) rip
      prim lib rax old writable
    rw [written] at written'
    cases written'
    exact disp
  obtain rfl := locked_site envOk (Or.inr (Or.inl rip)) site noSys out step
  refine ⟨_, .single (Step.exchange phase), abs_update abs rfl (rdi ▸ back) abs.pending
    (agrees_run ?_ (by split <;> decide))⟩
  show ¬ SiteRip (c.core.rip + 2)
  rw [rip]; simp only [SiteRip]; decide

theorem release_sim {env : Env γ} (envOk : SiteEnv env) {a : Nat} {C C' : MtCfg Core γ TsoS}
    {s : St} {u : Nat} {r : TRec Core} {c : Core} (ready : Ready a C) (abs : Abs a C s)
    (sel : C.th u = some r) (run : r.st = .run c) (at' : AtRelease a c)
    (step : StepOf env u r c C C') : ∃ s', Reach s s' ∧ Abs a C' s' := by
  have phase := (agrees_site abs sel run).2.2.2.1 at'
  obtain ⟨rip, rdx, r12⟩ := at'
  have site : SiteRip c.core.rip := Or.inr (Or.inr (Or.inl rip))
  have prim := envOk.noPrim c site
  have lib := envOk.noLib c site
  have code : C.ms.buf u = [] → Loaded C.ms.mem c.core.rip releaseBytes := fun e => by
    have := (ready.code u).2.1
    rwa [tso.view_synced e, ← rip] at this
  have noSys : C.ms.buf u = [] → C.ms.mem.fetchBytes c.core.rip.toNat 2 ≠
      some Silmaril.Process.Mt.X86.syscallBytes := fun e => by
    rw [fetch_two 0 (code e) (by simp) (by decide)]; decide
  have old : C.ms.mem.readBytes (c.core.read .r12).toNat 4 = some s.word.bytes := r12 ▸ abs.word
  have writable : C.ms.mem.Permitted .write (c.core.read .r12).toNat 4 := r12 ▸ ready.writable
  obtain ⟨after, written, back⟩ := word_after .unlocked old writable
  have out : C.ms.buf u = [] → Silmaril.Process.Mt.X86.step env u c C.ms.mem C.g
      (.step (released c s.word) (env.acc c C.ms.mem) after) := fun e => by
    obtain ⟨after', written', disp, _⟩ := release_dispatch env u C.g c C.ms.mem s.word (code e)
      prim lib rdx old writable
    rw [written] at written'
    cases written'
    exact disp
  obtain rfl := locked_site envOk (Or.inr (Or.inr rip)) site noSys out step
  refine ⟨_, .single (Step.release phase), abs_update abs rfl (r12 ▸ back) abs.pending
    (agrees_run ?_ (by split <;> decide))⟩
  show ¬ SiteRip (c.core.rip + 4)
  rw [rip]; simp only [SiteRip]; decide

/-! ## The two `futex` sites -/

open Silmaril.Process.Mt.X86 (syscallBytes sysK pastSys cloneChild sysArgs) in
theorem sysArgs_eq {c : Core} {a op v : Word} {args : List Word}
    (h : a :: op :: v :: args = sysArgs c.core) :
    a = c.core.read .rdi ∧ op = c.core.read .rsi ∧ v = c.core.read .rdx := by
  simp only [sysArgs, List.map_cons, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

open Silmaril.Process.Mt.X86 (syscallBytes sysK pastSys cloneChild sysArgs) in
theorem wait_sim {env : Env γ} (envOk : SiteEnv env) {a : Nat} {C C' : MtCfg Core γ TsoS}
    {s : St} {u : Nat} {r : TRec Core} {c : Core} (ready : Ready a C) (abs : Abs a C s)
    (sel : C.th u = some r) (run : r.st = .run c) (at' : AtWait a c)
    (step : StepOf env u r c C C') : ∃ s', Reach s s' ∧ Abs a C' s' := by
  have phase := (agrees_site abs sel run).2.2.2.2.1 at'
  obtain ⟨rip, rax, rsi, rdx, rdi⟩ := at'
  have site : SiteRip c.core.rip := Or.inr (Or.inr (Or.inr (Or.inl rip)))
  have prim := envOk.noPrim c site
  have lib := envOk.noLib c site
  have fetchV : ∀ t, (tso.view C.ms t).fetchBytes c.core.rip.toNat 2 = some syscallBytes := by
    intro t
    rw [fetch_two 0x29 (ready.code t).2.2.1 (by rw [rip]; decide) (by decide)]; decide
  have fetchM : C.ms.buf u = [] → C.ms.mem.fetchBytes c.core.rip.toNat 2 = some syscallBytes :=
    fun e => by have := fetchV u; rwa [tso.view_synced e] at this
  have resumes : ∀ fl w, (sysK (pastSys c) fl w).core.rip = waitResume := by
    intro fl w; show c.core.rip + 2 = _; rw [rip]; decide
  cases step with
  | user hs _ =>
    obtain ⟨_, h⟩ := step_syscall prim lib (fetchV u) rax hs
    cases h
  | other hy hs _ notFutex =>
    obtain ⟨_, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    exact (notFutex _ _ _ h).elim
  | @futexBlock a' op v args k ch hy hs hop hw =>
    obtain ⟨fl, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    injection h with _ hargs hk _
    obtain ⟨ha, -, hv⟩ := sysArgs_eq hargs
    subst hk
    have addr : a'.toNat = a := by rw [ha, rdi]
    rw [addr, hv, rdx, le_two, abs.word] at hw
    have two := bytes_inj (Option.some.inj hw)
    refine ⟨_, .single (Step.block phase two), abs_update abs rfl abs.word abs.pending ?_⟩
    refine ⟨fun _ => ⟨rfl, resumes fl⟩, fun ne => absurd addr ne⟩
  | @futexAgain a' op v args k ch w hy hs hop hw hne =>
    obtain ⟨fl, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    injection h with _ hargs hk _
    obtain ⟨ha, -, hv⟩ := sysArgs_eq hargs
    subst hk
    have addr : a'.toNat = a := by rw [ha, rdi]
    rw [addr, abs.word] at hw
    rw [← Option.some.inj hw, hv, rdx, le_two] at hne
    have other : s.word ≠ .contended := fun h => hne (by rw [h])
    refine ⟨_, .single (Step.again phase other), abs_update abs rfl abs.word abs.pending
      (agrees_run ?_ (by decide))⟩
    rw [resumes]; simp only [SiteRip, waitResume]; decide
  | @futexWake a' op n args k ch ws hy hs hop hws =>
    obtain ⟨fl, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    injection h with _ hargs _ _
    obtain ⟨-, hop', -⟩ := sysArgs_eq hargs
    rw [hop', rsi] at hop
    exact absurd hop (by decide)

open Silmaril.Process.Mt.X86 (syscallBytes sysK pastSys cloneChild sysArgs) in
theorem wake_sim {env : Env γ} (envOk : SiteEnv env) {a : Nat} {C C' : MtCfg Core γ TsoS}
    {s : St} {u : Nat} {r : TRec Core} {c : Core} (ready : Ready a C) (abs : Abs a C s)
    (sel : C.th u = some r) (run : r.st = .run c) (at' : AtWake a c)
    (step : StepOf env u r c C C') : ∃ s', Reach s s' ∧ Abs a C' s' := by
  have phase := (agrees_site abs sel run).2.2.2.2.2 at'
  obtain ⟨rip, rax, rsi, rdx, rdi⟩ := at'
  have site : SiteRip c.core.rip := Or.inr (Or.inr (Or.inr (Or.inr rip)))
  have prim := envOk.noPrim c site
  have lib := envOk.noLib c site
  have fetchV : ∀ t, (tso.view C.ms t).fetchBytes c.core.rip.toNat 2 = some syscallBytes := by
    intro t
    rw [fetch_two 0x16 (ready.code t).2.2.2 (by rw [rip]; decide) (by decide)]; decide
  have fetchM : C.ms.buf u = [] → C.ms.mem.fetchBytes c.core.rip.toNat 2 = some syscallBytes :=
    fun e => by have := fetchV u; rwa [tso.view_synced e] at this
  cases step with
  | user hs _ =>
    obtain ⟨_, h⟩ := step_syscall prim lib (fetchV u) rax hs
    cases h
  | other hy hs _ notFutex =>
    obtain ⟨_, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    exact (notFutex _ _ _ h).elim
  | @futexBlock a' op v args k ch hy hs hop hw =>
    obtain ⟨fl, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    injection h with _ hargs _ _
    obtain ⟨-, hop', -⟩ := sysArgs_eq hargs
    rw [hop', rsi] at hop
    exact absurd hop (by decide)
  | @futexAgain a' op v args k ch w hy hs hop hw hne =>
    obtain ⟨fl, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    injection h with _ hargs _ _
    obtain ⟨-, hop', -⟩ := sysArgs_eq hargs
    rw [hop', rsi] at hop
    exact absurd hop (by decide)
  | @futexWake a' op n args k ch ws hy hs hop hws =>
    obtain ⟨fl, h⟩ := step_syscall prim lib (fetchM hy) rax hs
    injection h with _ hargs hk _
    obtain ⟨ha, -, hn⟩ := sysArgs_eq hargs
    subst hk
    have addr : a'.toNat = a := by rw [ha, rdi]
    obtain ⟨distinct, length, waiting⟩ := hws
    rw [addr] at waiting
    rw [hn, rdx] at length
    have blockedOf : ∀ v, Waiting C.th a v →
        ∃ rv kv, C.th v = some rv ∧ rv.st = .wait a kv ∧ s.phase v = .blocked ∧
          ∀ w, (kv w).core.rip = waitResume := by
      intro v ⟨rv, kv, hv, hst⟩
      have ag := abs.threads v
      rw [hv] at ag
      simp only [Agrees, hst] at ag
      exact ⟨rv, kv, hv, hst, (ag.1 trivial).1, (ag.1 trivial).2⟩
    have notMine : u ∉ ws := by
      intro mem
      obtain ⟨rv, kv, hv, hst, _⟩ := blockedOf u (waiting u mem)
      rw [sel] at hv; cases hv; rw [run] at hst; cases hst
    refine ⟨_, .single (Step.wake phase distinct (by simpa using length)
      (fun v mem => by obtain ⟨_, _, _, _, b, _⟩ := blockedOf v (waiting v mem); exact b)), abs.word, abs.pending, fun v => ?_⟩
    show Agrees a (setTh (wakeAll C.th ws) u _ v) (wakePhases (upd s.phase u .out) ws v)
    by_cases hv : v = u
    · subst hv
      rw [setTh_self]
      simp only [wakePhases, notMine, ite_false, upd, ite_true]
      refine agrees_run ?_ (by decide)
      show ¬ SiteRip (c.core.rip + 2)
      rw [rip]; simp only [SiteRip]; decide
    · rw [setTh_other _ _ hv]
      by_cases mem : v ∈ ws
      · obtain ⟨rv, kv, hrv, hst, -, back⟩ := blockedOf v (waiting v mem)
        simp only [wakePhases, mem, ite_true, wakeAll, hrv, Option.map_some, TRec.wake, hst]
        refine agrees_run ?_ (by decide)
        rw [back]; simp only [SiteRip, waitResume]; decide
      · simp only [wakePhases, mem, ite_false, wakeAll, upd, hv]
        exact abs.threads v

/-! ## Flushes, spurious wake-ups, client steps -/

theorem flush_sim {a : Nat} {C : MtCfg Core γ TsoS} {s : St} {ms' : TsoS} (abs : Abs a C s)
    (hf : tso.silent C.ms ms') : Abs a { C with ms := ms' } s := by
  obtain ⟨t, e, rest, hb, rfl⟩ := hf
  have apart : Apart a e := abs.pending t e (by rw [hb]; exact List.mem_cons_self)
  refine ⟨?_, ?_, abs.threads⟩
  · have within : Memory.WritesWithin C.ms.mem
        { C.ms.mem with bytes := Memory.install C.ms.mem.bytes e.1 e.2 }
        (fun l => e.1 ≤ l ∧ l < e.1 + e.2.length) :=
      ⟨rfl, fun l hl => Memory.install_outside _ _ _ _ (by omega)⟩
    show Memory.readBytes _ a 4 = _
    rw [within.readBytes (fun offset lt => by unfold Apart at apart; omega)]
    exact abs.word
  · intro t' e' mem
    show Apart a e'
    simp only [upd] at mem
    split at mem
    · next same =>
      subst same
      exact abs.pending _ e' (by rw [hb]; exact List.mem_cons_of_mem _ mem)
    · exact abs.pending t' e' mem

theorem spurious_sim {a : Nat} {C : MtCfg Core γ TsoS} {s : St} {u : Nat} {r : TRec Core}
    {k : Word → Core} (abs : Abs a C s) (sel : C.th u = some r) (wait : r.st = .wait a k) :
    ∃ s', Reach s s' ∧ Abs a { C with th := setTh C.th u { r with st := .run (k 0) } } s' := by
  have ag := abs.threads u
  rw [sel] at ag
  simp only [Agrees, wait] at ag
  obtain ⟨blocked, back⟩ := ag.1 trivial
  refine ⟨_, .single (Step.resume blocked), abs_update abs rfl abs.word abs.pending
    (agrees_run ?_ (by decide))⟩
  rw [back]; simp only [SiteRip, waitResume]; decide

theorem moves_reach {w : LockWord} {phase phase' : Nat → Phase} (moves : Moves phase phase') :
    Reach ⟨w, phase⟩ ⟨w, phase'⟩ := by
  obtain ⟨ts, keep, edges⟩ := moves
  have part : ∀ xs : List Nat, (∀ t ∈ xs, phase' t = phase t ∨ Edge (phase t) (phase' t)) →
      Reach ⟨w, phase⟩ ⟨w, fun t => if t ∈ xs then phase' t else phase t⟩ := by
    intro xs
    induction xs with
    | nil => intro _; simp only [List.not_mem_nil, ite_false]; exact .refl
    | cons x xs ih =>
      intro hx
      have prev := ih (fun t mem => hx t (List.mem_cons_of_mem _ mem))
      by_cases old : x ∈ xs
      · have same : (fun t => if t ∈ x :: xs then phase' t else phase t) =
            (fun t => if t ∈ xs then phase' t else phase t) := by
          funext t; by_cases h : t = x
          · subst h; simp [old]
          · simp [h]
        rw [same]; exact prev
      · have target : (fun t => if t ∈ x :: xs then phase' t else phase t) =
            upd (fun t => if t ∈ xs then phase' t else phase t) x (phase' x) := by
          funext t; by_cases h : t = x
          · subst h; simp [upd]
          · simp [upd, h]
        rw [target]
        have here : (fun t => if t ∈ xs then phase' t else phase t) x = phase x := by
          simp [old]
        rcases hx x List.mem_cons_self with same | edge
        · have fix : upd (fun t => if t ∈ xs then phase' t else phase t) x (phase' x) =
              (fun t => if t ∈ xs then phase' t else phase t) := by
            funext t; by_cases h : t = x
            · subst h; simp [upd, old, same]
            · simp [upd, h]
          rw [fix]; exact prev
        · refine prev.tail ?_
          generalize hp : phase x = p at edge
          generalize hq : phase' x = q at edge
          rw [hp] at here
          cases p <;> cases q <;> simp only [Edge] at edge
          · exact Step.begin (s := ⟨w, _⟩) here
          · exact Step.peek (s := ⟨w, _⟩) here
          · exact Step.resume (s := ⟨w, _⟩) here
  have all := part ts edges
  have eq : (fun t => if t ∈ ts then phase' t else phase t) = phase' := by
    funext t; by_cases h : t ∈ ts
    · simp [h]
    · simp [h, keep t h]
  rwa [eq] at all

theorem quiet_sim {a : Nat} {C C' : MtCfg Core γ TsoS} {s : St} (abs : Abs a C s)
    (quiet : Quiet a C C' s) : ∃ s', Reach s s' ∧ Abs a C' s' := by
  obtain ⟨word, pending, phase', moves, agrees⟩ := quiet
  exact ⟨⟨s.word, phase'⟩, moves_reach moves, ⟨word.trans abs.word, pending, agrees⟩⟩

/-! ## One process step, and runs -/

theorem step_sim {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C C' : MtCfg Core γ TsoS} {s : St} (ready : Ready a C) (abs : Abs a C s)
    (frame : Frame env P base a C s) (step : MtProc env tso P base C C') :
    ∃ s', Reach s s' ∧ Abs a C' s' := by
  by_cases hf : Flush C C'
  · obtain ⟨ms', silent, rfl⟩ := hf
    exact ⟨s, .refl, flush_sim abs silent⟩
  by_cases hsp : SpuriousOn a C C'
  · obtain ⟨u, r, k, sel, wait, rfl⟩ := hsp
    exact spurious_sim abs sel wait
  by_cases hmoved : ∀ u, SiteThread a C u → C'.th u = C.th u
  · exact quiet_sim abs (frame C' step hf hsp hmoved)
  · simp only [not_forall] at hmoved
    obtain ⟨u, ⟨r, c, sel, run, at'⟩, moved⟩ := hmoved
    have sof : StepOf env u r c C C' := step_by step sel run moved
    rcases at' with h | h | h | h | h
    · exact acquire_sim envOk ready abs sel run h sof
    · exact exchange_sim envOk ready abs sel run h sof
    · exact release_sim envOk ready abs sel run h sof
    · exact wait_sim envOk ready abs sel run h sof
    · exact wake_sim envOk ready abs sel run h sof

theorem reach_sim {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C0 C : MtCfg Core γ TsoS} {s0 : St}
    (ready : ∀ C, MtReach (mtX env) tso P base C0 C → Ready a C)
    (frame : ∀ C s, MtReach (mtX env) tso P base C0 C → Reach s0 s → Abs a C s →
      Frame env P base a C s)
    (abs0 : Abs a C0 s0) (run : MtReach (mtX env) tso P base C0 C) :
    ∃ s, Reach s0 s ∧ Abs a C s := by
  induction run with
  | refl => exact ⟨s0, .refl, abs0⟩
  | @tail C1 C2 run' step ih =>
    obtain ⟨s, reach, abs⟩ := ih
    obtain ⟨s', reach', abs'⟩ :=
      step_sim envOk (ready C1 run') abs (frame C1 s run' reach abs) step
    exact ⟨s', reach.trans reach', abs'⟩

/-- A step that moves a thread at a lock site needs no frame premise. -/
theorem site_sim {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C C' : MtCfg Core γ TsoS} {s : St} {u : Nat} {r : TRec Core} {c : Core}
    (ready : Ready a C) (abs : Abs a C s) (sel : C.th u = some r) (run : r.st = .run c)
    (at' : AtSite a c) (step : MtProc env tso P base C C') (moved : C'.th u ≠ C.th u) :
    ∃ s', Reach s s' ∧ Abs a C' s' := by
  have sof : StepOf env u r c C C' := step_by step sel run moved
  rcases at' with h | h | h | h | h
  · exact acquire_sim envOk ready abs sel run h sof
  · exact exchange_sim envOk ready abs sel run h sof
  · exact release_sim envOk ready abs sel run h sof
  · exact wait_sim envOk ready abs sel run h sof
  · exact wake_sim envOk ready abs sel run h sof

/-! ## Mutual exclusion on configurations -/

theorem release_exclusive {a : Nat} {C : MtCfg Core γ TsoS} {s : St} (abs : Abs a C s)
    (inv : Inv s) {t u : Nat} {rt ru : TRec Core} {ct cu : Core} (ht : C.th t = some rt)
    (hrt : rt.st = .run ct) (att : AtRelease a ct) (hu : C.th u = some ru) (hru : ru.st = .run cu)
    (atu : AtRelease a cu) : t = u :=
  Protocol.mutual_exclusion inv ((agrees_site abs ht hrt).2.2.2.1 att)
    ((agrees_site abs hu hru).2.2.2.1 atu)

theorem release_reads_busy {a : Nat} {C : MtCfg Core γ TsoS} {s : St} (abs : Abs a C s)
    (inv : Inv s) {t : Nat} {rt : TRec Core} {ct : Core} (ht : C.th t = some rt)
    (hrt : rt.st = .run ct) (att : AtRelease a ct) :
    C.ms.mem.readBytes a 4 = some LockWord.locked.bytes ∨
      C.ms.mem.readBytes a 4 = some LockWord.contended.bytes := by
  have held := (agrees_site abs ht hrt).2.2.2.1 att
  have busy : s.word ≠ .unlocked := fun free => (Protocol.unlocked_iff inv).1 free t held
  rw [abs.word]
  cases hw : s.word
  · exact absurd hw busy
  · exact .inl rfl
  · exact .inr rfl

/-! ## The decoded access lists satisfy `SiteEnv.locked` -/

theorem acquire_barrier (st : State) : barrier (MemEvent.atomic9Accesses acquire st 6) = true := by
  rw [acquireAccess]; rfl

theorem release_barrier (st : State) : barrier (MemEvent.atomic9Accesses release st 4) = true := by
  rw [releaseAccess]; rfl

theorem exchange_barrier (st : State) :
    barrier (MemEvent.atomic9Accesses Contended.exchange st 2) = true := by
  rw [Contended.exchangeAccess]; rfl

end Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety

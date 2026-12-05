module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.Thms
import Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety

/-! # Safety of the pinned arena lock over TSO interleavings

PROVED (standard axioms; proofs in
`Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety`), for the
multithreaded x86-64 process `MtProc env tso P base` and the arena word at `a`:

* `site_sim` — **with no frame premise**: any process step that changes the
  record of a running thread at a lock site of `a` (`AtSite`) is matched by a
  protocol run from the related state. The proof inverts the actual step:
  `step_by` shows such a step is a step *of* that thread (case analysis over
  every `MtStep` rule, including other threads' `FUTEX_WAKE`, `exit` and
  `clone`), and at each site the thread's next action is fixed by the pinned
  bytes: the `lock cmpxchg` succeeding (word 0 → 1, `fastAcquire`) or failing
  (word kept, `fastFail`), the exchange of 2 (`exchange`), the release
  exchange (`release`), `FUTEX_WAIT` blocking (`block`, word 2) or returning
  `-EAGAIN` (`again`), and `FUTEX_WAKE` waking any list of at most one waiter
  (`wake`; the list may be empty). A plain step at a locked site must commit
  to the shared memory (its access list is a barrier), so a store buffer
  cannot defer the lock write;
* `flush_sim` — every store-buffer flush keeps the abstraction (no pending
  store touches the word); `spurious_sim` — a spurious wake-up of a waiter on
  `a` is the protocol's `resume`;
* `step_sim` — every process step, given the client/frame premise `Frame` for
  the steps not listed above; `reach_sim` — every run, given `Ready` and
  `Frame` along it;
* `reach_safe` — from a correctly initialized lock (`Init`), every reachable
  configuration is related to a protocol state satisfying the 0/1/2 ownership
  invariant `Inv`;
* `release_exclusive`, `reach_release_exclusive` — **mutual exclusion on
  configurations**: two threads at the release instruction of the same arena
  word are the same thread; `release_reads_busy` — the release always reads
  1 or 2.

**Assumptions** (all explicit premises): `SiteEnv env` (no primitive or library
contract at the five sites; barrier access lists for the three locked
instructions, which the decoded lists are: `acquire_barrier`,
`release_barrier`, `exchange_barrier`); `Ready a C` at every reachable
configuration (the pinned code in every thread's view, the word writable);
`Abs a C0 s0` with `Init s0` (correct arena initialization: word 0, no
pending store to it, no holder); `Frame` at every reachable
configuration (no unmodeled write or pending store to the word, no other
`FUTEX_WAIT` on it, and the client's ghost moves: a thread reaching
`AtRelease` is the owner, one reaching `AtExchange` is in the slow path, and so on).

**Not claimed:** that `Frame` holds for any particular program (the paths
between sites, the `call`s and `_int_malloc` are not stepped here; that is
the remaining bridge), no lost wake-ups (`Protocol.wake_nobody`: the model's
wake may wake nobody), progress or fairness, Linux's `futex` or signals (the
`futex` arms are the trusted process model), and the arena traversal that
puts the word in R12/RDI.
-/

public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol
open Silmaril.Process.Mt (MtCfg MtReach TRec TsoS PrimTable Base tso barrier)
open Silmaril.Process.Mt.X86 (Env Core mtX MtProc)
open Silmaril.X86 (State)

variable {γ : Type}

/-- **Steps of a thread at a lock site**: no frame premise. -/
theorem site_sim {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C C' : MtCfg Core γ TsoS} {s : St} {u : Nat} {r : TRec Core} {c : Core}
    (ready : Ready a C) (abs : Abs a C s) (sel : C.th u = some r) (run : r.st = .run c)
    (at' : AtSite a c) (step : MtProc env tso P base C C') (moved : C'.th u ≠ C.th u) :
    ∃ s', Reach s s' ∧ Abs a C' s' :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.site_sim envOk ready abs sel
    run at' step moved

/-- A store-buffer flush keeps the abstraction. -/
theorem flush_sim {a : Nat} {C : MtCfg Core γ TsoS} {s : St} {ms' : TsoS} (abs : Abs a C s)
    (silent : tso.silent C.ms ms') : Abs a { C with ms := ms' } s :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.flush_sim abs silent

/-- A spurious wake-up of a waiter on the word is the protocol's `resume`. -/
theorem spurious_sim {a : Nat} {C : MtCfg Core γ TsoS} {s : St} {u : Nat} {r : TRec Core}
    {k : Silmaril.X86.Word → Core} (abs : Abs a C s) (sel : C.th u = some r)
    (wait : r.st = .wait a k) :
    ∃ s', Reach s s' ∧
      Abs a { C with th := Silmaril.Process.Mt.setTh C.th u { r with st := .run (k 0) } } s' :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.spurious_sim abs sel wait

/-- **One process step**, under the client/frame premise. -/
theorem step_sim {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C C' : MtCfg Core γ TsoS} {s : St} (ready : Ready a C) (abs : Abs a C s)
    (frame : Frame env P base a C s) (step : MtProc env tso P base C C') :
    ∃ s', Reach s s' ∧ Abs a C' s' :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.step_sim envOk ready abs
    frame step

/-- **Every run** is matched by a protocol run. -/
theorem reach_sim {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C0 C : MtCfg Core γ TsoS} {s0 : St}
    (ready : ∀ C, MtReach (mtX env) tso P base C0 C → Ready a C)
    (frame : ∀ C s, MtReach (mtX env) tso P base C0 C → Reach s0 s → Abs a C s →
      Frame env P base a C s)
    (abs0 : Abs a C0 s0) (run : MtReach (mtX env) tso P base C0 C) :
    ∃ s, Reach s0 s ∧ Abs a C s :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.reach_sim envOk ready frame
    abs0 run

/-- **The ownership invariant on every reachable configuration** of a correctly
initialized arena lock. -/
theorem reach_safe {env : Env γ} {P : PrimTable γ} {base : Base γ} (envOk : SiteEnv env)
    {a : Nat} {C0 C : MtCfg Core γ TsoS} {s0 : St}
    (ready : ∀ C, MtReach (mtX env) tso P base C0 C → Ready a C)
    (frame : ∀ C s, MtReach (mtX env) tso P base C0 C → Reach s0 s → Abs a C s →
      Frame env P base a C s)
    (abs0 : Abs a C0 s0) (init : Init s0) (run : MtReach (mtX env) tso P base C0 C) :
    ∃ s, Reach s0 s ∧ Abs a C s ∧ Inv s :=
  let ⟨s, reach, abs⟩ := reach_sim envOk ready frame abs0 run
  ⟨s, reach, abs, init_reach_inv init reach⟩

/-- **Mutual exclusion** in a related configuration: at most one thread is at
the release of the word. -/
theorem release_exclusive {a : Nat} {C : MtCfg Core γ TsoS} {s : St} (abs : Abs a C s)
    (inv : Inv s) {t u : Nat} {rt ru : TRec Core} {ct cu : Core} (ht : C.th t = some rt)
    (hrt : rt.st = .run ct) (att : AtRelease a ct) (hu : C.th u = some ru) (hru : ru.st = .run cu)
    (atu : AtRelease a cu) : t = u :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.release_exclusive abs inv
    ht hrt att hu hru atu

/-- The release only ever reads 1 or 2 (it never finds the lock free). -/
theorem release_reads_busy {a : Nat} {C : MtCfg Core γ TsoS} {s : St} (abs : Abs a C s)
    (inv : Inv s) {t : Nat} {rt : TRec Core} {ct : Core} (ht : C.th t = some rt)
    (hrt : rt.st = .run ct) (att : AtRelease a ct) :
    C.ms.mem.readBytes a 4 = some LockWord.locked.bytes ∨
      C.ms.mem.readBytes a 4 = some LockWord.contended.bytes :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.release_reads_busy abs inv
    ht hrt att

/-- **Mutual exclusion on every reachable configuration.** -/
theorem reach_release_exclusive {env : Env γ} {P : PrimTable γ} {base : Base γ}
    (envOk : SiteEnv env) {a : Nat} {C0 C : MtCfg Core γ TsoS} {s0 : St}
    (ready : ∀ C, MtReach (mtX env) tso P base C0 C → Ready a C)
    (frame : ∀ C s, MtReach (mtX env) tso P base C0 C → Reach s0 s → Abs a C s →
      Frame env P base a C s)
    (abs0 : Abs a C0 s0) (init : Init s0) (run : MtReach (mtX env) tso P base C0 C)
    {t u : Nat} {rt ru : TRec Core} {ct cu : Core} (ht : C.th t = some rt)
    (hrt : rt.st = .run ct) (att : AtRelease a ct) (hu : C.th u = some ru) (hru : ru.st = .run cu)
    (atu : AtRelease a cu) : t = u :=
  let ⟨_, _, abs, inv⟩ := reach_safe envOk ready frame abs0 init run
  release_exclusive abs inv ht hrt att hu hru atu

/-! ## The decoded access lists are barriers -/

theorem acquire_barrier (st : State) : barrier (Silmaril.X86.MemEvent.atomic9Accesses acquire st 6) = true :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.acquire_barrier st

theorem release_barrier (st : State) : barrier (Silmaril.X86.MemEvent.atomic9Accesses release st 4) = true :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.release_barrier st

theorem exchange_barrier (st : State) :
    barrier (Silmaril.X86.MemEvent.atomic9Accesses Contended.exchange st 2) = true :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety.exchange_barrier st

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety

module

public import Silmaril.Process.Mt.Drf.Proc.Defs
public import Silmaril.Process.Mt.Refine.Defs

/-!
# DRF transfer for the actual process model: the privately buffered fragment

`Drf/Proc` states DRF-SC for the multithreaded process model `MtStep` as the open
`Task.drfSc`; `Refine` gives the forward arrow `scTso` (SC is simulated by TSO) and notes that
the backward direction is false in general. This file states a **restricted backward
simulation** from `MtStep U tso` to `MtStep U sc` that is proved (`Drf/Own/Thms`), for the
fragment of processes in which **only thread-owned bytes are ever store-buffered**: every
plain, non-locked, non-fencing write goes to a byte the writing thread owns, ownership is
static and exclusive, and no action of a thread depends on, or writes, bytes another thread
owns. Shared data is reached only through synchronising actions (primitive calls, library
steps, system calls, locked or fencing instructions), which under `tso` run on a drained
buffer.

## What `Task.drfSc` asks, precisely

`Task.drfSc` is **endpoint recovery**: every *drained* TSO configuration reachable from
`C0.toTso` is, as an SC configuration (`MtCfg.ofTso`), reachable from `C0`. It is not a
configuration-by-configuration reflection: an intermediate TSO configuration with pending
writes is not, as it stands, an SC configuration, and `Refine`'s `Reflects` along
`CfgRel id scTso` (empty buffers) fails after a single buffered store (`Drf/Own/Example`). It
says nothing about faults, and nothing about runs that never drain.

## The boundary relation

`Abs own A c`: the SC configuration `A` is the TSO configuration `c` with **every pending write
installed** (`AbsMem`): same thread table, primitive state, ghost, mode bit and status; the same
mapping list; each byte some thread buffers has that thread's view of it, each other byte its
shared-memory value; and every buffered byte is owned by its thread (so at most one thread
buffers it, and the installed value is unambiguous). For a drained `c`, `A = c.ofTso`.

Under the fragment's hypotheses (`Disc`), `Abs` is a backward simulation (`Drf/Own/Thms`),
with the four concerns kept apart:

* **scheduler**: each non-flush TSO step is matched by **one** SC step (the proof uses the
  same thread and the same `MtStep` arm); both models use the same nondeterministic scheduler;
* **flushes**: a TSO flush is matched by **no** SC step (a stutter: `Abs` is kept with the same
  `A`). There is no stuttering measure; flushes may be postponed forever;
* **observation**: on drained configurations the observation (`MtCfg.obs`) is equal; on the
  others the SC side shows the installed memory;
* **faults**: `SyncFault` (a `stop`, or a primitive call outside its precondition by a thread
  whose buffer is drained) is reflected. `MtFault` under `tso` also counts a primitive call
  of an **undrained** thread whose precondition fails on the shared memory without its own
  pending writes; the precondition may hold once those writes are visible, so such a fault need
  not have an SC counterpart, and it is excluded here;
* **liveness**: nothing is claimed about termination, divergence or fairness.

## The hypotheses (`Disc`)

Ownership is static: `own t a`, exclusive (`disj`). `Others own t` is the set of bytes that
threads other than `t` own. All conditions below are asked only of SC-reachable configurations `A`
(from `C0`) and of running threads there, for memories `m` that differ from `A.ms` at most on
bytes other threads own (`AgreeOff`): that is exactly how a TSO view differs from the installed
memory.

* `plainOk`: plain steps satisfy `Refine`'s `ScOk` (the write set, replayed, is the step's
  effect): obstruction 1 of `Refine`, a property of the ISA's access lists;
* `wr`: a buffered plain step writes only bytes its thread owns;
* `step`, `lib`, `ctl`: the thread's next action, from `m`, is also its action from `A.ms`,
  with the memory result changed only on `Others` (`MemFrame`), and not writing `Others`;
* `kern`: the words the kernel arms touch (`futex` word, `clone`'s `ptid`, `exit`'s
  `clear_child_tid`), measured with `Drf/Proc`'s `UOut.Touches`, are not other threads' bytes;
* `pre`, `post`, `base`: primitive specifications and the base syscall relation have the same
  frame property.

These are the parametric names for what exact access extraction (`Task.x86Acc`,
`Csl/Proc`'s `LocalAcc`) has to provide for a concrete ISA; this file does not discharge them for
`X86.mtX`.

## What remains for `Task.drfSc`

`Task.drfSc` is false as stated (`Drf/Sync/Counter`), and so are `Drf/Sync`'s corrections
`Task.drfScSync` and `Task.drfScPrim`. Dynamic ownership, handed over at the giving thread's
synchronising steps, is `Drf/Own/Dyn` (`DDisc`, `drfSc_dyn`), with an actual release/acquire
transfer in `Drf/Own/Dyn/Example`. From `RaceFree` alone (no simultaneously enabled conflicting
actions), which provides no ownership witness, a first-race reordering argument is needed;
`Drf/Reorder` proves its commutation step and its first case, and `Drf/Sync/Counter`'s `ty`
shows where it fails (a step with several stores, read half flushed).
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own

open Silmaril.Process.Mt
open Silmaril.X86.MemEvent (Event writeSet)

variable {γ : Type}

/-- **Static byte ownership**: `own t a` says thread `t` owns byte `a`. -/
abbrev Owner := Nat → Nat → Prop

/-- The bytes owned by some thread other than `t`. -/
def Others (own : Owner) (t a : Nat) : Prop := ∃ u, u ≠ t ∧ own u a

/-- The pending entries `L` cover byte `a`. -/
def InBuf (L : List BufEntry) (a : Nat) : Prop := ∃ e ∈ L, e.1 ≤ a ∧ a < e.1 + e.2.length

/-- `n` differs from `m` at most on the bytes `B`, and has the same mapping list. -/
def AgreeOff (B : Nat → Prop) (m n : Memory) : Prop :=
  n.regions = m.regions ∧ ∀ a, ¬ B a → n.bytes[a]? = m.bytes[a]?

/-- `n` has `m`'s bytes on `B`. -/
def AgreeOn (B : Nat → Prop) (m n : Memory) : Prop := ∀ a, B a → n.bytes[a]? = m.bytes[a]?

/-- **Frame of a memory update.** A step took `m` to `m'`; the matching step from `n` (which
differs from `m` at most on `B`) gives `n'`, which is `m'` outside `B` and keeps `n`'s bytes on
`B`; and the step from `m` did not change `B`. -/
def MemFrame (B : Nat → Prop) (m n m' n' : Memory) : Prop :=
  AgreeOff B m' n' ∧ AgreeOn B n n' ∧ AgreeOn B m m'

/-- Outcomes that carry no memory: system calls, primitive calls, faults. -/
def UOut.Ctl {σ : Type} : UOut σ γ → Prop
  | .sys .. | .prim .. | .stop => True
  | _ => False

/-- **The privately buffered fragment** (see the module documentation): static exclusive
ownership `own`, under which, in every configuration SC reaches from `C0`, no action depends on
or writes another thread's bytes and buffered writes stay in the writer's bytes. -/
structure Disc (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (C0 : MtCfg U.St γ sc.S)
    (own : Owner) : Prop where
  disj : ∀ t u a, own t a → own u a → t = u
  plainOk : U.PlainOk ScOk
  wr : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others own t) A.ms m → ∀ s' es m',
      U.step t s m A.g (.step s' (some es) m') → barrier es = false → ∀ a, writeSet es a → own t a
  step : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others own t) A.ms m → ∀ s' es m', U.step t s m A.g (.step s' es m') →
      ∃ n', U.step t s A.ms A.g (.step s' es n') ∧ MemFrame (Others own t) m A.ms m' n'
  lib : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others own t) A.ms m → ∀ s' m' g', U.step t s m A.g (.lib s' m' g') →
      ∃ n', U.step t s A.ms A.g (.lib s' n' g') ∧ MemFrame (Others own t) m A.ms m' n'
  ctl : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others own t) A.ms m → ∀ o : UOut U.St γ, UOut.Ctl o →
      U.step t s m A.g o → U.step t s A.ms A.g o
  kern : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ nr args k ch, U.step t s A.ms A.g (.sys nr args k ch) →
      (nr = nrFutex ∨ nr = nrClone ∨ nr = nrExit) →
      ∀ a, (UOut.sys nr args k ch : UOut U.St γ).Touches P r a → ¬ Others own t a
  pre : ∀ A, MtReach U sc P base C0 A → ∀ t p sp, P p = some sp → ∀ args (m : Memory),
    AgreeOff (Others own t) A.ms m → (sp.pre t args ⟨m, A.ps, A.g, A.mt⟩ ↔ sp.pre t args (A.sh sc))
  post : ∀ A, MtReach U sc P base C0 A → ∀ t p sp, P p = some sp → ∀ args (m : Memory),
    AgreeOff (Others own t) A.ms m → ∀ ret sh2, sp.post t args ⟨m, A.ps, A.g, A.mt⟩ ret sh2 →
      ∃ sh2' : Sh γ, sp.post t args (A.sh sc) ret sh2' ∧ sh2'.ps = sh2.ps ∧ sh2'.g = sh2.g ∧
        MemFrame (Others own t) m A.ms sh2.mem sh2'.mem
  base : ∀ A, MtReach U sc P base C0 A → ∀ t nr args (m : Memory),
    AgreeOff (Others own t) A.ms m → ∀ ret m' g', base nr t args m A.g ret m' g' →
      ∃ n', base nr t args A.ms A.g ret n' g' ∧ MemFrame (Others own t) m A.ms m' n'

/-- **The installed memory**: `n` is the TSO state `s` with every pending write installed, and
every buffered byte is owned by its thread. -/
structure AbsMem (own : Owner) (s : TsoS) (n : Memory) : Prop where
  regions : n.regions = s.mem.regions
  owned : ∀ u a, InBuf (s.buf u) a → own u a
  buf : ∀ u a, InBuf (s.buf u) a → n.bytes[a]? = (overlay s.mem (s.buf u)).bytes[a]?
  mem : ∀ a, (∀ u, ¬ InBuf (s.buf u) a) → n.bytes[a]? = s.mem.bytes[a]?

/-- **The boundary relation**: the SC configuration `A` is the TSO configuration `c` with every
pending write installed. -/
def Abs {σ : Type} (own : Owner) (A : MtCfg σ γ sc.S) (c : MtCfg σ γ tso.S) : Prop :=
  c.th = A.th ∧ c.ps = A.ps ∧ c.g = A.g ∧ c.mt = A.mt ∧ c.status = A.status ∧
    AbsMem own c.ms A.ms

/-- A TSO step that is a flush. -/
def IsFlush {σ : Type} (c c' : MtCfg σ γ tso.S) : Prop :=
  ∃ ms', tso.silent c.ms ms' ∧ c' = { c with ms := ms' }

/-- **A synchronised fault** of a TSO configuration: a running thread's next action is `stop`,
or it calls a primitive that is unknown or outside its precondition **with its buffer
drained**. (`MtFault` under `tso` also counts undrained callers, whose precondition is then
evaluated on the shared memory without their own pending writes.) -/
def SyncFault (U : UIsa γ) (P : PrimTable γ) (C : MtCfg U.St γ tso.S) : Prop :=
  C.Live U ∧ ∃ t r s, C.th t = some r ∧ r.st = .run s ∧
    (U.step t s (tso.view C.ms t) C.g .stop ∨
      (tso.synced C.ms t ∧ ∃ p args k, U.step t s (tso.view C.ms t) C.g (.prim p args k) ∧
        ∀ sp, P p = some sp → ¬ sp.pre t args (C.sh tso)))

end Silmaril.Process.Mt.Own

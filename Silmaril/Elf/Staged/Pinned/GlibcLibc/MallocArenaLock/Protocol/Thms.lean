module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.Defs
import Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol

/-! # The 0/1/2 ownership invariant and mutual exclusion of the protocol

Every protocol transition preserves `Inv` (`step_inv`), so every run from a
correctly initialized lock keeps it (`init_reach_inv`). From `Inv`: at most
one thread is `held` (`mutual_exclusion`); the word is 0 exactly when no
thread holds the lock (`unlocked_iff`), and 1 or 2 means exactly one owner
(`busy_owner`).

`handoff` exercises this on a run where thread 2 blocks while thread 1 holds
the lock, and thread 1's release and wake let thread 2 acquire it on its
next exchange. `wake_nobody` shows the limit of the model: a `FUTEX_WAKE`
that wakes nobody leaves thread 2 blocked on a free lock with no waker left,
so nothing here (or in the process model) gives freedom from lost wake-ups
or progress; only safety.

These are statements about the abstract system. `Safety.Thms` relates it to
runs of the TSO process.
-/

public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock (LockWord)

/-- Every transition preserves the ownership invariant. -/
theorem step_inv {s s' : St} (step : Step s s') (inv : Inv s) : Inv s' :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.step_inv step inv

theorem reach_inv {s s' : St} (run : Reach s s') (inv : Inv s) : Inv s' :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.reach_inv run inv

theorem init_inv {s : St} (init : Init s) : Inv s :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.init_inv init

/-- **The ownership invariant over all interleavings** of a correctly initialized lock. -/
theorem init_reach_inv {s s' : St} (init : Init s) (run : Reach s s') : Inv s' :=
  reach_inv run (init_inv init)

theorem start_init : Init start :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.start_init

/-- **Mutual exclusion**: under the invariant at most one thread holds the lock. -/
theorem mutual_exclusion {s : St} (inv : Inv s) {t u : Nat} (ht : s.phase t = .held)
    (hu : s.phase u = .held) : t = u :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.mutual_exclusion inv ht hu

/-- The word is 0 exactly when no thread holds the lock. -/
theorem unlocked_iff {s : St} (inv : Inv s) : s.word = .unlocked ↔ ∀ t, s.phase t ≠ .held :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.unlocked_iff inv

/-- A word of 1 or 2 has exactly one owner. -/
theorem busy_owner {s : St} (inv : Inv s) (busy : s.word ≠ .unlocked) :
    ∃ t, s.phase t = .held ∧ ∀ u, s.phase u = .held → u = t :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.busy_owner inv busy

/-- One thread waits while another holds, releases and wakes it; the waiter
then acquires on its next exchange. -/
theorem handoff : ∃ blocked s, Reach start blocked ∧ Reach blocked s ∧
    blocked.phase 1 = .held ∧ blocked.phase 2 = .blocked ∧ blocked.word = .contended ∧
    s.phase 2 = .held ∧ s.phase 1 = .out ∧ s.word = .contended :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.handoff

/-- A wake that wakes nobody: a reachable state with the lock free, thread 2
blocked and no thread left to wake it (no lost-wake-up freedom); a third
thread can still take the lock and thread 2, resuming spuriously, sees it held. -/
theorem wake_nobody : ∃ s s', Reach start s ∧ Reach s s' ∧ s.word = .unlocked ∧
    s.phase 2 = .blocked ∧ (∀ t, s.phase t ≠ .waking) ∧ (∀ t, s.phase t ≠ .held) ∧
    s'.phase 3 = .held ∧ s'.phase 2 = .waiting :=
  Silmaril.Proofs.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.wake_nobody

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol

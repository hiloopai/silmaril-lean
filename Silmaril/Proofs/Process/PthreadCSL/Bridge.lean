module

public import Silmaril.Process.PthreadCSL.Observation

/-! # Result and owner correspondence for a nonrecursive mutex -/

public section

namespace Silmaril.Process.PthreadCSL.Proofs

open Mt.Pthread Machine.PthreadCSL
open Machine.MemInterface.V2.Sail
open Silmaril.X86.MemoryModel.Tso (Mem)

variable {k t r : Nat} {m n : PSt} {req : Request}

private theorem owners_set (b : Mem) (m : PSt) (k : Nat) (s : MutexSt) :
    (observe b {m with mtx := Mt.Pthread.set m.mtx k s}).2.owner =
      Function.update (observe b m).2.owner k s.owner := by
  funext a
  by_cases eq : a = k <;> simp [eq, observe, Mt.Pthread.set]

/-- Every completed nonrecursive call preserves its result and entire owner
table under observation. NORMAL invalid unlock faults are outside this implication. -/
theorem projects (b : Mem) (nr : (m.mtx k).kind ≠ .recursive) (depth : (m.mtx k).depth ≤ 1)
    (h : (spec req).step t [k] m r n) :
    ∃ x, code x = r ∧ Reply Mutex.scSync t k req (observe b m) x (observe b n) := by
  have take (free : (m.mtx k).owner = none) :
      Mutex.extra Mutex.scSync t (.lock k) () (t, .lock k) (observe b m)
        (observe b {m with mtx := Mt.Pthread.set m.mtx k ((m.mtx k).take t)}) :=
    ⟨rfl, (Mutex.lock_iff ..).mpr ⟨free, owners_set ..⟩, rfl⟩
  cases req with
  | trylock =>
    simp [spec, mutexTrylock, arg, nr] at h
    rcases h with ⟨free, rfl, rfl⟩ | ⟨busy, rfl, rfl⟩
    · exact ⟨.ok, rfl, .ok (take free)⟩
    · exact ⟨.busy, rfl, .busy (Option.isSome_iff_ne_none.mp busy)⟩
  | lockChecked =>
    simp [spec, mutexLock, arg, nr] at h
    rcases h with ⟨free, rfl, rfl⟩ | ⟨own, _, rfl, rfl⟩
    · exact ⟨.ok, rfl, .ok (take free)⟩
    · exact ⟨.deadlock, rfl, .deadlock own⟩
  | unlockChecked =>
    simp only [spec, mutexUnlock, arg, List.getD_cons_zero] at h
    rcases h with ⟨own, rfl, rfl⟩ | ⟨other, _, rfl, rfl⟩
    · refine ⟨.ok, rfl, .ok ⟨rfl, (Mutex.unlock_iff ..).mpr ⟨own, ?_⟩, rfl⟩⟩
      rw [owners_set, MutexSt.drop, ite_eq_left depth]
    · exact ⟨.permission, rfl, .permission other⟩

/-- In ERRORCHECK the projected relation has no extra outcomes. -/
theorem realizes {b : Mem} {u : Shared Nat Mem Unit} {x : Status}
    (kind : (m.mtx k).kind = .errorcheck) (depth : (m.mtx k).depth ≤ 1)
    (h : Reply Mutex.scSync t k req (observe b m) x u) :
    ∃ n, (spec req).step t [k] m (code x) n ∧ observe b n = u := by
  cases h with
  | busy busy =>
    refine ⟨m, ?_, rfl⟩
    exact .inr (.inr (.inr ⟨Option.isSome_iff_ne_none.mpr busy,
      fun h => by simpa [kind, arg] using h.2, rfl, rfl⟩))
  | deadlock own =>
    exact ⟨m, .inr (.inr (.inr ⟨own, kind, rfl, rfl⟩)), rfl⟩
  | permission other =>
    exact ⟨m, unlock_errorcheck_eperm kind other, rfl⟩
  | ok step =>
    obtain ⟨mem, owners, ⟨⟩⟩ := u
    have he : mem = b := step.2.2
    subst mem
    cases req with
    | trylock | lockChecked =>
      obtain ⟨free, next⟩ := (Mutex.lock_iff ..).mp step.2.1
      refine ⟨{m with mtx := Mt.Pthread.set m.mtx k ((m.mtx k).take t)}, .inl ⟨free, rfl, rfl⟩, ?_⟩
      have ht := owners_set b m k ((m.mtx k).take t)
      exact congrArg (fun w => (b, Mutex.Locks.mk w ())) (ht.trans next.symm)
    | unlockChecked =>
      obtain ⟨own, next⟩ := (Mutex.unlock_iff ..).mp step.2.1
      refine ⟨{m with mtx := Mt.Pthread.set m.mtx k (m.mtx k).drop}, .inl ⟨own, rfl, rfl⟩, ?_⟩
      have ht := owners_set b m k (m.mtx k).drop
      have hd : (m.mtx k).drop.owner = none := by simp [MutexSt.drop, depth]
      rw [hd] at ht
      exact congrArg (fun w => (b, Mutex.Locks.mk w ())) (ht.trans next.symm)

end Silmaril.Process.PthreadCSL.Proofs
